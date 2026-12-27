import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s22484 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123157785346106) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 130857454075912) (lf 1351717) (lf 1351717)) (lf 14966972615) (lf 3342661)) (node (node (lf 1663115) (lf 125359358738522) (lf 1663115) (lf 1663115)) (node (lf 105564995960976) (lf 882802294054748182) (lf 105564995960976) (lf 105564995960976)) (lf 14966964382) (lf 125356540485686)) (node (node (lf 14161240211) (lf 1130507970409906202) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 999900283486847014) (lf 4228341815) (lf 4228341815)) (lf 2023651) (lf 112160655753244)) (node (node (lf 88521223397525) (lf 1130512371275055172) (lf 88521223397525) (lf 88521223397525)) (lf 15369543813) (lf 3211529) (lf 737332))) (node (node (node (lf 1204359) (lf 1035933474257322048) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 1071938084570038284) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14564237461) (lf 3227993)) (node (node (lf 139271) (lf 1130493675550572552) (lf 139271) (lf 139271)) (node (lf 169328347742228) (lf 1071965573032230934) (lf 169328347742228) (lf 169328347742228)) (lf 15369789603) (lf 125357211574336)) (node (node (lf 12282159251) (lf 138004682506272) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028256) (lf 999917876343980120) (lf 175926223028256) (lf 175926223028256)) (lf 974935) (lf 100067101589558)) (node (node (lf 4228112411) (lf 828739306377019400) (lf 4228112411) (lf 4228112411)) (lf 4899528773) (lf 3195157) (lf 864791189785149494))) (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 1071965572361142284) (lf 97318390292645) (lf 97318390292645)) (lf 66526426882121) (lf 3482023)) (node (node (lf 1433735) (lf 1130494775330652172) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 999900283084193824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 128108608643271) (lf 15301926998)) (node (node (lf 14563844233) (lf 1130512369261789222) (lf 14563844233) (lf 14563844233)) (node (lf 9445602263833815416992) (lf 127556637884486) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 141303956185273) (lf 126455380754518)) (node (node (lf 1318945) (lf 7969714090555602108424) (lf 1318945) (lf 1318945)) (lf 128107668906181) (lf 3277089) (lf 100061598629942))) (node (node (node (lf 581639) (lf 15034056800) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 7969876226739257507860) (lf 4228243495) (lf 4228243495)) (lf 1558297154224275530) (lf 3441023)) (node (node (lf 10805715081) (lf 1130491477466808342) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150619963546) (lf 127555161325604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136904835915977) (lf 1117019160485757030)) (node (node (lf 85231410240267290920763402) (lf 138001998282822) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 8191327255104513048646) (lf 1613893) (lf 1613893)) (lf 17249018081) (lf 12214255668)) (node (node (lf 8265006124671624773776) (lf 972878683709308936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 113263322349706) (lf 3391803) (lf 1026926280639512634)))) (node (node (node (node (lf 155659) (lf 8486403099391829803072) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 6051198665889813790732) (lf 94569074278532) (lf 94569074278532)) (lf 6510207049) (lf 3260743)) (node (node (lf 1206973497100812292) (lf 1867866) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959857203) (lf 130853696094230) (lf 3959857203) (lf 3959857203)) (lf 6510338081) (lf 1116992772206690358)) (node (node (lf 1220755) (lf 1130525562596212762) (lf 1220755) (lf 1220755)) (node (lf 106115691405495) (lf 8191246172719034187814) (lf 106115691405495) (lf 106115691405495)) (lf 2056403) (lf 10469687324)) (node (node (lf 103914654638221) (lf 1130525565549002822) (lf 103914654638221) (lf 103914654638221)) (lf 56630687899719) (lf 3178765) (lf 15435874356))) (node (node (node (lf 1597579) (lf 123158187999296) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7305631306099873546252) (lf 1400875) (lf 1400875)) (lf 14094467220) (lf 3391835)) (node (node (lf 647199) (lf 138001058430984) (lf 647199) (lf 647199)) (node (lf 11437512784544503578662) (lf 7305631313796454940698) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 125909316706469) (lf 112163608911944)) (node (node (lf 10134659209) (lf 138001058660388) (lf 10134659209) (lf 10134659209)) (node (lf 106115691389089) (lf 891817192172601406) (lf 106115691389089) (lf 106115691389089)) (lf 16712130791) (lf 12483657786)) (node (node (lf 6375858207) (lf 828743704423596040) (lf 6375858207) (lf 6375858207)) (lf 4899528713) (lf 3211543) (lf 8486367065097252634678))) (node (node (node (lf 11074084997) (lf 136352864600136) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 7969687075554907602964) (lf 103915460059277) (lf 103915460059277)) (lf 1549304248956297288) (lf 3408249)) (node (node (lf 1695919) (lf 1130514566540247052) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 7969876233336327274528) (lf 136902151184567) (lf 136902151184567)) (lf 135805324288199) (lf 123154362794074)) (node (node (lf 14564139169) (lf 138004682555430) (lf 14564139169) (lf 14564139169)) (node (lf 5033746499) (lf 130856380727384) (lf 5033746499) (lf 5033746499)) (lf 1153058410315186360) (lf 126455380754522)) (node (node (lf 10625756967207516225564) (lf 792724803009429512) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1044953874296258756) (lf 3457321) (lf 1008906378532306998))) (node (node (node (lf 1630343) (lf 16644669560) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1071965572898013204) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 900805696441352220)) (node (node (lf 1204243) (lf 138000521674774) (lf 1204243) (lf 1204243)) (node (lf 12685107373) (lf 8191327236412815376420) (lf 12685107373) (lf 12685107373)) (lf 136355080093896) (lf 918834390011133980)) (node (node (lf 6862900449933387776138) (lf 16846225584) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 112713432342723) (lf 130857454583878) (lf 112713432342723) (lf 112713432342723)) (lf 3162371) (lf 112163608395828)) (node (node (lf 6644080675) (lf 7305766411889671651336) (lf 6644080675) (lf 6644080675)) (lf 112713499443340) (lf 3277119) (lf 1026930678686089274)))) (node (node (node (node (lf 548899) (lf 1035940077366984768) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 828743704692031500) (lf 125355869642884) (lf 125355869642884)) (lf 1728595) (lf 3195211)) (node (node (lf 112710479093893) (lf 15302656096) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 999900282413105174) (lf 12282388627) (lf 12282388627)) (lf 141302345490593) (lf 1008908577555300359)) (node (node (lf 10537312389) (lf 1130494776672829472) (lf 10537312389) (lf 10537312389)) (node (lf 105015911309487) (lf 118759605272664) (lf 105015911309487) (lf 105015911309487)) (lf 1728691) (lf 1116978477548650524)) (node (node (lf 846763051944411276) (lf 1130525565817438282) (lf 846763051944411276) (lf 846763051944411276)) (lf 98531217821735768159698950) (lf 3326221) (lf 837769592020877366))) (node (node (node (lf 7158066364012550996100) (lf 112163608543304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664867) (lf 828753600296828940) (lf 96218878664867) (lf 96218878664867)) (lf 48934106488855) (lf 3318163)) (node (node (lf 1187975) (lf 1130522262853320712) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 891813891624452122) (lf 105015777091751) (lf 105015777091751)) (lf 1044961022799544484) (lf 1035937874518523976)) (node (node (lf 14563942551) (lf 1130514568150859812) (lf 14563942551) (lf 14563942551)) (node (lf 106115557171377) (lf 130854635896894) (lf 106115557171377) (lf 106115557171377)) (lf 2039929) (lf 12886310976)) (node (node (lf 14966595743) (lf 8191020976244990836744) (lf 14966595743) (lf 14966595743)) (lf 48933166948361) (lf 3162395) (lf 1026930678417653814))) (node (node (node (lf 13221601413) (lf 126457528238166) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123812) (lf 1071944682176774164) (lf 846773498580123812) (lf 846773498580123812)) (lf 16711885001) (lf 3506553)) (node (node (lf 2214731789) (lf 1130491477332590612) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 1071965573703319584) (lf 1531963) (lf 1531963)) (lf 135805726941383) (lf 136348770959450)) (node (node (lf 972878685320429716) (lf 1130511270018580522) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 14161584323) (lf 7305793463174249873470) (lf 14161584323) (lf 14161584323)) (lf 2056379) (lf 1035951071141085280)) (node (node (lf 123705863954589) (lf 101166882029576) (lf 123705863954589) (lf 123705863954589)) (lf 1663051) (lf 3375413) (lf 123157516910646))) (node (node (node (lf 900799099506311300) (lf 136347495645270) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 6125057705276382412822) (lf 12819226791) (lf 12819226791)) (lf 6376087639) (lf 136350985674872)) (node (node (lf 10134659219) (lf 1130525562327777302) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 891809494383247398) (lf 12684992669) (lf 12684992669)) (lf 16040706222) (lf 837755298638151708)) (node (node (lf 837756402512576650) (lf 138002266783818) (lf 837756402512576650) (lf 837756402512576650)) (lf 15369543875) (lf 3252619) (lf 13422362676)) (node (node (lf 12013838499) (lf 7969876220142187741192) (lf 12013838499) (lf 12013838499)) (lf 647239) (lf 3408193) (lf 13691732026)))) (node (node (node (node (lf 1204357) (lf 125357211172928) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 7453151215494289850380) (lf 100617059360931) (lf 100617059360931)) (lf 1728707) (lf 3260753)) (node (node (lf 7526974222789667537028) (lf 1130480481410842632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 29140480991253) (lf 7969849206241004863510) (lf 29140480991253) (lf 29140480991253)) (lf 140752589668512) (lf 1116994971229945914)) (node (node (lf 10256632915856606773254) (lf 1130512368859136032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 999903582692819006) (lf 864796144030826654) (lf 864796144030826654)) (lf 8121147495) (lf 1409076)) (node (node (lf 2214846487) (lf 138004682965080) (lf 2214846487) (lf 2214846487)) (lf 1035937878814244998) (lf 3260687) (lf 8486340043499488362550))) (node (node (node (lf 4630585349) (lf 13422477384) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 127555697999884) (lf 783720904639398026) (lf 783720904639398026)) (lf 103367511432038939215151126) (lf 3514795)) (node (node (lf 1302667) (lf 1130484879725854732) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 891809493980594208) (lf 105015642742935) (lf 105015642742935)) (lf 1612353544697692230) (lf 15302492295)) (node (node (lf 10805747849) (lf 138000521805862) (lf 10805747849) (lf 10805747849)) (node (lf 9445602264933595545776) (lf 130855038550084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 25233924184) (lf 13691617370)) (node (node (lf 12819095703) (lf 828747002958528520) (lf 12819095703) (lf 12819095703)) (lf 110514274869385) (lf 3440925) (lf 112162400583734))) (node (node (node (lf 1105927) (lf 126457528238170) (lf 1105927) (lf 1105927)) (node (lf 846773498580074636) (lf 882806691967041556) (lf 846773498580074636) (lf 846773498580074636)) (lf 15101272265) (lf 3416479)) (node (node (lf 270353) (lf 138000521658388) (lf 270353) (lf 270353)) (node (lf 105015911276715) (lf 828753601907441700) (lf 105015911276715) (lf 105015911276715)) (lf 9076843046387410583718) (lf 1117015861950873696)) (node (node (lf 1269787) (lf 1130525563669954602) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 8191327250706466537534) (lf 15235342531) (lf 15235342531)) (lf 17181917372) (lf 136354744074360)) (node (node (lf 15100813469) (lf 855785093397463048) (lf 15100813469) (lf 15100813469)) (lf 927853687049044106) (lf 3359031) (lf 918839889582620730))) (node (node (node (lf 614411) (lf 126459138850902) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 8191102048734865047574) (lf 106114751766673) (lf 106114751766673)) (lf 123160269275294) (lf 864791188308672523)) (node (node (lf 10403111059) (lf 1130494776270176282) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 882806693175001126) (lf 4362592315) (lf 4362592315)) (lf 811059) (lf 918844285615931420)) (node (node (lf 15944730714125) (lf 1130512370872401982) (lf 15944730714125) (lf 15944730714125)) (lf 13490495621) (lf 3449251) (lf 123151745466420)) (node (node (lf 15235080355) (lf 8191246156226359771144) (lf 15235080355) (lf 15235080355)) (lf 6375989319) (lf 3178821) (lf 1008908577555562554))))) (node (node (node (node (node (lf 286725) (lf 15302344762) (lf 286725) (lf 286725)) (node (lf 3557072931) (lf 5534689831825006821388) (lf 3557072931) (lf 3557072931)) (lf 16040714439) (lf 3162439)) (node (node (lf 1155085) (lf 1035951066443415642) (lf 1155085) (lf 1155085)) (node (lf 105564995944592) (lf 891809493309505558) (lf 105564995944592) (lf 105564995944592)) (lf 1843297) (lf 12214255623)) (node (node (lf 7748434236364146507923) (lf 1130512368456482842) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341807) (lf 127555698212902) (lf 4228341807) (lf 4228341807)) (lf 2023635) (lf 1008918477186793500)) (node (node (lf 88521223397517) (lf 138004682801220) (lf 88521223397517) (lf 88521223397517)) (lf 8412634141899923931268) (lf 3227913) (lf 136347495645236))) (node (node (node (lf 1335431) (lf 12885639232) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 1071939184081682444) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14497235140) (lf 3277145)) (node (node (lf 253969) (lf 1130494775062216712) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 1044953870872805398) (lf 1499191) (lf 1499191)) (lf 15504007363) (lf 1035933476472012864)) (node (node (lf 12282224791) (lf 1130494776941264932) (lf 12282224791) (lf 12282224791)) (node (lf 21475368992) (lf 130856380661848) (lf 21475368992) (lf 21475368992)) (lf 974903) (lf 125356540788790)) (node (node (lf 6375596059) (lf 7305541231908302716936) (lf 6375596059) (lf 6375596059)) (lf 48933166964805) (lf 3227925) (lf 864791190053584950))) (node (node (node (lf 4630683653) (lf 15302459464) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511147) (lf 1044953870201716748) (lf 103915728511147) (lf 103915728511147)) (lf 66526963769417) (lf 3391859)) (node (node (lf 1695879) (lf 1130496974353940492) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 127555698163744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135805726957799) (lf 126452897726550)) (node (node (lf 14564139157) (lf 1130514568285077542) (lf 14564139157) (lf 14564139157)) (node (lf 1597507) (lf 130855172767814) (lf 1597507) (lf 1597507)) (lf 141303956054201) (lf 1409110)) (node (node (lf 53330676293661) (lf 8191075019440519381000) (lf 53330676293661) (lf 53330676293661)) (lf 119310502109321) (lf 3227943) (lf 1008906378532274230))) (node (node (node (lf 1122439) (lf 126459139686502) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 1071964473386369044) (lf 11879702699) (lf 11879702699)) (lf 1558297154224275482) (lf 3506559)) (node (node (lf 11879456905) (lf 1130493676490096662) (lf 11879456905) (lf 11879456905)) (node (lf 9224218816401005428890) (lf 891813892295540772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 136904835899593) (lf 85767947190300)) (node (node (lf 85232590831888008332066826) (lf 138002266718282) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1459205866317692932) (lf 1044953874094030918) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 17249018049) (lf 102260621656116)) (node (node (lf 1335331) (lf 999900281473581064) (lf 1335331) (lf 1335331)) (lf 112713566560397) (lf 3440955) (lf 8486367067296275890234)))) (node (node (node (node (lf 548875) (lf 109964048269376) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 6124985642184786214924) (lf 125355869642914) (lf 125355869642914)) (lf 794697) (lf 3293511)) (node (node (lf 95118293082253) (lf 136354743648346) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 855785094336987158) (lf 3959873587) (lf 3959873587)) (lf 6510288929) (lf 900822189115768890)) (node (node (lf 10537312403) (lf 138004279803930) (lf 10537312403) (lf 10537312403)) (node (lf 106115691405487) (lf 8191327237512327004198) (lf 106115691405487) (lf 106115691405487)) (lf 2056371) (lf 1008892084881145884)) (node (node (lf 720662262378037388) (lf 138004280164422) (lf 720662262378037388) (lf 720662262378037388)) (lf 98530627489893313900199942) (lf 3195149) (lf 16643981364))) (node (node (node (lf 1335443) (lf 15302393920) (lf 1335443) (lf 1335443)) (node (lf 10994520702000933650442) (lf 7969714092754625363980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14497120404) (lf 3440987)) (node (node (lf 647215) (lf 1130507969201946632) (lf 647215) (lf 647215)) (node (lf 11437512784544503578646) (lf 7969714100451206758426) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 128108474179749) (lf 109960223178824)) (node (node (lf 12416376981) (lf 1130507971080994852) (lf 12416376981) (lf 12416376981)) (node (lf 141300197744825) (lf 972881985465417790) (lf 141300197744825) (lf 141300197744825)) (lf 16712130743) (lf 900825490133680192)) (node (node (lf 10805829787) (lf 7231790284410349322248) (lf 10805829787) (lf 10805829787)) (lf 48933166964745) (lf 3227927) (lf 105565330604086))) (node (node (node (lf 13221568645) (lf 13690945622) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 7231844334202947633172) (lf 97318390243469) (lf 97318390243469)) (lf 15101272265) (lf 3424633)) (node (node (lf 7600842271574581133446) (lf 1130525561656688652) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711622839) (lf 8191237162221244547104) (lf 16711622839) (lf 16711622839)) (lf 135805324288167) (lf 123154631229530)) (node (node (lf 14564139145) (lf 138000521838634) (lf 14564139145) (lf 14564139145)) (node (lf 6644359235) (lf 127558248497246) (lf 6644359235) (lf 6644359235)) (lf 1153058410315055288) (lf 1409114)) (node (node (lf 10625756967207516225552) (lf 828753600028393480) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 972888033719779464) (lf 3195179) (lf 125356540117046))) (node (node (node (lf 1122313) (lf 123151745499222) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1044953870738587668) (lf 11745452199) (lf 11745452199)) (lf 53332690034775) (lf 85770967367708)) (node (node (lf 1543675923) (lf 1130507970141470742) (lf 1543675923) (lf 1543675923)) (node (lf 12685107357) (lf 130857454305316) (lf 12685107357) (lf 12685107357)) (lf 136355080077512) (lf 819740900128636956)) (node (node (lf 711654513434574986) (lf 16846274736) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13490495683) (lf 1044957173836922968) (lf 13490495683) (lf 13490495683)) (lf 3187075) (lf 109957203165236)) (node (node (lf 2886000675) (lf 7969849198544423469064) (lf 2886000675) (lf 2886000675)) (lf 13758922892) (lf 3309887) (lf 109963645616186)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691781184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 7010429357724455305228) (lf 1368103) (lf 1368103)) (lf 6107619411) (lf 3178833)) (node (node (lf 112711552835717) (lf 136354475212896) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 127555698081814) (lf 12550824099) (lf 12550824099)) (lf 140752589668568) (lf 125356808921146)) (node (node (lf 1237015) (lf 1130496975696117792) (lf 1237015) (lf 1237015)) (node (lf 864796144299327662) (lf 122058140155998) (lf 864796144299327662) (lf 864796144299327662)) (lf 1126035161941164210) (lf 123155772080156)) (node (node (lf 846764701413179532) (lf 138004682850378) (lf 846764701413179532) (lf 846764701413179532)) (lf 113812943986883) (lf 3162383) (lf 837769592289312822))) (node (node (node (lf 872488965) (lf 13691846728) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 882806691430170636) (lf 102816082665643) (lf 102816082665643)) (lf 52232641372183) (lf 3342687)) (node (node (lf 1302673) (lf 1130525561388253192) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 127555698114586) (lf 105015777091735) (lf 105015777091735)) (lf 125909249589412) (lf 1117002667811340360)) (node (node (lf 12416376969) (lf 1130525563267301412) (lf 12416376969) (lf 12416376969)) (node (lf 106115288670369) (lf 891820490707484740) (lf 106115288670369) (lf 106115288670369)) (lf 206716307161176) (lf 1035937877001551944)) (node (node (lf 10671579287) (lf 792716006916276232) (lf 10671579287) (lf 10671579287)) (lf 5973286921) (lf 3195163) (lf 8486403093894271664182))) (node (node (node (lf 11074183301) (lf 1671254) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 7305649324896429572116) (lf 792728653582860428) (lf 792728653582860428)) (lf 1777865) (lf 3539321)) (node (node (lf 139277) (lf 1130493676355878932) (lf 139277) (lf 139277)) (node (lf 34638576050203) (lf 1044953871543894048) (lf 34638576050203) (lf 34638576050203)) (lf 131407143297191) (lf 125359359058016)) (node (node (lf 972878684649324680) (lf 1130512369530224682) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235326147) (lf 7969876249829001691198) (lf 15235326147) (lf 15235326147)) (lf 2105595) (lf 15033794656)) (node (node (lf 12953329823) (lf 891809492369981448) (lf 12953329823) (lf 12953329823)) (lf 12175256455500754599946) (lf 3391797) (lf 15302311990))) (node (node (node (lf 106507) (lf 125359358738518) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 792723704437309462) (lf 16040452263) (lf 16040452263)) (lf 6376087631) (lf 109960223064116)) (node (node (lf 10403094675) (lf 138004682424342) (lf 10403094675) (lf 10403094675)) (node (lf 864795044787617948) (lf 972874287676063782) (lf 864795044787617948) (lf 864795044787617948)) (lf 131407076245678) (lf 102265050841116)) (node (node (lf 1286173) (lf 138003608961118) (lf 1286173) (lf 1286173)) (lf 13758963909) (lf 3285391) (lf 123158993305652)) (node (node (lf 15235063971) (lf 1044942874816839688) (lf 15235063971) (lf 15235063971)) (lf 778319) (lf 3440961) (lf 102260621885498)))) (node (node (node (node (lf 1335429) (lf 1116998268757917760) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 7969660049559096819724) (lf 127005875298467) (lf 127005875298467)) (lf 1728659) (lf 3342673)) (node (node (lf 7527046280383705464964) (lf 1130485978969063432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328347856932) (lf 8191210135125922136086) (lf 169328347856932) (lf 169328347856932)) (lf 140752589619360) (lf 900825487650652224)) (node (node (lf 10256777031044682629126) (lf 1130514567882424352) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 860289795624386718) (lf 972886382975057990) (lf 860289795624386718) (lf 860289795624386718)) (lf 8121147479) (lf 900819992575541302)) (node (node (lf 4228128799) (lf 138004683014238) (lf 4228128799) (lf 4228128799)) (lf 1035941177416278150) (lf 3293455) (lf 102266795671606))) (node (node (node (lf 1409392645) (lf 1008916274136957000) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654346) (lf 7969876222341210996748) (lf 837765199746654346) (lf 837765199746654346)) (lf 1777753) (lf 3424615)) (node (node (lf 1433739) (lf 1130485979237498892) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 130853696176160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1612353544697692198) (lf 1671307)) (node (node (lf 12416458901) (lf 138001058676774) (lf 12416458901) (lf 12416458901)) (node (lf 9445602264933595545760) (lf 909835988728627270) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141303956299961) (lf 1671340)) (node (node (lf 14966579351) (lf 7305604282303086018568) (lf 14966579351) (lf 14966579351)) (lf 128107668906183) (lf 3178785) (lf 1008918478931623990))) (node (node (node (lf 73735) (lf 1671258) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 891813891221798932) (lf 1433647) (lf 1433647)) (lf 16711950553) (lf 3359103)) (node (node (lf 9731940489) (lf 1130525562193559572) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 101166882258980) (lf 105015911276699) (lf 105015911276699)) (lf 9076870067985174806694) (lf 126459139121254)) (node (node (lf 50031738724379) (lf 138004682588202) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 7969885260326791331908) (lf 14161633475) (lf 14161633475)) (lf 25636552798) (lf 15436447846)) (node (node (lf 123708011454621) (lf 882806691161735176) (lf 123708011454621) (lf 123708011454621)) (lf 927853687049044106) (lf 3424567) (lf 864793388808405050))) (node (node (node (lf 1155211) (lf 1867862) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 792727002972241942) (lf 864788446912544912) (lf 864788446912544912)) (lf 15034212510) (lf 900819990092513334)) (node (node (lf 12013723795) (lf 1130496975293464602) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 891813892429758502) (lf 4362592311) (lf 4362592311)) (lf 679987) (lf 8265042150715703230492)) (node (node (lf 18143888187405) (lf 1130514569895690302) (lf 18143888187405) (lf 18143888187405)) (lf 15369609413) (lf 3547567) (lf 126450683002932)) (node (node (lf 12013887651) (lf 1044943974328483848) (lf 12013887651) (lf 12013887651)) (lf 13893198023) (lf 3195205) (lf 125356808552506))))) (node (node (node (node (node (lf 548869) (lf 136351925076026) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 5682263784414951669772) (lf 125905692565667) (lf 125905692565667)) (lf 16040845519) (lf 3211591)) (node (node (lf 9887580933094851559428) (lf 15033172058) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 972874286602321942) (lf 1466419) (lf 1466419)) (lf 6510338137) (lf 12214255627)) (node (node (lf 1220629) (lf 1130514567479771162) (lf 1220629) (lf 1220629)) (node (lf 4228341791) (lf 130854233096230) (lf 4228341791) (lf 4228341791)) (lf 2023603) (lf 13691486236)) (node (node (lf 86322065875085) (lf 1130514570432561222) (lf 86322065875085) (lf 86322065875085)) (lf 1630279) (lf 3260681) (lf 15033172020))) (node (node (node (lf 1597575) (lf 1116998268757950528) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 7305604284502109274124) (lf 2617548809) (lf 2617548809)) (lf 14497235092) (lf 3342681)) (node (node (lf 647185) (lf 1130496974085505032) (lf 647185) (lf 647185)) (node (lf 34638307680279) (lf 1071975468637028374) (lf 34638307680279) (lf 34638307680279)) (lf 15504007331) (lf 12885426187)) (node (node (lf 819742003734659206) (lf 1130496975964553252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691421873) (lf 127558248431710) (lf 106115691421873) (lf 106115691421873)) (lf 7986798679) (lf 12215222326)) (node (node (lf 4228112407) (lf 5534689829625983565832) (lf 4228112407) (lf 4228112407)) (lf 40136939708425) (lf 3277077) (lf 8265006136212335362102))) (node (node (node (lf 9463472261) (lf 1117018065336205384) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 792716007721582612) (lf 97318390292621) (lf 97318390292621)) (lf 1549291054346977352) (lf 3252619)) (node (node (lf 1433759) (lf 1130507969470382092) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 7969849211738563002400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407277777095) (lf 126453166162006)) (node (node (lf 12416458889) (lf 1130522264866586662) (lf 12416458889) (lf 12416458889)) (node (lf 4765294659) (lf 999917876880851032) (lf 4765294659) (lf 4765294659)) (lf 136904835801273) (lf 123156845822042)) (node (node (lf 10625612834976808796176) (lf 1044923083607244808) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 128106595131529) (lf 3260711) (lf 125356540084278))) (node (node (node (lf 1237127) (lf 1867980) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 7969885233938512265236) (lf 11879702695) (lf 11879702695)) (lf 1558295504352788506) (lf 3539327)) (node (node (lf 11879587985) (lf 1130494776001740822) (lf 11879587985) (lf 11879587985)) (node (lf 9224227823600260169882) (lf 130854233079844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136355080093924) (lf 10469408796)) (node (node (lf 85232590957989897410068490) (lf 138003206242392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1459205866317692932) (lf 1071975471858253894) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 17248821441) (lf 12482723892)) (node (node (lf 2617548835) (lf 127555697967112) (lf 2617548835) (lf 2617548835)) (lf 13758972100) (lf 3522875) (lf 105565599039546)))) (node (node (node (node (lf 286739) (lf 112163071639616) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 6272559594774731063308) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6510157841) (lf 3342663)) (node (node (lf 112710479126669) (lf 15435874394) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550856883) (lf 891813891356016662) (lf 12550856883) (lf 12550856883)) (lf 1585320401457315872) (lf 102263641784378)) (node (node (lf 1286293) (lf 138004682457114) (lf 1286293) (lf 1286293)) (node (lf 106115691405471) (lf 130857454321702) (lf 106115691405471) (lf 106115691405471)) (lf 1859795) (lf 125354795286556)) (node (node (lf 846764701413228692) (lf 138004682817606) (lf 846764701413228692) (lf 846764701413228692)) (lf 98531217785703672605851654) (lf 3244301) (lf 7379535399074901999670))) (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (node (lf 1342097980609806346) (lf 8191075021639542636556) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 52232775721031) (lf 3490139)) (node (node (lf 81605370723245044590002182) (lf 1130512367248523272) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 828753601236353050) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 127558718603460) (lf 109960223211592)) (node (node (lf 10805764233) (lf 1130511269615927332) (lf 10805764233) (lf 10805764233)) (node (lf 106115691323553) (lf 999903583229689918) (lf 106115691323553) (lf 106115691323553)) (lf 16577781943) (lf 105564659728448)) (node (node (lf 10805829783) (lf 7305577260705321746440) (lf 10805829783) (lf 10805829783)) (lf 5973286981) (lf 3277079) (lf 900819986804178998))) (node (node (node (lf 10000375941) (lf 123158993305686) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 7305631310497920057364) (lf 103915728511117) (lf 103915728511117)) (lf 16711950553) (lf 3449251)) (node (node (lf 1187857) (lf 138004682342412) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 1071964474191675424) (lf 16711688377) (lf 16711688377)) (lf 128108608413863) (lf 15301959770)) (node (node (lf 828750302433935496) (lf 138001058709546) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13356277955) (lf 130856783380574) (lf 13356277955) (lf 13356277955)) (lf 1121531562716496056) (lf 136350985551962)) (node (node (lf 10625756967207516209168) (lf 7305658325498614562824) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1044953874296258696) (lf 3244331) (lf 12214550582))) (node (node (node (lf 9740205138888510980100) (lf 15301558358) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 828750302432985110) (lf 12819226795) (lf 12819226795)) (lf 6510338139) (lf 13691617419)) (node (node (lf 1812111379) (lf 1130512368188047382) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 828755801064947750) (lf 12953559213) (lf 12953559213)) (lf 16040902862) (lf 100066027552796)) (node (node (lf 837756402579759242) (lf 138001461477438) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13758931139) (lf 130857454731352) (lf 13758931139) (lf 13758931139)) (lf 3219847) (lf 1008916274136809524)) (node (node (lf 11208532131) (lf 8191210127429340741640) (lf 11208532131) (lf 11208532131)) (lf 1695823) (lf 3350935) (lf 112162669019194)))) (node (node (node (node (lf 1106053) (lf 105559156768832) (lf 1106053) (lf 1106053)) (node (lf 6912663591) (lf 7231790286609372577804) (lf 6912663591) (lf 6912663591)) (lf 6107586627) (lf 3211601)) (node (node (lf 112711552966797) (lf 16644866168) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 130854232965142) (lf 12550824083) (lf 12550824083)) (lf 123709958062240) (lf 12482723851)) (node (node (lf 47832446984211) (lf 138000521756704) (lf 47832446984211) (lf 47832446984211)) (node (lf 864796144299327646) (lf 15570763952) (lf 864796144299327646) (lf 864796144299327646)) (lf 2023543) (lf 15302098972)) (node (node (lf 1302559) (lf 1130525566756962392) (lf 1302559) (lf 1302559)) (lf 927851487757353094) (lf 3211535) (lf 8264979114614571089974))) (node (node (node (lf 1409359877) (lf 109957203279944) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 891813890684928012) (lf 102815948431523) (lf 102815948431523)) (lf 65426780905495) (lf 3440993)) (node (node (lf 1433745) (lf 138004279656456) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 8191210137324945391642) (lf 101717107859607) (lf 101717107859607)) (lf 127558718357668) (lf 13691314262)) (node (node (lf 14563860617) (lf 138004682539044) (lf 14563860617) (lf 14563860617)) (node (lf 141300197695665) (lf 972885284000301124) (lf 141300197695665) (lf 141300197695665)) (lf 25233924214) (lf 13423181896)) (node (node (lf 12819095707) (lf 828744803935240200) (lf 12819095707) (lf 12819095707)) (lf 119310502125765) (lf 3244315) (lf 109963377180726))) (node (node (node (lf 13221666949) (lf 123158993305690) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580123788) (lf 828753600833699860) (lf 846773498580123788) (lf 846773498580123788)) (lf 2040025) (lf 3187075)) (node (node (lf 2214731785) (lf 1130494775867523092) (lf 2214731785) (lf 2214731785)) (node (lf 1414164371814629402) (lf 1071975469308117024) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9076870068535266394310) (lf 1035951068658057312)) (node (node (lf 972878685320429704) (lf 1130514568553513002) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13624729795) (lf 7969885257028256448574) (lf 13624729795) (lf 13624729795)) (lf 2056381) (lf 126459139424358)) (node (node (lf 10805813393) (lf 972874285662797832) (lf 10805813393) (lf 10805813393)) (lf 12175256455500754599946) (lf 3424565) (lf 136351656640566))) (node (node (node (lf 221195) (lf 15033172054) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 792724803948953622) (lf 16040583343) (lf 16040583343)) (lf 105784551419033653416149022) (lf 9060401204)) (node (node (lf 12013707411) (lf 1130491477735243802) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 127555161341990) (lf 1564735) (lf 1564735)) (lf 131407076245678) (lf 864776896402423836)) (node (node (lf 18143888236565) (lf 16846274744) (lf 18143888236565) (lf 18143888236565)) (lf 125907840344261) (lf 3318163) (lf 1671220)) (node (node (lf 11476983971) (lf 7453376393276635529224) (lf 11476983971) (lf 11476983971)) (lf 5302214727) (lf 3522881) (lf 1008908577555529786)))) (node (node (node (node (lf 1597573) (lf 1008911876090445888) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 8191020978444014092300) (lf 819750800901554310) (lf 819750800901554310)) (lf 14564352197) (lf 3359063)) (node (node (lf 7527046286980775231620) (lf 1130488177992351752) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 169328347856916) (lf 1071964473520586774) (lf 169328347856916) (lf 169328347856916)) (lf 15504023779) (lf 105562176667712)) (node (node (lf 10256777044239291965446) (lf 1130522264463933472) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 999907980739330118) (lf 1581121) (lf 1581121)) (lf 8121147447) (lf 112162401255478)) (node (node (lf 6375612447) (lf 16846274792) (lf 6375612447) (lf 6375612447)) (lf 1035941177349128326) (lf 3326223) (lf 7379562420672666271798))) (node (node (node (lf 2483134469) (lf 125357748076616) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 1071964472849498124) (lf 837764100167843978) (lf 837764100167843978)) (lf 53332287348809) (lf 3457383)) (node (node (lf 1695883) (lf 1130488178260787212) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 882806692772347936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1612353544697462822) (lf 9060434006)) (node (node (lf 14563942549) (lf 1130507971215212582) (lf 14563942549) (lf 14563942549)) (node (lf 9445602264933595480224) (lf 972886383511928902) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 136905775456441) (lf 136353133461624)) (node (node (lf 14966841503) (lf 828750301493461000) (lf 14966841503) (lf 14966841503)) (lf 119310502125705) (lf 3211553) (lf 125358017265718))) (node (node (node (lf 188423) (lf 136353133035610) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 127555698065428) (lf 3154468903) (lf 3154468903)) (lf 16711885001) (lf 3383707)) (node (node (lf 10805715085) (lf 138004682407956) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029098) (lf 891809494249029668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 136904835916005) (lf 1867915)) (node (node (lf 50031738740763) (lf 16845832368) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 8191327254005001420868) (lf 15235375299) (lf 15235375299)) (lf 25636552766) (lf 16644407416)) (node (node (lf 15100813457) (lf 891813890416492552) (lf 15100813457) (lf 15100813457)) (lf 113263389532298) (lf 3522871) (lf 864793389076840506))) (node (node (node (lf 1269899) (lf 15435874390) (lf 1269899) (lf 1269899)) (node (lf 105564995961004) (lf 101166882144278) (lf 105564995961004) (lf 105564995961004)) (lf 123160269275294) (lf 100064618528822)) (node (node (lf 14161207443) (lf 138000521707546) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 909828290939273254) (lf 4362592303) (lf 4362592303)) (lf 1666396739890462770) (lf 1026930676672823324)) (node (node (lf 10477894764999764770828) (lf 1130525565012131902) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 13758931077) (lf 3383707) (lf 704564)) (node (node (lf 15235113123) (lf 8191327221019652587528) (lf 15235113123) (lf 15235113123)) (lf 14966972619) (lf 3227973) (lf 12482986042))))) (node (node (node (node (node (lf 155655) (lf 1026930679088742464) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 5903624713299868942348) (lf 125905692565637) (lf 125905692565637)) (lf 1071978770998051014) (lf 3227975)) (node (node (lf 9887580933094851559428) (lf 1117015860944044122) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3691421747) (lf 999895884366594070) (lf 3691421747) (lf 3691421747)) (lf 53332690018337) (lf 12214951990)) (node (node (lf 1243008891726479364) (lf 1130522264061280282) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 96111964126363120197550110) (lf 7969885243834116915238) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2056419) (lf 85767947468828)) (node (node (lf 88521223348365) (lf 1130522267014070342) (lf 88521223348365) (lf 88521223348365)) (lf 47834058006599) (lf 3326217) (lf 1867828))) (node (node (node (lf 1335435) (lf 1026943873228472384) (lf 1335435) (lf 1335435)) (node (lf 19864535076) (lf 7969687071156861091852) (lf 19864535076) (lf 19864535076)) (lf 118761350267028) (lf 3359067)) (node (node (lf 385055) (lf 138000521560072) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 130857454190614) (lf 34638307581975) (lf 34638307581975)) (lf 128108474425541) (lf 1116998269764829248)) (node (node (lf 10805764245) (lf 138000521789476) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389105) (lf 882809992917844030) (lf 106115691389105) (lf 106115691389105)) (lf 7986798647) (lf 112162669690938)) (node (node (lf 6375596055) (lf 5903624711100845686792) (lf 6375596055) (lf 6375596055)) (lf 5973286983) (lf 3162391) (lf 1026926280371077174))) (node (node (node (lf 10000343173) (lf 126457259802696) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 7305604288900155785236) (lf 95119232770189) (lf 95119232770189)) (lf 1549304248486510664) (lf 3375481)) (node (node (lf 1695903) (lf 1130512367516958732) (lf 1695903) (lf 1695903)) (node (lf 12953526455) (lf 8191210140623480274976) (lf 12953526455) (lf 12953526455)) (lf 131407277777063) (lf 136348502523990)) (node (node (lf 14563942537) (lf 1130525563401519142) (lf 14563942537) (lf 14563942537)) (node (lf 5033730115) (lf 127557845844056) (lf 5033730115) (lf 5033730115)) (lf 1153058410315186392) (lf 15302230106)) (node (node (lf 10625756950164884652048) (lf 828752500516749320) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 128107668906121) (lf 3309863) (lf 12214517814))) (node (node (node (lf 1368199) (lf 15436709990) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 1044943975133790228) (lf 12819243183) (lf 12819243183)) (lf 12765570287405265141786) (lf 123154362793995)) (node (node (lf 792721505079361672) (lf 1130496975025029142) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953559227) (lf 7969885242734605287460) (lf 12953559227) (lf 12953559227)) (lf 128108541542600) (lf 7084369465202851627036)) (node (node (lf 102814874558611) (lf 138003608895582) (lf 102814874558611) (lf 102814874558611)) (node (lf 178125716103172) (lf 1071978770393186374) (lf 178125716103172) (lf 178125716103172)) (lf 141303889002688) (lf 12885426228)) (node (node (lf 2885984291) (lf 130854232850440) (lf 2885984291) (lf 2885984291)) (lf 13758972044) (lf 3244351) (lf 918844287629197370)))) (node (node (node (node (lf 548883) (lf 125358017347648) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 792714907673067532) (lf 125355399856260) (lf 125355399856260)) (lf 1513262256589701136) (lf 3162443)) (node (node (lf 95118293049477) (lf 16643981402) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 972878684648833046) (lf 12282388643) (lf 12282388643)) (lf 123710025179297) (lf 102263910252602)) (node (node (lf 1220741) (lf 1130493677161185312) (lf 1220741) (lf 1220741)) (node (lf 106115691372703) (lf 108864000622662) (lf 106115691372703) (lf 106115691372703)) (lf 1859763) (lf 10469720092)) (node (node (lf 846764701413228684) (lf 1130522267282505802) (lf 846764701413228684) (lf 846764701413228684)) (lf 98531217821735768226848774) (lf 3260685) (lf 918836590779252790))) (node (node (node (lf 1597603) (lf 112163608510536) (lf 1597603) (lf 1597603)) (node (lf 10994520702000933650442) (lf 1071944681639903244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 52232775720983) (lf 3277151)) (node (node (lf 1187979) (lf 1130514566271811592) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 891809493577941018) (lf 101717107957927) (lf 101717107957927)) (lf 127558718603428) (lf 125357748445256)) (node (node (lf 12416458903) (lf 1130512369127571492) (lf 12416458903) (lf 12416458903)) (node (lf 141300197744817) (lf 127556101013566) (lf 141300197744817) (lf 141300197744817)) (lf 136356019617974) (lf 125357211877440)) (node (node (lf 12819112095) (lf 7969660047360073564168) (lf 12819112095) (lf 12819112095)) (lf 4899512329) (lf 3326231) (lf 8265042165009354391606))) (node (node (node (lf 11074117765) (lf 15302492246) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 7969714097152671875092) (lf 103915460010125) (lf 103915460010125)) (lf 1843417) (lf 3473785)) (node (node (lf 1140957193) (lf 1130488178797658132) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 7969885240535582031904) (lf 136352328261814) (lf 136352328261814)) (lf 131407143526599) (lf 1106010)) (node (node (lf 972865490509791368) (lf 1130507971483648042) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 13624713411) (lf 15973810360) (lf 13624713411) (lf 13624713411)) (lf 1153058409375531192) (lf 125359359361120)) (node (node (lf 10805829789) (lf 7305676339897124077576) (lf 10805829789) (lf 10805829789)) (lf 1044953874296242312) (lf 3260715) (lf 1026943872557383734))) (node (node (node (lf 13490069641) (lf 737366) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 1071944682310991894) (lf 16040452267) (lf 16040452267)) (lf 6510338135) (lf 1409163)) (node (node (lf 1812127763) (lf 1130514567211335702) (lf 1812127763) (lf 1812127763)) (node (lf 12953559197) (lf 101166882275366) (lf 12953559197) (lf 12953559197)) (lf 16040902830) (lf 918836589034422300)) (node (node (lf 837755303000948874) (lf 138001998348358) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907840311491) (lf 130857454780510) (lf 125907840311491) (lf 125907840311491)) (lf 3227907) (lf 125357747929140)) (node (node (lf 11476967587) (lf 7305793433487435923464) (lf 11476967587) (lf 11476967587)) (lf 647243) (lf 3375425) (lf 1008918479200059450)))) (node (node (node (node (lf 1138821) (lf 1008911876090413120) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 7305577262904345001996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6107586579) (lf 3244369)) (node (node (lf 6346382602072256233604) (lf 136354877866086) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837769598262853778) (lf 7305766419586253045782) (lf 837769598262853778) (lf 837769598262853778)) (lf 1153045214564909216) (lf 12483387450)) (node (node (lf 47832447049751) (lf 1130507970812559392) (lf 47832447049751) (lf 47832447049751)) (node (lf 864796144299262110) (lf 15973417136) (lf 864796144299262110) (lf 864796144299262110)) (lf 991351) (lf 126454307012636)) (node (node (lf 2214846491) (lf 138004280311896) (lf 2214846491) (lf 2214846491)) (lf 8486430125394151096454) (lf 3244303) (lf 1026922981836144694))) (node (node (node (lf 2483101701) (lf 1008916274136924232) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649251) (lf 972878683977744396) (lf 102816082649251) (lf 102816082649251)) (lf 103367511432038939215151174) (lf 3490145)) (node (node (lf 1695889) (lf 138004682309640) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 828753601639006240) (lf 135802102669479) (lf 135802102669479)) (lf 1892455) (lf 13691347034)) (node (node (lf 14564139159) (lf 1130496976098770982) (lf 14564139159) (lf 14564139159)) (node (lf 7121298999747529801888) (lf 127556503666756) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 206716307161176) (lf 1117002670294368328)) (node (node (lf 14966579355) (lf 7305586267904576503816) (lf 14966579355) (lf 14966579355)) (lf 128106595147973) (lf 3375389) (lf 112162400550966))) (node (node (node (lf 13221798021) (lf 15302492250) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 7305658332095684329492) (lf 846771849111306380) (lf 846771849111306380)) (lf 136904298930377) (lf 3219847)) (node (node (lf 139273) (lf 1130496974890811412) (lf 139273) (lf 139273)) (node (lf 1414162721943142426) (lf 1044957170078826528) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9076870068535266394278) (lf 15033491552)) (node (node (lf 972878685320413320) (lf 1130522265135022122) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14161600707) (lf 8191246185913173721150) (lf 14161600707) (lf 14161600707)) (lf 2105533) (lf 1867948)) (node (node (lf 12953329821) (lf 127555161096200) (lf 12953329821) (lf 12953329821)) (lf 113813212455107) (lf 3522869) (lf 7379562422871689527354))) (node (node (node (lf 352267) (lf 1117015860944044118) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 828753600967917590) (lf 106114751783085) (lf 106114751783085)) (lf 15034212558) (lf 136348502523956)) (node (node (lf 14161191059) (lf 1130493676758532122) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 855785095410728998) (lf 35738356244535) (lf 35738356244535)) (lf 974899) (lf 105563585773596)) (node (node (lf 18143888236557) (lf 1130511271360757822) (lf 18143888236557) (lf 18143888236557)) (lf 15369576645) (lf 3350935) (lf 6040502324)) (node (node (lf 12013854883) (lf 7969885227341442498568) (lf 12013854883) (lf 12013854883)) (lf 6375989323) (lf 3547567) (lf 12482953274)))) (node (node (node (node (lf 1138823) (lf 125357211205696) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 1044916486805815308) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14161584277) (lf 3178841)) (node (node (lf 139275) (lf 1130491476527284232) (lf 139275) (lf 139275)) (node (lf 1387137825643986964) (lf 7969885235038023893014) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15369789635) (lf 105562176700480)) (node (node (lf 84023517546408279781031942) (lf 1130525562998865952) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 21475369022) (lf 130855172702278) (lf 21475369022) (lf 21475369022)) (lf 974951) (lf 100067101556790)) (node (node (lf 2080595991) (lf 5460866824533992112136) (lf 2080595991) (lf 2080595991)) (lf 1646665) (lf 3178773) (lf 918839889314185270))) (node (node (node (lf 4630618117) (lf 8486511190180933402696) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 7969885229540465754124) (lf 837765199679471754) (lf 837765199679471754)) (lf 66526963769431) (lf 3285391)) (node (node (lf 1302663) (lf 1130491476795719692) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 891813892027105312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 131407277777123) (lf 123154362794070)) (node (node (lf 12416360585) (lf 1130511269750145062) (lf 12416360585) (lf 12416360585)) (node (lf 9445602264933327044768) (lf 999907981276201030) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141303956185305) (lf 11543461974)) (node (node (lf 8191210140627843104918) (lf 7305631303900850290696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128106595147913) (lf 3244321) (lf 13691699254))) (node (node (node (lf 319495) (lf 125359359623264) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 7305793440084505690132) (lf 4228243499) (lf 4228243499)) (lf 52232909840411) (lf 3408255)) (node (node (lf 11879456909) (lf 1130488178931875862) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150620029082) (lf 972874287541846052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 128108608659657) (lf 136354743771256)) (node (node (lf 50031738707987) (lf 138001461411902) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 1044953873959813188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 210014640521278) (lf 1008906378532012084)) (node (node (lf 15101075617) (lf 909828288926007304) (lf 15101075617) (lf 15101075617)) (lf 112163810721930) (lf 3359035) (lf 8265006138411358617658))) (node (node (node (lf 1400971) (lf 16643981398) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 855780696290476054) (lf 97318457409680) (lf 97318457409680)) (lf 123160269275294) (lf 1008906381149601846)) (node (node (lf 12013756563) (lf 138001058578458) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 972878685722574886) (lf 34638576148527) (lf 34638576148527)) (lf 2056439) (lf 109961632350236)) (node (node (lf 1279039888305635340) (lf 138004682752062) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 125907840311429) (lf 3178761) (lf 123151745499188)) (node (node (lf 8338730055520019054755) (lf 1044953869933281288) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040714443) (lf 3260741) (lf 1116994970223067194))))))
set_option maxRecDepth 524288 in
private def p22484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe43d54bc985aa0c7c5e485de98eb0bec3cd4c738a4211bc2af4c7185120a6a637c1b5063531b60d580f302e131ae2368908842306cc1084c6980fa1544079818502dd319e145830105a9306e06e8c1a98cb197432d8bd298c70a24313447b88f62272630c40509e1317e202847c98bb11c44784c5b8aa206e4159831a98b3036c6174c5784ea13c262ac0f317f9314e629854897e302cc05c8bf0917f22fc62a88b902ea22f262ac17b02ee233a45fc8d111ea05e445f4c4d8aa23132629c2750aa2313413a8c51818e13c2627c3ed09e1313618d82c7062d312e14481f8987730ec46f819711c1312608c80ef01d6233a623c9551766254a622c6450b85310e08c88e6988319142c14c3f915e2ecc456411f80ba02b4610811e83f30a6c0fc82d4987b2f4429a4c3b8332067c47a4c398aa2142c27f81af06520b0418d458b8cae162a61bc04f012d30d632b85ca9867065c0bb80ad010e30c62c986550b1130be03d8045012d30b6094818c8b3b15540228047032115de30680ad0aee1672615c597015930a63228606984f017c0308940842301f41084c25976626222b9c5730159308e32285aa984316ac32285968ae715cc2cc4c1f833e068c4784c1d80ea01dc47d4c1b80f6061c5f84c198caa169a5ffc0d912292fce056892f97e615fa496c27100ce0ac410e43a5925a22841d2892e8ad7154460d45498aaa15442a4856b00f62ffc60582711832094460dc1f5047d30666058975182f15441938c1385620c4a605cbff126a15ac60585091292089445b899d00c601140388c09878a0f1c21145738ae616b408c4bff8ad61524125896a97f7060c60048dd806a23725d0c14512e915b626f820e8ad715ac05c8ba08ad723342a48c11180e2484068826700e6304c4ad8c09174202fc0de81b9036a266c479890d02ee03bc02e8bef17f62ffc056825d1292087415181190b4e16a42b5856d0b7616cc0e3846d02c52e862a48c1104ce15445d04c098a923044133855118122e865d08316981323342a48c11180e24840158bfd121a05dc609895b0aaa095c0f6894904ba017c01780d117f601cc06381bd03720f844cd88f313262fbc077845f1811305632b85b2982723342a48c11180e24840688bfb04ce01cc2a88241047e24d4015802f007a2ff44868177010a16242b585b118260c5c06381bd03720f844cd88f3132603bc22f8162982715245d08c118aaa154412a825900fe09b46064c0f84b230360f7823e981715242a880b3016a0c5c13c896a93072ecc1f1898d13060d141d0857113360ff424046038caa180a2b8c3f100c2068c05685930b2e15ac2b886130c0e103c235838a9813058c05685b30cae1652603c1af0aa2099c1968316980b16ec0e34bff81de01745ff4c03838a02b45f985ba9803154403e816c868315542a9855106260c6c133834097d3142c27f806500ce0b045f443298aa206bc194831697ff164c2ca85970ad615b42b885bb0b6616ac0e3816308d6046a5fec1b517c52fd62de85a18cae16825d0c32712e9171e0408ba08aeb15d42e342118aa22fd2105c20b003608422a4c5490ead2fee0ca8551032e066448688f317f301f45fa4bf78902266a5fac0f902e12fce32a859297e3013404b4bef87f20fdc5f6c98d1766264a5f4c551017e030418d45498a9215441898975064e25aa338c1ed043915265f4855309fe19c416585488ce32fa4338854512e92fa65f4875c97d711a424c4be98ce22f9e21d82f517b3145c2ae8b7d96fa14ca338cbd90ce12f96034834d07311cf600e8737805e0822338cbdf17ca19c439b8999074e0eb41d9898d130622dc39e8bb300960f9c06d807097cb14241bb842297c715445f0c07d02e12f7e17a8b7e97bb10042404b7f8a2e2dfa2bec65b0afa191c5edc5170a692f662a984ff062b0b2c2a54313862a031418945dd818e0c5a2bdc57b0bb9189e16a85df0afa191c29a41f98c4e177a0fbc1f703f2144a5ebc45117ab13842a34bd38a2e157a5e8c649179f19642e94bcd86e6108a2bcc64b0af217cc18f45258a4a0e2421b4bcb8a56158c164854a979315f42f74bc78a46157a5e2c5ef0bb319742ec45d58baa0c842bc85f28c4f19742e845b78c4e19742db461d8cba18725e1c55105be0b8414982388b7316e45e0c64d0ba92efe1358238977b0dec1f24bbb889a15842a34417882e0d8c00985f90caa15a231ac64b0c9a18d25dcc52305f60aa20f8c1f103de2eba5dbc2df175e01fc0f7826d04712ed62008b9c87b30d541ec4bb381020fec1aa83e0976315842a742e38aa20ba41714baf8aa20b8a5d6c0b3016e11e25d5c401037611e25d4c2ed0ab127ee1d389fa974f01a41ca4ba58c12132631f85ac89831304264851283e707c40f98512974701a41fd839497430ff41f04b9f880a032a5cec1b108f12e6e294854c973302c405f81e0972f115c2a74b9585022e4e06281e0972313ac27385290a96154c2894b8f80c6038c0384b8d80c60f140384b8b81ca2e261998280970f09a427943d981020fec1ec447b915e117c459447788f6031c23b4b8585e215625c1c26f04752e06284855896ff14d42ae8b7d8c8e2dee32e865a96f315841658b7788b6152a5bac10102d52dce28e853696e3106420d80308f5f11ac20984608f5b1ebc3d684430f851ebe21f84410f5d) (ReplayFast.packedGroup 6 0x1f4151850b09fe154414e8105029e173406a822d063e0bd40cd82fd05f231fc16287fd0d2a1a9423980ad0b2e19142d581f911ce03ac62141f98aa207e2239c4730ab51a962aa8c66845b141c2a886a50fca20ac16b82d5095e12cc12f822d03360f042e5880b0cae16542de80ad0812072a2e6c1e504220724151855111c20c8c07586a50fca0b5c16a8bd304be1732633c22904a2095c06f82b298bb041421d814e98ab084428584ff029a315415f4c5389e224825e9c1a7034a2f4c16a865f189319642f04c3b80b603540cc81c50232308c2df48cf81660a020f2c1e511f921fe2a9856a83cb21fc63c887f0392142c27f8c8710fe079462988ce986f039414049078bda164243fc87f03ca233c0a188fe90ff241c43f4bc9869a0e52483c9070aa61544603826711ea0c5c0dc81bd11be242424b8c5c90ff079446781c90a1613fc480887f05660af40958c7a90ff241c2a9855101ca23d424d848b10020be441446e591ee1a0e06f824b04f515ae24d847683cb072447f82c703ca04bc3418c7b11fa0394159c2650501079647f81c911ea07940cd8c3b056624020f2c8fd0aaa04140c688ff03920b1c37288bf0faa23dc03d82a303ca24045e482b504ca237c2b5805d189223ec60e85ad04be079c31f887e9793072447f82c711f231ec11288db826622720f2c8fd0aaa04140c688ff03920b1c37288bf0faa23dc06f82a305620acc13388f911be09ec02f81e5189209142d688fb183a18fc12e887f8b9e08b2372c5510dca1bdc37987f785120be45e447d580f6037c1258c368d07301c47e430383be126a152cc850be507e60fa826b047d072615281f90602155418181c110fe072446781f918ea31f42a982f50676142421281370296237c3ea889c8393236c0db8be301d201f42a8816d02e607e4152887f06061fdc180868318ea066c08c85a70caa16ec0e48c11890611da46dc1f9054a21fc18187f7060208442aa8c7518fa154c17a81c10676142463388db0faa31ac6084c678f9a11c463347f78602070403e85530aaa31d463e82f5067a154439282770fee05b40c980950f7d1fde10887f698db092c13f468584ca0872182c37b09650c0e0fc82a5060221fc15281f918ea31f42a886830d0a1f343438303060a31b464481d703a6077c0b687d1119e11b401a890908fa0fb4200890301ae24be1d480ad125e01b2644cc8903f21a1c3e68c7518fa154444e81ab02da076c3e8846d08ee22ca644c87f0a12051c2124c6d90fe07e463a8c7d05ea15542a9833b11ea234410888e10faa227c2848c6b829610923eac0eb0aaa07e463a8c7d0aa60bd419d82a5060a0c0c342868310fe01ac08c82cd029e16b43b087d5087618fc14485170a6e173c32486590ba6178414d82d7040608b243fc55110fe01f4079810d02dd304645987cd08da30443e84c6786021f1a62ec42f090e21d243fc1f918ea31f408288ff059a0a9443f87610faa19c61448671053921fe152830103f118d62aa8553027204fc19d42a583f231d463e82f5054a18d446f887f18a715542a9812b024e0cea43fc63510fd312e22784249823154c24c463584220a9431a80f317c621f606287f7818e13c44794635854a08442a8879b0a461424212887d0aa21ff422687f708ee3172152c5510f36148c34b81f918ea31f417a82a50c6a0b3443ec8050aa21ff4284842508761fdc29b841308e2192431484628c6b15542a9855111fe322419d42a58aa207e434b8c7518fa0bd42aa8553054a201416688ff18da0cea152c1f90aa21e6c15286350ce3175c2fb865317b518d60828551053a1d922efc2650ce10d0631a848c83f307e443e890106821424212855112da1ff42ef880108da11dc4be45df88b6177c16743418aa21ff40798be3036e0d044be487d8aa207e443e887f036a324a2efc5510ffa0b342ef880490ff15443fe8509084a113c635880090fb315462988fe8c4f154419383128bbf2f6c323865d0cb62f4c1a0c4710fed07e60fc83410402312c3b043418682154464581f90bbe189c0da831b04da1eac193855504a21c92313cc670f9a154418d81bd191a24222efc1f90ec207e414482d50bbe179432e85f70c8e19945ed87d509fe154c2a5845b0f8e31cc3e8434192da07e43b08c8b03f21eac14482d50bbe19743238bdb059a1f520fccc8b051621f4100834103f21d9a1a0c87d0c4e25b41a088ff035e301c5fe8bfb00560064608820886830d040da88fe8c4f154443f862719270c6c633c2750a91189e43f81b5037a2424291862690ff21f4291890112be0ccc63381b712fa189e166862710fd319e03e855102e205b42aa802b003203cc104824b0325223632f86298cb218a243ec5230516319c16a85e30bca19342fb85db0cca0aa410a887d10fe157a43ecbc70a0e324c648888d08e221f2649c88908e221ea648c4dd095d323e3c084710ef9319e29185350c9219642f08c668c4f0a2c3134c8b99160a2c5e4487f911e11c443f4c8d88e21f1a2e6c22d0232308c2e64c8b8ec20a245e44c898356075c0b64c87858e0afa642c64d0c95320e6038c1098d711dc6354c8185120a7263bc23f129d31d618e855118ee31d263ec55118f931fe2a8872905f21cc263ecc770fc931ee47c89010a1613fc2a888df058a0a9c63b879a98f30c9c47f4c778602)) (q (ReplayFast.packedGroup 6 0xe54042890112be03bc2e98c3b0b4e05cc0bb865511b223142bf806d0faa00dc4954085810a0e541d28c69018e03140e285c589e224320e2c19504c208940e080c7018a016c2aa85530ba616ac32285c50bce0cf418384f105a61b92042c39518d20e940ca80c500b623e449e85d3010a16ac46086450bce071449b825f05a60c1a1cac3a5072a304a2c7c0c7018a13c20e2c8d31271021663488f900ea0e9406a819502ee07142e0863f0b1e00cc042458381de01d439b8160872b070463480d5032a031c06280bf00b615542a982a7120220b403a80ef0d0605cc0c78631038a0cf42df85c111a6191431f894f0ade160c2d5859904ba046c056892300da004c1cf838706860e544bc49238166031401b8c6d12551a0e153882d0226236449143a58226154418e83a505460c4c34182a70c6223644168923924600cc01b88c512561f545fd492398d2240407780750382044c0df80d5018e02fc05c805b0aa601b42bf86550ad2004c1a183e108ee25ec24d8347069225dc4bc83b5072920b606280b90aa2078c0f58c768c6315441518313054e03540ca8173105a071c2df86450b0618c446cc39f018e02fc1d483af12f22f244bb482d838231a42a882a30626044c60881be8c6315540e08c69031e05cc2a882a306260a9c4808113037e11a406a805b00da00dc3188bfa8e6f16cc32b85bd1822071a341c31d0aa20e94151831305f624f21d2c31d01aa31a40ca805b074a171447c80750ba6169c2d686550c7e16242cc8683015a20b44918037127224ec46c8737118120b663488f900ea035449c87d5118200cc39b4683905a24e22e2cc69016603142e2828111f917160ca805b0ba616b431f85c5045a08943414905896e13d239bc17701091b964ad86a512691a0e06380c50bd607ac12e8217096e13d44b543a5863a07046348555031e24fc37280750aaa0704634818f00b6065437285d3044a16ac32285b501de05cc06283a502c6058422f86310bd6259c11481bd0ec918c606288d30d0624cc49281bd0c6224aa372cc69018a089437243a582e60354634819500b60e9431f85ad0b82174c08e81c7120a120c5d98477120610cc48443a5838203542c2873707491b9637288fc8e6f16642aa81c118d2063c06a8195018e031405c805b0aa200e439b8bb307ba0f8c04a898104760fc44a8825d01591cde01b80c50e6d0e962aa8c69031e0634062805b00d601b411283a50e6f24c43418962874b013406380b917660f741f083e3074a025439b493f8aaa0704634818f02e603540898195018e02e402d88f900ea03bc2e985a70b561954322857f0b6a058c637894317660f741f18941127e0ea401c806c98df142c27f845f128e06f41628c75127931ae12f895e98d305641014c67818e03141fa89891336315626984f49827031c06284f11291262e2698c131315310e25b821e98630c741404c13818e031426384f4981b154417c8792921f244c352890e97fb13c44bf4bfb92be0a9c47448bd819a035406788f5117a0ccc1258282924f15441338c6e8c6303bc0cf807705a60a9c0b085d3184616d22f5c551124e252c03f8c0c8b3707ac2cd830705a62014486459b8bce17ac32286310b86166c10b80ad096e2e1c5f74bd397a62432352c1ef0d492f7e13184f097a70b4c4ad45fd8c8a17f24aec1ef04a924b62f6860c91b3096c06f88d3126e097c49e83270501234e03d8551048a08ea416c3ed1292201613484f08fef30c405647e5809e091c0f782088ecb252c169895e8e631544609472980fe07e238cc2a506451a962a8807f048208f234ac1ed1259197616981608c97016c067864a8cb700cc01a88d311721f5446c464b810a01b42f0cc410b19174e07781188b9b0b4c11545c9882611ac231429981ca0a62164c551059111ce03385de859306d413383168533084428584ff180e0acc162427b89e225aa116c0c5119d089e03b822a840707940e4827b053208b4108850b09fe080c5ef82c4840709ec0e481e504060a641168bdb0c9e19042e48213044d0a66108807d0aaa142c27f81ab17f6320c14c82be84f7080c0f281c900d60b242398c55058e17340da8c4d04ce249a0b6c07d0aaa1544132827b0166037c0b68be301e6064a239c1e504060b2403e8551035605b40eb84730b9b31fc4954473980e249a164c1e503920b2410482110a1613fc01581ed17fa0b12164c07d0aaa154400c8053009e05bc0b881ab03250a6616281f904aa039419982b284070b240f281c900d615445ed864b0c9a17cc14c820318aa0b1c3b2876705fb0be418f429983ca01f410081ab17f62f8c01584730aa2072410882990e321ca43fb82c70e610b2610081e5042201f40e48551045a07040d58be317f600ac14c82fd08e61ca43ae87f705921cc2239c5550aa2096412b8263047d0bf60e485510f161d9464782c90ece0c8c17c85f10bea19642fb85e10cca0b5427b855e8533142c27f82bf180e2572116c1e5039201ac1168c5505961e2a116c1c903ca01ac62a82cb058e154441687f71009080e10081c903ca01ac62a82c7042201f42aa850b09fe15445ed82030c960a2414c864d0fca1ca42f9831f05ea0b140fc86a504ae31a446b4203839207940358c5517b6192c32685f30c8e197432d86490cb217842e9851704060804163805b0422) (q (ReplayFast.packedGroup 6 0x1544001831b075200344c8834907de016c13d82a313220fbc06b807500b6181c30486450c7e165c2d680ad04ba251c15c85d30b050ca6006840313120ea41a480bd07de035c03a805b034200444ac825f015a165c322860704f70e3400fc4b709dd00462a881f912450036006826904b6032405d845f12c62ecc1f083430e6e2582006c4f1001a004422f85530aa2100c1ff898512f609ec2c1843308da1fd424c8c0712c5004646c801f04be117c0d1800d00ea016c06b83f3015a16542cb86570c8a172c30384f107e6030c008401f88be007c194808107fe00941f04011880626141d48011045515c6000806c8023016c0f1801103d60e3462189428653117c00f88f70d06311a00fc55112aa01fc0fc865c801b056c0af8905001a007c13a892512f9007e47880030aa224944be831b062e0a8c18e8c3b123e0ca44b9400d801a01d400f808107fe0f841a1882d04b609d42b88306905b236400fc00d08be24140af815b000615442c1897b04ea0c6c18b82a3063a30ec48d832912e1003622f855105a60034011801f004a0304061823f10592416482892512fa09d4494cc5b12e524962a882d312b201fc0fc826f124708fc4a381ef044a24ca482c065001a248c18382751209248e22f8065001a09ec04083ff07c20d0c482825b0e6d241622f827b11b30ffc278427b92f609d462d8970801b117c2a882d311b2003403f81f904de08fc0f7827b11ef1544476c07f04de08fc01783ff07c109ee13d894291b30b4c341c45f00061a0c45ec55112aa01fc0fc826f0cb921f613784f08d0702041ff83dd07c200bc1a1834f07d61a0c39bc0750ae3035c1d485708d07154412d80cb047e037c4a5465d847e250c0f7827b844a24c2001c0d7000502164cd843311e5000e0428c69018e0314001827b1206315445e465991e625fc07782d302c909ee2c7800311b21a0c2c780c5018e0214001865d037a21f413d8c690e5230740ca805b015a165432b85b30b961962341c58f12451976042865d0b1e031406380030a9221f232ec58f010a000c341827b18d21ca460e819500b602b42a485950cae172c2d98c1d032a256c32cc5e912fd09ee001827b036219622c1c8f108be23ba13dc003010a065406380c511ee06f40dd827b11da197462a897f05a623cc2c189208cbb06ec0de800318d202143948c1d032a246439b865c91db1ca44a98c5512b521f643e825f12f231544bf487d8e52253c4a98c5510f91976476895312f203bc32e427b84f6163c00188d987de2fb22b7c6450add09ee47b81bd010a1ca4482827b0b5721f44bf427b91ee241463480850e5230740ca805b015a164c2ca85970caa195c32285bb0b9616ac490815b02e606ec0de827b18d202143948c1d032a016c0bb88d90ba611dc24181cb054631d44bf48d991761f5446c4923810a243e394895a920b000c04280c7018a262c27a4683818e03142788bef1312319c34148f7800619662c785c39336117c5f6430792f225f45d9845f12f50036623845f12b1000e2c7854912460fc42c78c69010a1ca460e819500b621f405685950cae16cc2e585c3060e06b447180030cb20584006895a91c730745e9816501de23ca001c0030b850c1e04287290b1e256c1838c69010a1ca460e83f1032a016c2c7887d015a165432b85cb0b660b4c006816091af244c0ba88d6860f000c63480850e5230741f8819500b6163c43e80ad0b2a195c2e585b3060e17a61698165001b0034115430782e631a40428729183a0fc40ca805b0b1e21f405685930caa15fc13d8913075205dc46187d5124a00dc036400398d202143948c1d07e2065402d858f10fa02b42cc863f0bd2165432b85cb04f6056c18388e3000600dc115892491c731a40428729183a0fc40ca805b0b1e21f449748d991ce238c0f3822a860f0214394887d032a02cc06280bf03da08741518c31060d22f6634890c90fb097c4ad482d87c22552373cc410c2d09ee06380c504f508be12f82d3002208ba341cbb3132119e6219811e8cb331a4042872917a5190e4c683f5132518c62c980ac810b031c06284f10109179e4b484c512c1074616987f8810b02140dc81d10b9f2524130897e83a3035c04281b903a2031405c8551129225fc4cd85cf12b608fc0f782251269173e634890d00ea065402d8bef015a165432b85cb11891716612899083a306ec042c87d0a1613fc08980851826173c32182f5058a07422e1cc690b37031c06285c483a30a9c1308c69032a031c02d822503a223d441688ff11fa23dc19986a5117a19e42cd88fa83a308941538261032a031c062805b03a2245448781eb05a60c1c2f386450b86085c482892083a3089415381b103a223644b9833312cd0746062863105a617ac32c8333072a056c23686e703a21e9232cc94d0d4a24a2318c5510c621e4a321c6831245173e06285cf018e1a0c5fe44fd8cb2190c27e4923818e03145fe4683810a044c06380c51872314a2e7c31d182602140898c690a1613fc17a82c50d0620b42e788d98166031414089668b9f01d41538261032a016c0d885d30b5a18fc2e78225122a243c462c1eb0b9920b648481b111e91a0e1538c0d05f218c62a884710f21169e17d8790874b0bec60643958aa21e8c18087dc810b021406380c5038b13c42a44085874a0354634819500b6) (ReplayFast.packedGroup 6 0xc1f883ef0b8a234c5f6400d85a60a9c3c94003810a25ac001808512c2100c2f384ec800702144b5801118ae004449880030bd20ea400f807500b6021463580ad0b2a195c2d985930caa15fc114800d0eca0f4a00fc08512be252c47b826f003d0046042896b002203240018551080a07141178bc9183d071620280110192021400680030aa2071418d82b910de17ae4b3843311d107161ff80c9010a01d402d81c500221ca4042894a8b2f06844824011810a25ac04284050022068c4b34011810a17ac008825d1271004600180c90aa2196418b83ff002201d402d80ad0b2e1914303865a8bd703240428939044a17aa32cc3ff019202144af801f810a01d402d890f003d0716635801f803e02b2042c003010a07141f683f107de2fb44b48923130917a6240822e83a3122436541c5838a07442f4800317ed074632c8905038a0214132872900ce00340ac80030aa2074407280cb17a61a3a0e8c46903a119660e285e992a202120e2c1c50a9207140428c17080a25cc0e28405180e154c24c800d110a11bc43741f98aa21fe423787f2838b021400181c50342067c32c88ea838b071448280850e5207142d5807500b602b42ca86570b9616cc00685e903f119664b68067056a1a140158124838b0214394800d0aa21014201822f038a25e44a982d30ff908be0d081a312f9071603a805b038a02b4117865904be25b232cc0850e5208bc4a646118aa607042448499110907161ff81c4845f0ffc20280b7010a0994394807500b608bc0e280ad171215c648b825f122508be0428729001a01d402d8553038212640e280ad110a12244be825f12b107160428265003f007c2cb86450c0e165432b85b304f60ca45fd897a810b000c04283ed07e212042e24085845e021413381c4845f08bc2a48084845f0214201855104ce000c18b832712de02141ff855104ce000c18b8327003e25c41a4827b001a01d43064085845e02140018981090108be11783ed07e20fbc4028bec845f0214001822f09010f8603f826301950f7604083dc845f021420285cf045e0ea449f422f880a01d40d0805b015a165432b85b30b2619542bf800d07c10216042822f0b8a15c440289048b8b0fcc1f785c48ae308bc40285cf00ea068402d80ad0ae20ecc0fc81a100ea00342ca86570b66074432c8131133115c62ca86570b66164c32a857f0342003403a805b07c307e416983d38ae20592117c085045e25e42018904845f0fb4042800d00ea016c0d083e10b9e02b42ca86570b9601d40fc822f0b2a195c30883ed001a01d41e98bec87c306841f6807507fe100c4c2894104c202b42c985950caa195c2c485cb0c220f4c002822f12a61cdc04488c6810b02144028905010a20142e783f1001a01d40ac800300b6142c27f81a1015a165432b85b3117a039446b808107c2009401680cb04c6238c341812491b324dc39b88c091af0fc400688d70b2a195c308807507a6264a46bc349132522f640281d18aa612640068551133624840fc848903a10216042890501920fc4006807507fe25ec1a4860d0cb7007c13d460d8c0a195c30883d2810b0ea41f8807500b6068430685cf015a164c2ca86550cae15fc2d988bd010a196c09388dd00d9196e061800d02b2000c02d85550a1613fc46b8125057a04ac036818d006e196a45ec5970c8a181c2c986550afe0ea41f8885580b62fba306c1a107e201d402d88550c1a2ff40568261128e10cc21688e502622512306c3ff03420ea41f8807500b63034056825f04c222f449b83490e6e0e2c460860d120e2362606c05b0b2a165c32b86450b66181c5fd838a90ab0ffc0d083f1001a01d402d855309322ff4056825f04c2251c49b89110e6e12241f3885497fb0ffc06483f10b2a165c32b86450b66181c5fd801f065104de061850b09fe235c09281370579235e0d080c9017a01d42a8802b01d203c411f816502c60b4c46b4bfb8342003403a800f0692059416988bc925302b4610811a801b0034001892909012fbe036800507152f2615c831a9317037c4bf498381020f82494c929001a260620289049253035c494497f80ce099406548cd92b61cdc4664977875e103a491c08107c20d3c01283dd04ca248c0654929801a000c49483ed090125a61398c54925324a40068003127e12024a8c26509e124fe2008405131924d605b80c904fd24c613984f0925f197c2ad492b880a2012494c92904be01d40d0805b015a164c32a8613001a0ea4608840e92530034469896b03f3256c03f81f912920894372492587e20fbc4c2490f84c224e2469c003105b1014240473784c6234a006c00d13360034482800d0e6e20b40d18075121d248e06f83ea921f035c12f8bef00b602b42c986550c262ecc4c68bef075211b4207482d801a20b4482c54912fd20b6416890504c600344b54905801a256a416c00d01ae243c00682f50b9e1cdc5f781a300ea016c05685930caa162441648d980660222416c08100ea000c2a8895b047e00bc0f783df126a260c01b808911991cde22f800d13251a0e09782bc8cbb04bc4b845d3816e0a02008c971064e258a006c00d00220ffc2e984f08023003400885d384d2259a008c01109e109ee1f7805b069209ea194c05b04f70ea41c64011801a264405e840313120ca44be801112b209ec4948c1e84f7)))) (q (q (ReplayFast.packedGroup 6 0x8c001847b080a032c06d88a688f7154c2aa833d07db154c2a8891512ce117c24c8489103a0be43fc41a18b1e00340d08962867305144b8422b8aaa154c0a2833883f3000c0fc88a68343068400689388343003401e81a1105a07e64b3845f028a155428584ff0aa60af419c801e83430034487805f034201d44a582d303d608ac0dfc3ef17fe02b209bcc2d185d00f600188a6801b00342cd803d08f6241201ec47b1326154400680c5017204dc11f802f09fe11ec01e80c7017e141c284840d0b2e135c1cb83bd0772108a09bc00d026e142c27f856f058a11ec01e840d036202cc05f81f9008a160c4ce41378a1613fc2b782c508f600f41c2800d037e04dc39b838507d904de4ad82d3026e15442e187928adf00340d6847b016603142aa8553081a04cc19d82808ad7117c2bb447b8b1e00321cac14b0ad50c1e23b80710407116424d41f98aaa15441f3818f060e0b4c1018395054e24440fc88c0872b154447081f911750c1e48989371186239c0bb82a70dd107e60bb86ee83a3154c24c80030aa211ec459889f09121fe20d4c2d30b6500f600680c7100a241400680c7100a264c00680c7100a173c27f850b007a0b140e881b103521cdc2a8894911e62f4c153879a8353190c61383e70aa2252447981a9054e0b4c3c741d1807a00340638805184e031405c855103f2256c11f81e3060d00f600680c7100a173c3218c2700ea155428584ff0aa606b40dd840d0c5e256c3528133057a0cec00f845f1266247c39b803d119506a603a88cd0dca248401ec0d3007a30ca006c1a9121a06a448281a9001a1cdc28584ff03a20e145ee840d072a0b141f6c3e707da2524153856e8b2f038c011801b0b070efc038456f8b861ee21cac00d00fe15441318395047d07460d08075035200340e8899300fe098c2a8823f184e078c114830780ea23cc46686e5131a03bc2b741d189fe06a43218c270aa2003403f8263047e00ac01187370d4a142c18381d083531544006807f04c608fc39b80030a1613fc1f38bdf080a100c0d489091206240444e88f9072a0b1446f82a708661eda0d4c00d17be100c202873707ce154403f8263047e000c0d488ab12f625f44bc839508be23ac219884a835301d40d4800d00fe098c2a8823f0e6e1a94613892b124a07441ca8583128623bc4c288c91322098415380ef0866034c08f4583925613fc28582c5100a02dc61380750e6e0f9c2a8807f04c608fc0f1802300361a94114855507da03bc2c1845f003e01c42cb8635054e064446a88d902f21c022cbc7c1086610bc237898708b21f222c1c9891266232c2b7c349007a034c04480130ade16321f6c3e70aa2160c3f683010f710e5601580230a1613fc183c133057a04920e8c0031146228444c8261007a034c3fb8088801b00340d48597121906a60e88901125606a20e8c92b045d04de09b801f066625d209bc45f0b060a9c4a3400d801a24140e8800d121a142c27f8137058a0b4c1018949054e23ca101c5510f3507e6169850b09fe0b1431781f908be266a0e8c95b001b079409b81d1040601a41c2840317ba09a400680e3019601ec1f38395060e1ada1cac55105a61a5a101c50b09fe0b141ca8c1d184e201449583ed001a080c4bd893d12f225f447583490866117c3e082150c1a0e42101c92b100a1544169820303f2160c2f48943130a264415384330f2107e600f81df03f117a62a8858308be251c4c482a70f2210c40a3899484070fb46138553093207e42c185e901de250c4c289910c0e080a0fcc5510f2607e44a382a711e117a61f6845f0b06251c48f80ef054e03642b9400d8a1613fc16280030aa2228c44d88ab08f600320e8c2690a1613fc1628003114a253c4aa893711ce018c07182a703a2100c34380ca83a3239c495895312b210cc22f87c0826f074409b890d0bd219622bbc5530aed1966206812d120a264c240862f8aa6266c22f8577893215da2f4c137081a04b409b8c1d03a217a45ee8395120a0b4c61383ed129224840f580d9015a08ae2ca86570b9608aa2f4c9930aa612644cd845f120a15de2a882d30ff21224490440d800622da09bc805026e000c206812d11391036202813700061974206812d116510362018c2707da04dc0e88395183a15dc32b85950c0a02b4096845f0806309c20283ed0006154c2a888ab115a0b4c1a4840d0ff204c4249440d88de10322bbc12d0b96000c45188c5115504de1ca857711ea036409b88048aef20140e88395080a04dc2bb86070bd2036448f460781b2246a2f4c2d30aa612642d9c45f03f11036206838a8aef036448b41d192b6000c452812d04d2000c45280e311f6255403283950aa6244c06c8137105a032c24c895908be07421cac39504be097449e4395872a253a09bc403184e10141f68c1d015a04dc2bb85b28bcf25c42e2c45f12e516ce05b85a584d20a022bbc553080a126400185550676236c0018577026622ca2bbc0030aee04cc455457780060b4c099847b03f104de2cc863f0c5e165432b85b307da253c4aa88fb12a62564489845f091211d4216813712ad0f4e31f85a485930b24493832705810e96635894a872b098449b4203854e19e2001c00304050716301857e835306940d488f104222422042c05b00f215dc13d400381ae000a00fc3a5072900465d984da8007) (q (ReplayFast.packedGroup 6 0x17de2008ba68beb05e408345ed8916071a2f5c0b501660c5a127c24f0ab117a61a68ba68bcf00bc1c145e587320d922efc1070bb7046c60c859e8baf165460245cf84ea13ca2e6c34d02e1172e1a2838c8b8317042df45c58956082a2e1c58d0b83165c08343538aee0c821a8c35306a2144a161c27506310aee15d85050585105e28e8c62882b105420b408587ea02122d9c0d712ed16c6039864a8b5b15445db45ab81ca2e520cac1990329160e034858286530fc419445a3876627ea036c05b00d90226039808882c701d40b1416580ea05921c6c06107190e2e030838a872301841c8438f80c20e3a10bc05f042d046e02e811a823b017408e411980ba0462043c073010d0f5603c83d48b3b193431d459b8c9a176a2ccc6450c41165e32285a28b2b195431840138caa004a2c9c6550c1d15de2fb85f48ae317dc2f2456b8bee175a2b4c6390c6d152631c862c8a17190431e44998bda18ca1efc5ed0c490f6e2f6861a874b17b4300439d8c7e188a1cdc63f0b810e6632b85fa802715a40094161832e05821cbc52917ad0e5603f8bbe8727015c5c6409d80f6027204dc07b01350876033821c86d302041ed435f81020f7a110c0670441087e033821e8447019c111423f80fe08fa11cc07f047108ee03f823a847b01fc11e42df8aa20b7a19fc069072d04960328124813301ec04c409780f6025a038c06300e10b962a882e485c3154417042dd8aa20b7219dc07d16e905ae03e816a82d301f40b4416f80fa05ba19bc06907310c1e034839a823f0f4408f4003800630fa169c35517450b260248b8e8533000c458422b800622ba108c00311590796001889a8393000c455416180ea03b40ba8160837f15945d4417180d20e720b6c1b1090104de19f8557066d047e006850b09fe047c10882c8823f047c00682670aa20c6c06384f11815047e0068c0705ea155428584ff0aa6047c160816d026e1cdc0c78129117e04d42a5887f02e2171447f417196fe1c4209bc16d001a13fc285811f058204dc0b88c0703ca15540c78129117e1714387413781c6003427f850b05822fa46038555026e00340dc826701c601ec0658045180e155428585070a12092c094807103fe0634090803101320e4c1b4835e82e324ac2a4416d815a047e006855104ce0c9c4678316803f19542d8400d801a007c0ac850b09fe084415f81c8803f05b400f81450079007e0b6895f02da258c0b6801f0e520e942a98555067a003401e813f029608ac02e81a5023e06dc0b888d1123a247c075842f037d05c62a984970aa225944b3842f090e205c17c87f4823f00340b68729074a08ac0d2805d00fa15440b880e907de047c14c81bf823616b431f8599037d0a6648e842f10fe247a08fc16d007a08ac0d2800d0aaa30040c980db0aa201f40b880e9005601e40b68729074a08444b5806704e6078c065821d12c2101415185eb01b2047a115c16d045600320dfc079037d08ae10888e8832b03ac08c416d803e019c006821100fa142c27f855102da06ac0b8802b0d0a0afc199829882db007c006816d12da000c455806701c609941158685005624145f180c7126105b600f82650e52019c00682110aaa142c27f8553032a0cec15f816d0bbe08be12b80df05010656006801f00ce0b4c342802b17c606dc108822f0166052c0ca80c70aa201f40b7855309320c1c48d88ef131e2644243842f0f860c043fa430782e60994394821112a216ac479805d05020c7449083ef00f2036460142d3803e099411780e3045508be00f800305a622da115c2c7050102b600188a8803f00340ac82110a1613fc16281c8801b007c47e801f001a24340e8890a803f007c4b6801f0aee02b200fc0ad001a0c1c1158145025a25d4139850b09fe0afc00f8c610bcd08ae0568307045e08aa183c03d045f02b4006830717420394132822f05010c1e00680ad05a614240a3813908490b4e00181d1116908be00183331151074613284c709dd02b60e880ad12bd07460568963001a02b401e872903a2256c169822f072a0c1c1f6c0b3016e1202183c7290aa60e540338306872b252c2b58966845f154402380450b3a22fc37941d1801a02b42a98555067a24c420283ec815b0744056800d081a038c13285550aa60a041ca833a83a302b4006826518c106a600188b4815b02b44bd897d08be25f43088916815b003439480ad12aa0b4c4c8891b0aa6154424c84890ff211c43fa40ad801a02b4394899b0ad6256a056c00d04ca1ca40e880e305021ca42b8859303c608bc0d480ac8ae3097c2b8895908be18422c9c265189d06a62a984990e52036448981a9123d08be2a984990aa201844a9898912320b4c244869083c7100c4b440ad845e1ca460e80ad0b2a195c2e585930caa184c2aa85530676165c07182650e523074033827f04ae011403882c7073e1a140f185cd12262564244840e8b2f019c16385de83a3000c45282d303a1068603f8b82801b00340d088fc8aef000c0a288aa83430684006895e8adf09bc27a447b80c6012403843398802136a0fcc07f0aaa1544607823a834300344b5800308f606840fc8339115d06860d0826f18a107e62aa800d034201fc1378551047608fc0f7825908f6037401180cb080a07e223dc00d12c600340d0826f18a2155403f826f0aa208ec11f81ef04b2) (ReplayFast.packedGroup 6 0x1a4031846900ca27dc4db8485085e246c35f491d87520ecc0348b1a923704ec24a49118a6a2f4414e433580d20cd41d483b314c90cd60348063122226b2198c33512120cc44774335866a2426034891d0752249219ac909066a23ba484c91b0ab1240624484330d7d1b4e49183a90da62404484892312520ecc034891f167924a62b283a900d223bc493c3b3163524961d98b3c9247242448086d300d2018c48e8923123e159447789d2924724741d3891f00c6159447789d4924320145ed491f8276126a48ec06900c627741d389e09237030c0338063004a260c48bc11f045524262278900916b22d4640490192121b4c21089010752018c48b89198742276a48bc90902861b4a484c9010752030c05f8063121211fc4fe490192321b4c48b890100d2050c16c49198da6245c03480630286277248bc0c3017e01a4484847916c1240620582830db22404369490988160a0c48486d8922b19245e788ac92032404484c4410d7d2406210890100d2018c01189f711f224241128914920301a40338901160d24561d98ae691f30ecc5b146d3873e01a40338063004a005447c8a57135a0f3453386d30706244e25589148da7102c48983cd06f61b4a48ac22514a5244e47c806900c626b41d9844f14c923e61d48063135223e44d3814912230e9c4d748f980c601940e0814f089e018c47c89b0921f182461484c91856002408d490d893a12ba485c4eb09d212742594909895618fa483cbcf05410836255824b0419240e4818aa902f228a2481c17b02ea2892474c5170ab5215604a83ea8db719245e7829a8b87170c04346d585b22772361c06313c9111e23f89c28507115414143cd80d20f341d483af14bd0f360348063135a0e844d542d987520ebc599428391f20a0c0338063002a008c4fe8b0b044a2d145748b6b05961b54107428380d2019c03282830ac62f2c16688f91602152c59f8a910a521b0a141c3cd0a56030405f806700ca018c165815505760b045cc831705b20a0a1e6c06900c6111c42a83cd09c6138436d46c388621b0a42ac447018202c4034806310aa0e9c1d9828113a52156357806900c61b542d1867b042a1ac429488e68dab1374474840b0da9111e29880c1016201a40338063002a008c48183cd09c6083c14089c9120e0fc4480806700ca035c4848a710862111c1ce88549213019c032803714ea01b42188585073a111a483c06900ce2bc2481c901018602fc0348067120611e45844903818602fc03380650d5610c423c8a78920301a40338063074e0ecc4e648e989ba138c47446db8d02085436d48ff844a275247ec34506c523ee17a82c48bcb17942c046d58cfe085436a46c38d86085433e48f9818602fc23f48f78aa2193247ac2fb178e23ce18f88f18aee1992394c2f10e5123be06080b1050123ae1128ada91d319ec10a86b091cf01a403388e5893a136242ac5850c120ea442a40ff8a1a14440ff40f581fe03d40c648e385d20b7a470c34507460e2a46fc01d004a00a40178b71084d2376201833e91b7133444d48d987c6235e1a7836891ab07dc10e48d3812e2346175855882cb117c0b248cf86ba144a10bc25d042d233607e81249197036c038473785ce1cda2dbc067043e009c065417f8b6e05fa464c42b08320e0a463c451179922ee24e88ba918b0bc404a825491870bec190429f820a0a7a460c563117f11542a548bd80f601f40eb818a9177137c25648b3804e0872336c31b1166020403d83e70cd922de14e88b58ad6194c29b462d866a18b2459c8b3066a2ea2459c2ed116301ec03f8254915f112c21148ad850e0a72455c07b00fa04340c848a98c922f3c638431b817602e4040831b001912fe25f8512914f0954452c0bb015e0a022bdc017004e083a155c51d055614dc2bd8652914705e451548a184d607d410f489f84ca226a0fec051013507ee0fd81fd0a2522762ab85530526144c0fe8bae913707b410f4899913212142458aca91332d742448ac8911b147c2ae487f81ca212e0d880ca905b100c183481784c609fa402cc650c8d1fe644684628fef010c08347c180ba24a23dbc0570f3712ac107479380ae00c23c8c52d0a25186e06480b7043e006c03842db836603e40924283862e0b6c30d427d850602d413e4765978217ca39bc309051a0b72394c09503251c3e2b185588ddf0dcc21546e988461b9628684ac8d9709b418c46a5880a13ca348c2cd0a951a3e0e0849688cf11c4233468786ee10aa2f1c5e317823202342c5170a6d1a0e1cc86148cf3192429b465d822210a232dc4a1093e00c232cc51b0a6e195e15283208cab0434212464d85d2156216bc28905ad192e2e4862b190a14da322c0190411190e1a683b5174d190602880988c7f014c107463d8b1618122c4c03b00ba034431e81951832162231ec17b010d18ee02280988c7306cc07c81688c6f02dc05a84f08c6b038c319c04b171918c60d282a702310226069803f0111134602483c700e1133e01680f501ee05c426784d10a250d661ac83570a2518be1f985948c5b0cc42ac45e180660ebc03685e1010d18965e2831e8c370c5c18c82eb0c35188e1e381508c430c6430dc28d175d1846193860f84ce0a02186c30d019518060de86008c1b122c2074607868a0e2a078c0f1024916f62c585bc8c0309d45cf45fb869a))) (q (ReplayFast.packedGroup 6 0xa1c14d48cf86b6233a4b8c2e7051a0c2416f496f804219ea4b6c04f013124fe17d893e8db71b6c5ed435386a61992310c16b0c4125ae14386da92d3192431487ae92cf14a426d4965816e260a4b1cc81053a0a1c3cb46fd82b61bf24b0c9070a6d257e085803092b72f4429c4959818e0c624abc471063d2556237886c8cbb0df432e470f85da1c3a4a9c443088221d24a8c0210d651a6e010869a9217242c25a494f84c608fa16bc15905ad2536082829c92970bd415447198e3214da4a4c52305f615724a3c1cf019525161ba88ba92870afc4a0c1b301f205aa49fc5d5115924f626e849d09a9126626e8498927315144de493788e224da28fc51f0ab5135629484d4926f0e245b34907920e19223b2c765064524ce19182a5854a14d2495c01d041d085e10b8154925309e412c4805900a14da493c1ef0965249626d84d709c22e9a48ac91516e5195e32b8b7292470dfc490c207096519ce0108672923f098c14045b98b720a82334c0210cd124760fa826b047d234e2a888d2899f100c267408581ae021248dc0d3010d119e20984668bc3034c2f04909806616c21eac3ef07a9111e0db844691f306dc0b5420d81be08320c4c03b031123761348b8a91830b3446048cb85f62f1a0cac05d0329160e0718582914715845cb46d9808a232a361c1b706750c6e2a8831a84df101413780ca8c87100432146bf820a0a82346c1ed04391a0e14682bc8cff108c281854a8cd70994111466780560064107463b83da0882318c5110581085e078815683d707ac10b45f38be6228c55545f58a5a127426a45db81c60a022d1c5db0b4627fa2edc3a911f1166e0808be089df036c31d44ed894a00c218fc517063d0f561a383d48977131446e439583ea0e520b4c16915e1111e1fe847c886b13b406484ee879b1574330859b0b3a0aa427c84ba870f099410f420d848a0796028809680b30d8c341840e804300841d4806300b2019410689b300ca018c0f2891c8663060c04c431f96fa156a02cc20d0bb600942fa806700c6016448e89c880b30f34227805908160f3410681490bb6008403180c3017e1afc219844680b3008420586bf086610d40108331079a10ec20582830db214cc32985770cce03ac02c831f05061b641308920863f03640cc83f1070e15cc0e582a7063d009601280c3130517d606080bf189a00321c3c5bf0b76308c2ca838702350f3601083a9079917ce0bd8175144d0f3601083a7079916a62f98c8517b50f36198810500ca018c0a7820d00c603045c589d4841b00841988063002a008c2ed83a10d86276c4e883cd007601044d0820d138d0f3603185db066201944da8909004218c421989d10bea16a42d083cd00c601944da80eb00ce272c05f80b1020e05cc22781e1065a0aec4ec82a70cf918c61e685db00c62424033806513c6123c20582830db218c433f82bb05ea2482318c2830db2018c03289b500ce272c15389208beb0f342ed8063004224241988065136a03ac03389cb0c6205944f1848f08160a0c49086d88bb70ea4010433380ca054a0b2c1a70866046a010c06902ca008416c806900422d04034802102ca019c57d8015004608943cd8ae2804300840b280690666249c0a4802086670ccc477402180d2008455f85f51571008603480650042176c3358199150519ae0b2833101aa00d420581c70b7e165c0348065150603ac08345db8bea0f32010c33102e600842ed45f580d2018c108891c804302fc010816a8bb705d4034806304222ac448e8aae8813113c24d43cd86620414113c06500c605320b4c22515b90596031806900ca26dc19889dd079a05944df819901d6046c61185bf01b2102c0e3817302f6268c03180690162005404b8169139e09144e9416981b2018c0348065136e0664075811b184616fc2d48c3500ce273405f802100ee09740f587c1044e102416881c702d205d44dd418982f60344043416580d2018c0b2814913ed0596031806900ca10ec08280bf0042176c4d18165137605ac0c1814e82cb018c0348065136e04142ed89a3087603ac10880c3016200540cf811b0b5230540c480970bea19ac35e842b02b6236434689f505d205942ac89f909222e722fac06300ca31720c4c06300d201944db80eb033e046c2d485a1182a176c4d1843b020a030c0b9810702c6010c4f788d913ea117c4fc814f00c601a410880c3017e06242ac849108f1176e031806900ca26dc075891b1376067c2ed85f4923700ec031806900ca26dc07580bf004205ac0b981070b3e165c60c858d0236028c04343cd80c601a403289b7079a27dc217891313f117d601d85f48b6b041c2cb85b49227030c05f8480879b113c1e649018a061092369c4ad0d93143421443cd80c601a44ee8065136e0f344fb8149137e1b4c24484710d911b4e0348063018602fc23c89f8879b10bc21e844105061b62198c9010da601a4031833112322772198c6d306620f32480c3af12010cc60a18330920301a436983a916660cc40a18a5e89331274256447588ea12642d746d386621084489891b0da60194031844f02920ea44d28901134d247631688ee9227246c198891d00d2018c4d68a670a8a019c52b839f122613aa48ec4210661246e198806900c610844d483a914b50cd628d853686631b4c031833112120cd448e89d5074e) (q (ReplayFast.packedGroup 6 0x1b5c5e4846f05062544034806307960ddc36f4bc98d8e2f1e35e8282978b23c455c4bc388a625425dfc4531773008435545c982b617224c7c10d131d2ede5e686b497470a2416a46bd8dae11bc23686bc8583019c032850f0a020b02154c28b05ee0aa25c1c06900ce01942968b830a1e0b12532c49d00d2019c5324ba18d9212ca45dc37711752de62958b788ae701742b943038aca0c0a487c05d121d2e7e1d7803900d91d963b28c80973309a443f4975889e25d2494c08b12512e5e03d83e981020fa25cac12105812e3e06d809a971b127c1b884ac9717143c28082be97130bbc0ed8192970714b426c4b7d894208142574b7583562f82203c477080d249e0188167124d23ee47d8578835f06bc365468f88d21a3c1904b6b80e2053a583c289160d2d9e1bd83ea968b0dc420c8428961301f403f8bae95cf02045734b0785f20b5248dc03f12351916015864495cf0d3c018435f86be127c1a784b295c703ac08d4add930600321adc35b06d12b6e227842a90ef1434259487190ee21c423788868bab175414d4ac584e2087a55cc2f90641040e0b3810302620632557c52d1552144a3c6c2f90f192aae01a806c81fb03f42894aa9851e2aa2513c0670182289a554c291006129e6139821e8a4b104c238852494e32dc4018810b0849073e0c98191039e2f82533c09507cd274628882bc8b4f0be42d348eb95de23ac4e84a6589ba14a426c494783aa251a52fc1af062d296e16582bc94af0a24143879494a722a45ed4a2b842a2ee2514c2f91119289e03280bf062e0aea186c44f08450c2e185830c944b146c355418786e62f34215841907d60f940c385c7092927ee281842293eb10644f2c36d0845275605a80b30631273e0ec849a84cf099c18c49cd91ea272623484928ff314a42b0845717a9156e290847108261fe42ad49c78ac2115c24d46918ac2116c34849c3887619524dec50d08321d6a276c4a309d915f62be88e8900b145c402464b887e192a27ec51d09f9266614689990d0500960128756937704344dbc455084926d61b98662919f0ffc467898293630d640b8464b8a36192a4d6c3fd07b918162d08604935311bc28f499180a206424c2c2cb0a99260615882dc91a704ec2a546cb975e1b2c16f48d1886a2c5a3c8c3fd06d10d962fc83648a4706340c880dd01350dfe24e8790812302441bf83ea879b148c1e647e580f602041f3477395a612245b5408d8dca0b72012c025011a0ddc1bd87698ee6102c3b4432b821610a2046c5490e7623442b388d105d604340eb842b0852064c0c6850d0a22023418284ad09a2234c16d814d0fca0cac16e48d3858e234a493c2df05c201fc372490780fa01fc1704831890a122c563475d958a12245ac46e585260a5401846db83aa064c06d814e8cdf12840ff42378a3614743e14025804a0dec39d41f1881620c2012c753004a08dc3ae874b05d615442ac86e5022219bc2368283124e12cc10481f1030a0fa439d46cf89ba1532231c563072d08de3a9802505d6154429885590ace118c39d823707d1198e0868453085513ee0868980846f024403d86cf046e249c36d87cc88c70bac23685170a6a19243238bcf0c522dec2af82f509f6118c0ac82df0a22143c48344fb882213ec331495f8a0610742a3494d91e6157249bc3091309249e28684a1093e257c214423780f625c439b8185124e10a411b8b708dcb10ac214853f0dc9234e4b887370612060c4938263026d227623888e88eb7136426b847d88062e9a012c2eb010200941fe844708fa03140de8bc28e2f252417d88f28e1311bc21f831e8cc72534214465d8a4215722d6c37b0931152622a89a888bb11745cd435d8e2e147c2378708804b0d743ab802506f60f5e1a7835e804b1cec3a58bb3004a108c3ae849908a210d43ad8735126e1d0a012c025176602041e884110a0614342888419096612b44c180c9016e0ffc49383eb009e025c5b888d305d607b40f882dd09b605640c282f508ca10ac2a4853f0cc6223444b435d8eae0f5c4c8837b05ce16b42148423020a10ec44e837b0852009428784a106ba09b44c180f3018e19740b545ad86f60b9c2868511083212cc4c185ad0192031c19d892707d6061416e8be708550f5e1eb899186be0d6c1ae834f120d227644e84b287af0dec1eb898306b60d74483c429084612cc082843b113b080448343d786f60fac1eb80b7004a02044d6842908460414026843b1322234c04b810b030a227401849ad86f60fac05b85310a1a26b425949af809a025a36dc287060a080436d49ad809e159c4694907920e14e24d5c2f50af126a6086842a934f31cc43749a5887e110c41c495588da25524d1c2fb18e526860868428933b0f8c215499b8a5a1294289487788e211b443b4999872a0b724c9c50d0a06264a32ec0810cba00c41a783eb030a10a2136cbaf05be09b411c49938436136a499c1c3126526462808515060a14dc100890686230a3418882dc931f114c212498d8386230a4c4c05700a610a24c3c551051a14ac2894927924e08e24c2c2c70d0515e62bc853492d325a4299498183ae064a493c4a1124d19e6191843b0382125227ec28709fa19e24bec47110e518860b5862105c125ee10a84bc92f30a3429682c092d725ac5b948d18aa223424bbc1c1064525d60ef849692e7) (ReplayFast.packedGroup 6 0xd2c14d829d05be07a4020810702b2167c23380790025058e28189c310ea255c3bf4117856a145428181170fea058c4e186850c922f3c638877882c705cc3bc865506020a2c21d8805055622d40d3804101d6177a08bc801056a05cc281828b0602195421d8685055620143248117022a11c45e78c490efe1ad45d18c7102c601042da42e785e2059c5d7824703150ad629687cf0a5a14a427f82b5170a159c60287ba856b14b415a85150a061eb417381050ebe22dc0128a5685cf10a41bd87ba856b14b428a85010a06137c1bb8429084612c4082843b040225843af427f87c60f5a13dc2ef0679098e06c862e84bb037c12288168003000431b8a20843b02d410e41eb891e078a0d2c1ed0f2502161cf82d280030ad44cf8a0f143e02140d28a0b099a00020d2ca0f010a01a42698263034a0fbc5108a1904d2020406541a584f6098c0d28a0d04ba01dc15a899f142230bc507808500d20cb402d84d3185631140f582a3144209a42d280cb0cda0c9c173427b9422283c3088c3484c7160c50741a5856a267c1128262810b160c50b832d09a61e9c50c827b141a01fc1f0897f14161f040328a03056a267c0d2808504c2172a0d2c199034a09fa13dca17065a0ad44cf87a7143209ec305857509760d44505825d03d6186c04282a30bc6280a1a8c583143e134c1a88a208f4f1e9c25d47c189a623bc1f047a78b06134c040897f1416285c1968a2104d2032c0328a030c3621f4506461b87e20ad44cf8c2f00b628441938a13186a0a9c5028c4503d5172e6128a128b6f07d423982568b07032414088b90c5a284213fc27f142512ee2d28a20865b12dc21a8a20856f07dc10f427f865a281a131ca0f1412098c13f42b5856e283a005c3f103320e9c21882b500161f0215ac3a705690c1e1df84cd0c360c1a15bc9f1140e287451089f1140e134c2c182b7142e1f7c50c42b787fe09a450d42b5833210c448742b187e20e842e540018cd6284415182b505620adc1578a030002284a1a8c273098e16da172c34d0975078e1fe8b9c81fb120c207403791c60e541724005851e264c4cd4001834a01746178001000a15fc6208603183204640078a2103c6285c1f88329140a12dc3d34005985e22e45cf8a1506a201b41cf83a9142e287c2668336800306940028001006e046450485af113e24b425b832901f930d650981a51406066c0978a068b07100c26982691436005c2c18a1e98670354036490f921e0e2a618c3bd05a530be06b80d9185d181e1d0860687bf16bc1ef8444985f281c4f8899e985b2e9408e4c2786ae10a23cdc433071d134e2c78a2084ff090413f42b983da1e6a07ec4d3142d03ee15c812501f603f2269c4d31441287600b8081015e286450f8071077e1f7c50b4a1b80c6038c0654a0580ee097c615479386a21e4a3efcc27141e018c0718a1b143a1f7c0cd81971426281403e860114411f7e07187df01b201841f7807909160ab430986190b2a0e6c12d81cb9862072a50dc0d907de122420786171852286a613c3a70fbd286e5e18433085a280c09a8a1a984b0c9c50849f1828a28423f0c3b9148d1f7e50d814b1421178e2f18a108f4f228450645e3825e281c0cb82db1409130e2f18ba2897f130c25f44bb876e12ea045c2f10116064a3ccc3a1075227c23cbc7970f4e0c043f0479785f60be43cb45278a4e0bec17c87988f4b1e9418087de85c70ba417147c18f82243c610c00f07150b8e17181b505b91e5617c82fb0f291e3617d878c983f038c523c04b00e117ce2f98a46983b01ec03e8be6982f112c34348c39186232a60ac07b00fe155c12b4c1396f62522481c07f00fa0a3417145bd920616f2607c0bd017613c449e4c0d82ee071a173c07f00fa0b9c1704c0b8502094a603c4510ddd0a5e017802d052d1b261bd86c9060930160eb810d0e5124861c089209807095c600c0df01312ffe250820506092ff61bd885497f725fc26b4bf78a3a30f44b94bef8c06187a0e2c1c5178517e630185f897db06945714be981ae2e7a35ec0430d792e6629682c4971f2c0c54982a7165d256e0828c810876256a57ac23505c5179e00d85e695c30dec2564a4f86f6108a526c4051731275e4eb8af5044a2b82524c3f1163d27460228b8e8fc72b741a7800c8f53140c4e845278fc60c043d442a98a4e085415448c391e2230a2dec5bd142d291e50d8a4902ee293a2deca4d02ee291a0e6c0d102f606242de81cc916722cc065411b806e01b2014c029070503be077811a8c7f07cc31f4be785de063a5f1c43108890e361a483f507192f7e019806c892f15942278157092e053c21282c70376233216ac28b05a9164657d82a716510e961d2859097af0124256820e9063158424d45ed81b217b23aec8310eb909ae24e8c9083eb07d4135821c8567038c1594b8787f60d540b848f391e62232306c2690ba62e1a156c3a70c19017e02e805f05591236139822283a711ac246413783a60c3c09b4bd5858e075c09b4bd388be2ab2119c23300492f460fb82209793069c2178ae291c30fe44704bc787e210c44704bc387ea0d241c54bbf81f223e235ec34507460d8a35ac51b11690a0e14186b50d7a10ec36b846f063d1af65df82828d6b0a0c5e38bc285070a0c35a86bd063d1ad614186d7004201a4031843f0d560f2c1b986b48507))))) (q (q (q (ReplayFast.packedGroup 6 0x1c415c80af070d02ae03b847b15a2012403b81ed043a0a8c2c48a69027e2d0a039c073015604fc0a08b3c815701cc03b86d9015628fc0a58a34815701cc03b847b15a201cc055804900ee07b410e82a30b1229a2039c04900ee07b410e8071016a226c2fa82b90156012403b8071016a226c0f6821d096e11ec36c8073023a0ac430484c9032a04fc0a08a36832b0a8c0008195145d047603980770db228ec0a58a3280e707b403b8049043a11ec03880cd016a226c25b80a701560fc41518073011204740a0814b0ada292c0758573034e0fb4565456d87e206642b980eb14b104761f882a3159206642b980eb14c204fc59a40ab809201dc03880b5113607b410e85f50156047425b86d9041e12ac099ca2301122a72055c0ab153e052c54640ab80ee0b2409981351621029e03b82c9163e029c024807700e202d444d81ed043a17d425b82a308f615b405585af15aa05041078a51095603ac566859d023116be03b86d9009201c40f6821d016a226c25b85af027e05045a445af8546083c25586b50b12065451e859d8b3a16ba35ac00114c6022604482b08adb01dc1648a8902662c5a08ec133026a2d22055c0ab014e0a8c218811d0b5e24b41d3838e80ef01240f687a700ee096c2b6889a89a3069c2198c2d0d690d6e1fe835a80ef1fd43d3830709a2212c09c8077009207b43e08a790f5a2c8a3fac7a7009207b42b6889e8f4f134409f807702261e9c0f687f50c762b1441a484b8282134603b81130f4e07b4425863b043e2b1405a88b509a2052c41a48b58f4e10aa454c2e905b922365b884288f5b1eb455d4875886210bc58e484b83da01242b687f4902f205c219842f16a9205e5ab843116b101de3d381ed00ee205c3ef81ed0092018c31d821f0242083c05d865b17ad205e03b87a703da205c31d8ac5109604fc41a484b80ee205c31d81ed158a1e9c41a814b17ae1434213483597162f5a40bc0770fe9201638c84268f5f03240628478870f018c094838680ef07b4402821f017618ec03784d10f4e0124031881700ee0e1e09088df006101de40281ed102e087c12d8a79158a22841c383070f4e0e7c41a87af150629fc5228a7b1502292406c819b008601dc1a283658b2a0d9241ac80503da29e454a814514dd205e0f68805070e04a409f8a7c900b01243e047f58f4e07b43efc049041e12745eb47c183da15b22fac1ed0bea083a3d7c05d00c22a0a3d6c00b163d1e9e02481ed06ee083a3d0c049041d1e6e24d81b1092518f6027820e811318f4044426f80fe09ba3ccc42f01dd1e2e45485328f1312143b9421d843a01c21a9c35311191e1e216842f152d1e1605484da8f03113c527477f949e1434182462588a61bba16ac15b05a90aa617b862505511df628e89108ef30d34211447b81c211ea014c01700511dd626f890c8ee30b3c0a847678aae27322d4c5a906411d8629882ce85ab0bdc16a426183862ae212fc26104be2bb23afc17515711c66084810f006103460cb80d081f30a4407c46b587f21e6a005c0d90015125e0ef84968d230bbc49441878896061a28ac4530a291a1e2b289748c0f0fc4303468580f6262a33cc0cf17bd0ad621688e0826f0b1c09b418183020ad2336c1b317f1195e17589268cab14a44924303889e0c0a318c28f133518be1a68c268c3720d4237883a88eb11d457145cb81ba1902198c0dd066103460688c0c81df067c077432f80a20d3c1f18382864b0c9419785588b5b140c3184115822a0e9c3cc4115822a0eb41d989ee822b04545ad44d3889a1584249427184e2088a258c4530d0d0d061a087870eea12c43c285ad086a1df423785cb09a62dba18ac45506290d063c5877d0a3612c43c2843f0f021dd429986490c521ebc1e88bbd0f0d0cd61a083348c2314a449e88e5121a09cc34645cb896211da2cec92d0561147e165845c8a2b043c1bc842689a712c43c284e308161dc225ec21b03fd12c6269878b09622de43b044b1897a134c3c584b108d21a4447a8766897b134c3c584b108d2145429585290ec21df43c4851f0cc2167425e8771071225ea25ec4b108d2134c3c585290f12147c330859d086a172c3be852b0ec2145422b8215097a1e1c2718aa708622db2305c1d90bc7113441845df8a420be417e88f10abd172e269878b096206ec2268b7901e3233407884248b6b0dac2114583821a055a2bac44f0ca913f615e82bf128200da269c4b108d215f225dc49d060912c625885610f16145c2b287670a6a194c2bb8679096215943b385610f16145c38c81c1089e1252258c44f0925119e17b82d502ea195a22ec4e108b910e613882dc886f27440a643a585f623ca01fc03f06c60e94043441385f231ca0c5c19303160bac2cd43d796fe25421acc199038d0d46263848c81530d645d340a5888a187c2cc86030b7e0e2c05480a5038d0d2e1fc8487085a0e2c5f78444867b17b45fa87f6865b014c0278190864f02bc05c81e085bf03cc0b542b581e60aae0d5816a853b013404c428b8b4e1e820f4cb0d15d6089450040f992e21cdc18480f911420b120d2c2f10319058e04083fd1095045e2818511057d04563cc83af13ed017e03381a48027058c15a828710ea140c282811705d605cc28a89c30d0a19243238bcf0c52176430e805f110a104c23884fd0872201421b811505ea) (q (ReplayFast.packedGroup 6 0x1e72232c1d90326063436c866d029d08f63c683010fad07ce12a81f30c7907ee0fd823c858b250416241e9887e07a20bfc17f08c913de1138424870702d45c94315884a106c0e740b1884a10ac20d841907060c5402880b089eb2f845f344f3915a04142794315862a0e0a279c9770e51030617880c083a71fa4422880703a61ec2117c22f04a10a5e14b80a889db1434288878489bf113c4e74015802a2232137c01504dd12e600a8804892f005438c4163802a058a22bc01509d90f8600a879287af005455743cd802a196a046c01501190e3e00a88b2871700545264387802a195a1b0c015128d0d4e00a8ae6861700541854335802a29c218fc01515510c3600a86e485ef00541f0429b802a21fa141c0150c01032e00a80ca806300540184227802a2dc2101c1c3064507a6235833483a70bdc28e85788183025412b40b196ea064a032c01500f600c45b889e480c700ac11a8b748043039448f401580420054166802100ca0a0a010c0c112a203045dc80c10a360a0c00a80630162125c1638105004219cc279867a827b2ba44fe8225161503060608282818708541e640c1802a02fe2b281df0405019622d80648163113c032c01500ca018c0ef815480d3089453a406797761134480402387e20e2a00ac023002a04f405f8069041e074c16580c10162019c031828109ca275a034c0c300d2018c22983770795074e06180bf0a5a074c26f88e683a704f405f81d305960c7c36f85790a361b020e9c067017e019417a8b9901862e0c26f828d063e0be434940c3827a02fc1658021063e019c03280c307ae0bd45cc828d05f21a2a061c13d017e0b2c4a880c309d200843578201063e019c03284af121a143c28086b1058a14644d540c3827a02fc33982cb12a2008400a802303a6089c3588bdb0a3219243278bcf0a160a6c63884f9050a1a2c0f48209097200844a880c300ca15f41eb82f511521aac2b78433154d07a606180c100ce018c27a81e8844f008429688e70d5d074e18f813d017e19cc1658951004213a429681d3053615ac3298a250a69074e0338065050a13dc47d40bf817e00840e986b30cf60304058806700c6089c186828113ad0c36010867b0ce60a1c18f801500460804107897314ca174435885d91455089e01086ab027a151401080c1016201a4033806505021abc53282270d610b0640b8a9a817f02fc09e82cf138e0a0a15cc2870ef902fe15c813d027602fc05881e102921bbc60b86b8857301940318453021a053c0ec8282854f0bc404a8258854b10cc54240a3814601b2113c21514ea2bc42188af283a71d8409ec1d3027a02fc058806500c6114c15c8155021a07820e9c13d00ce019422c81d3044e16b45db422783a619d40318065027a11640aa82b90382041418f893f0cf9074e0e9851b00c6019409e845902aa07041138913054a01a40328a8d151e10b454842a580ca019c15d813d00d2018c15383cb06ee1a02113c31f05ea0a9419041d3827a0b04032806308a60ae40aa810503821b1c1608677063e074c3b286890d32019c03282bb12f20bd41a986e083a70c7c06080bf05460bec18c838e827b0c7c09e82c112a2074c36b8227004201a4032806302aa043421d86690d56070c19a8a6d08662afa0e9c06500c6113c0aa413d83820b044a88021027a19ec29b82b90876113c5b986d70d5619442b481d2827b04f41b0806700ca16b418680bf01620e1a09ec0210d5e0c7c16084570ada0704032806705760bd42d6895100421aac09e82b90876196209ec021027a293c354456d80ca018c1138155089e108408686d7157a070c334445788ae008433d806500c6054c29bc1050582254428e867309e70a1c488445780420b044a8867b0a3a10ec29b86510ad2115c0e0844f0dae1aac0e9c1d30d59115e1608951004219ec28e843b0a6e19245e78227020a22b433942a7871e01a40338591054e10c457f438f80ca115c545843116550e1e4d081e08583019c03283870b5a0b044c38a26870f0e3c1c380210d5d115e034806700ca115a1c7c4f3018202fc18c831f018629941c744f3870e25ba268c5290a950e1e1c384e10182030c27980b105022c5a1c7c4f305f62cc21c3c38f018202fc18c8021070d115e2c88a96870f0e1c33d438f91460a0a1c3c06700ca2e3a18fc2830d3a1a6c22c8387018603040348065063e0e3c25b84f316ca10cc552438f80d201941c78aa308662d8a1c7c6a30d36137c3504333902e2a6218fc38706660c7c35343338d36030c06087f908ae13cc1998b6c870f0e3c1c386a6871f1a7429085350c8e2dec47484710d3d0e1e34e869b018603043fc84f300d201941998b6908622a9a199c4e30d410c5602a8990860f18e449b82da8573018c199421d88161f9a0cac37b0da504ce271837708a21ba208ec52b062902ae0708147148e10aa053c04700e102261f284ee80ef28e40bd8ac280e7122c56b400b809207b403b8071016a02dc44d800b060e17a43ef400b809201dc038800b016e24c2005c1ed009201dc10e8071016a226c25b80cd016e02cc23d86d90bea029c15c8073023a02ac09983f1074e0a8c005843109a20e3c6148617081e10ec2418479145a022444c40ab80ee1b64520804900ee01c405a889b03da08742fa8073023a02ac550411d8876012403b81ed043a) (ReplayFast.packedGroup 6 0x42c0ed852d066a0bbc0798251020624741638137021a075c1488be1034903ce298890b0216076c19a80f3004a0bbc08681d7117a064c4e8849d007a18040fd821281e70bbc13d8309061e03cc4e8823a866b042c0ed849d0e760bb41288259096622c4320805106e20c2c48e852d016e18dc192cba709b50c2e2a882350ae508ee2b2803d0ab1084e14784bc83f714b41ca823b034207ec06484ec83b714c421a821309d22d3a079c1db01e613d2143c3250c5a0af2109c2c70217042c3df410385de15445c28c1504260dc41c08103046a0944192808c82070c3419a822700621084081410b8a3a14542988341050e13cc360830b0e761a441af85350c8e17643138b85182a084c1bb810b070e10fc221882e870f147429a864716f615743f7430b8d8214542798341050e147429885330c8e176439d869106be189c5c28c150426042c33a87f0842712cc0888ba082172e1460a869106ee0dc41c0830d0426042c25384e90a26130425f84cb080e0c2c1c3410b982a0c342578b7d079a0cd408581028c4f141c00684b3095e18cc056862700791b062ba85158d0e0ddc047873b05da12cc286849f0942145436084b988a612e2343c687081620ca343c8610a4f0c0c047438988d21a1a11ec28b047a0e2429346d782ae054c0d681248dab291c07081508433228410c822e858b0b1447146d38ab2064c0ec856688eb22844c041a7834e11d2363c07f00f602bc05d8c0a8d8301fc35346b98fca089a291c145093505a60b489d2865b0cb429146b5820a0052359cb8707911ac600d80968d5f102c381467d8cfa0f9218cc7950f4906d6062823903690b7616e8319036b0b740da8bae8d5b109428189bc8d5706b407841cf839e0c0417d87d8839f1e3c17c879e8137073c04d80b317c1169e064895885170a2c18085a70fb51aa64f683a916ad1a9e60182508d4715842a543dd801a1f8c1ee46a184ca235234fc69f075a0ecc4f9469f96be0ebc4ff468b8d161a7a34ec69d139513462b184d08d3f2cf41d489e08d3b0ea457d469b95e623fc56f43dd87d60f72000c0350066000216cc2d90da91a2e1d983a713b90b6616c891887db271449c89c086571f941bd832a802b005436442d583fa07a61f68494802b1f941bd8b4507d6013c00a8bff012e02dc4c18bbc811f07a4345853105aa023c3df4693960e1d7c64041e9811e1eac27986ed0fa21f1c0e181e90f9913ce27985750d17023c3e944f3811e1efc3e889b508161ed2265cb7d040a08d426581fe88cf1f9436483050212043c1e644598d262e8216ac44f08b1023e04782d50682147429a8287122204143248bcf12e60804364873a85ab023c3ab41d380fe01ec453408f85aa0d0404782870a3a1a0421d89110ce225aa047c08f05aa20ac28e85350c8e17643248c4906820a1c488810517ee080429886250e2a13cc2278c4b08560df434581d310f6200c22084668d1714441748b09042513ce28e893311210b56279851d102614d43248bcf068222b40828bf704020a1c04786470bb231242278c4b085621941c087050d76084c42d82d50fe113ce409808f0a3a1c144998860811f147434585350c92194c5e78577011e13cc1a0408f8d3615d4047869b8d16147429a864716f621844d188528d171a2c41485750d1620a4047c531011d1a2e34588128d331b241bd8bff0d27081c00a468b936a102c40541d58db2272a045c1d501151166340857506f60b3c22c842a8d1314c427446778db218d412c44598cee0faa047c10d08b2023a339c10d05d22c2433984968d031f945ff8569149d19f65c383ca8cf70ba4339467797e2306c62c82168ce70a4c11a8baf05c60b7a2bac67309bf155c26f408f83b20bc40c9808f0e5215d422788c888b3076422c877105b606342ab849a8ceb0c045ec467383b2043422784b1031a10ac16d83810db62daa109c2270a22184411a8213129622a2338c201020a1b22153c2a700420302334c257129e0962088c11102160f321a9c85506a6299a308c227046a03fa287c33706ae108a1b7c44f0a1d0ab606c82ac8373127c1b740fb837203ea173c4dd0c210a5614a82e684c7067413142ad87e20ab2046c9070119196e28184ec8127024c02a83ea8cb30cec36540f383b62e240798be68caf04340d2455d86021572328c55704a1193e11385b588a6109422985b5092d16464aa85908657143419583cc82070bc4081459d8b3a094231cc0dd04a916be0828c4a895312a42d7436f86de12b210fc8a1043d014e0278053032518061b886008beb089c2fa461b819205c210fc21f04ca0942300c49d070215ca2fac497189516be20e85128b3b25b412a40e7816e031c0f0409d813a039a27dc2ef09f50ade08b82b68b2325f44404589829a05442148453148d160e4d288408af3245c01e4573844e0f5a2b6c34d08f90db62b4842508460db424b45698832089c24b837d0855128e252850d0946125c212453788321de228cc2510c7a0952287c1d90b05142e1468309128625c2148c291172913e630d846d08e220da0c7c2f1012a063a0e9c1d3108911962b284de882f113c232440983be10220e9c1d30fd21ec43b7830109f2105a0e9c1d30fd20bbc3d8876f0602105c3388159020a075c0c640b18162025418a427b8aca076c13d44f98dfa20f211ec78d047a))) (q (ReplayFast.packedGroup 6 0xfcc0da81f90c2e310457780df01c605bc51841f9836a033420741d19462037c57741b98c26103a0bbc17714a906d658181b5073e105c58241b58d3a06be0718aee835704d453b417782e605dc16f8aac832323e4556416f8cf2272a0b6c19104520b5a091c52b14b5047626b84d9080621f2056c5290a8d00f6283892317fa04740dc84af095a0dd405687d50db200f2056c555015a01c460f80b503f20952056c0ad13060ffc20640ad801a15e434a80ac823b047409184ab048e0faa091c551023a24742aa850709660dd433b812304b2245c476840c8247091401e411d8a0e155408e82570966094413f8635001a245c17a81d1120904765fe811d0faa142401e8c090db1047625583ea81f72ffc15b8780817b32043388c7081570b04199409b813605ba046c5290d9d019624e84dd0a521d6c34680c904e62e9c49e4063978a104a02fc20101f100864ea860e802f1154031805f017a005c0328397180e155c215831506f216ac3278757004207bc148406580be11dc0318455017a005c0e085110a12140c046806501ce0e0c0548a5f015605b40a285910f2e1aa419240ab8596048a046c05f00c602f4046831304fa11dc2c8879716310236031805f08aa144428485030596047407d855701560c5407380a90d15018e02f8455017a005c20d85110a1a142428180630596047422e85570156048c0a9820b011903ee13e847709f22c4a046c999004a03ec07381ff0369018e02f8455002e106420d85110a1a018c04682e9035e06ac0b5823301920b7411a836d017a2192119c3610caa08cc21c408d817a1d5a031c017017a017c22a8253064e106428883970aae10ac1bc82270b1e0b0c32c86cb011a018c0124327838213e4192c7b11186201a129c2530a22142428188cf07cd094e1cf816d028a106423e8455017a168c08a84c711ba107434d8253087a213a129c0bd00be217a0b6c455083602ac36b406980d21a6a02fc017017a2b6c269850308362de4288850d0a1205b419281c900be07d41298756817b005c22a80b98832140c286813309ba1d6c20d85110a1210ac02f826a802f14442848503017a005c09980a9181d005e05e80bb017202bc2848503002e1fe42b0844d0a9613c432d82cb071d005e00b8027064e22ac2a48557072e1ae401444bd8aee15ac2b886928973081c10280308003000403644b588de177a253c169163512962ab827d045a0bdc12b4011919e0042250c9df13c6117c4dc449f887e25a214bc297174d11a608684df03b2064a21bc10d15b5109e22586ee883b179c3db4417898a20b2182c30500fd101e22a89bb0a0615321fcc3ef0b650f5e60c860308660fe46108164872b2c840b4c875150e10b4541406982d210c4539806913650b063c382c083ff00bc25281ff10fa19520e4c0c90ba5000e2a88313001a0f440e4823d000509b60fa866b04a506be0d788e2836b06d40b5826c870f089c21343818a561a8a1b8c5e916790d7e1bd84b4867330f41504335886a11dc4388b4c864b101419c421f85760adc457402180421a9a058c2350161048615d810d08b100860108258811713a45be821f171a0adc01881090242075c04585888477108c1b88496829b188c0a6421f89d22df41768207121612bc10f80510a0208ec334430f8d5e1bea185c2070702242a15dc4a1040a12ca15bc50d1242089a148c6390b390a1e22785f5044e0dc42114281821a0dec56d4195832a128457041958372125c0ca427788ce01fa11fcc590cf9040e18481030a5a142a0abc56116ed048e08e84550a56153427384a30aae154c46089b70856144420d841904ee048c0ab801b0436179c15e823f062e0c2c310808b050223120abc41b0a22089c1f080510096096412b802102ad09ee29582b7057509e607f842284ef1b540a94275836e1202121c6b307c9022e086808a847f032413a832484770c24341423189fe1562115c02f1255084e22985690b6907ee3248653179e31242bb8692826f0de421540b1894a084a032c2f1016101360268064815704e4055411f88d21e22085c5910af903e6432807f8a62042c03f81370e76127425987750d8e03e41af84af03f60bc433b820d0ace2e1400680ad04561cc408f803c841b043420b41fb826e1dd40fd807f021604dc39d86c701f2127449084b306e20d7c3ba84af0a5a08342aa860107ae084c10d841d04860864523869a841b1b1c29686770d4e2474118820d0c8200f411d4231923a1b1c296866904b208c41408917047702dc31b84ed07ad03e624e84b306e224842a8830b01f1086605b863709d9076e10c821e826f04dc03f873b03f60ddc0ed41fb90a611044194137826e0ddc03f873b03b712cc363850d0942127c25c41378a72191c30e8136834b254c2c141379066219c42d852510a5044606485dc81e71434088842880ff01fc1bb845301e5040e39b8971114204da079c877084501fe03f80f3021614c40d282790206242c52382c7021a075c32b866d0299069603f83030216009417782c7021a075c0c681930cda10da07cc2130c0101fe079810b01f2127439d82790966190452382ed04ae01fc24e84b30a5a24841b8830b063e24741af8917050d03e6079810b0a621cec176827904ee242c2748641070212bc5be82570a0208fc03f80f9079904de4a082ba81e7) (q (ReplayFast.packedGroup 6 0x2641f18af90c0e17e435e40cd81062c0457f8afb085a033c01c8a5500122ab40768173019a2be408980de819f020c0678b00814b04b455b408380720214518899d06b600e4212400980122c0404181730321020e57f80851462002458083fd11b22be401c8a55010629dc07587f70b3e180c5e3809f97662bea041c085146200245808bbf03062adc1fe88d915f22bfc2e383ad00722954021834306aa0d8c57d85fd0c2e0ab2004c08514622bfc1e8803914aa121404f80f703062adc0ce80a501b2071c2df8c230b322f2453b81b300122be41f1811301060da2004c0d9090a06740e385bf0b32165c2dd808107a200e452a8033075a1fdc0038009010606bc13140f7810a28c406780a180722674277409f810a28c40678aff090a0fcc01c8a5502e613bc1f18af900860eb404f840f0c2e17f41b3409f95fe0214518817307a2033c27783e315f20eb401c8a550086316424283f302b2028404f80d9156e2bbc09682450faa29dc5768ad9085e079c0d3841502fd033e4e580d7023502962438343069e0d5457c8afb074610b40524085810a05dc55b4085807229540428aad02f200ea042c18102722c044e58aff010a2bec1d583fd019e00ec0b98bbf173a064c53b4085830204e458089cb00720214556803b02e62efc0a94085807229540bc808501ed06065d98180837300cc3f0418195fe2bec1d3818083572f245d282b483032bec57f803914aa00ec069817302f22ab40968a770326078c58084850301064e24181811602064647c802d0b8d06061f883d7037105de01c8a5502ab05ec01d41399396033c08d412788020d544c1411b95fe00e452a89cb006a0ecc24283f301fb01b42c383db081d020e2428afd07f62bec216844480772bbc01d80fd010600cc1c98b0281072c0c04180fd006618ca041c8eb0077272c01c8a55007603ac53b80ed155a03f40418909073e1a741d9834d15fe0cdc5d382db026214b449a81c9060e0bc40c94113874e021457d403b81a600e452a803b0b8503f601c8a5500762be42f0891b139616342cb8113075a2bfc07e810682272be401c803f14a903f601c8a5501d606aa01fc91b0b1a165c06987f7001e00fa07bc03914aa00ec2d840d1876a0b4a066c2b50c0a1fda054c0eb02c9029e216843303562bfa035c03914aa06ec0d881b714ee2adc556817506b101565f486e707f100e60bb81c500722bec02a8a77024e12540dd8bdc80ab015401c81ff15f5015602a8af9038a2bfc019806b073e0ec4053406b822600e457d8055038a05dc49d80cd00d6272c21185030a22125420080a9077e2c0a035c1c500d60552066c055038a04340bb8033127603345808491036204e44e580d1146226bc14e8b05049e09bc13c804c819b033455681c515fe05dc241842f07be1e62066c181019a071424a8176819b01540e2810d0d86108a01cc05515f2071457f810d02ee120c1d1842301ee00e453b843117c6187c60c83d701de0644580403980aa071457c8aff0746049c55b8129139600e406a806d0b020e6447e405580aa2bec0e28aff074e04340bb8483006603344e580d701fa185c6208599160619e408d844914622b64298829d09560dcc27540fd81ae071457f83a707e203f40bb40cd95f6071457f83a7019a037e41c83c5160501560e28aff069a01544e583b9025229dc0fc820b1071015602a8a3103fe03460e28aff076619e42c383db0b0a0e6c067810d02ee120c20783f307de2c0457e88f901022ab457780d101be2ada02ac1c515fe043402a89cb01ae0ecc11986171882046c56c87d5162a0b9458b405580aa00cc1dc807084670434019829d038a2bfc0bb848301ae0ecc0434229876e2c0a0ffc93b099e2c12043c3e3010e103a0e8c3b90bf506be12d80ca82fb036430b8c410cf2046c5188ad90faa2bba053c0a7139505de08281c515fe05dc0d78afb03fe29dc10582291396035c0e8834d046604340aa876d0df607040fc84450c3e0e7460c858501de19e408d85b902f907e621781f8846706bc57d81d1069a071457f8177090a07e62fb8b0083a308a44e581c515fe05dc0d78afb15f207e45f4858707b60fe40e8422982ee00cc053420b80660eb41d98af91396015403841ff838a2bfc0ff83b30252272a0ffc1c515fe05dc0d78afb17562c04242810d05a62bf4580883b12822f4a0d7c1c515fe0e9c0bb8839085a11dc5804177838a2bfc58181af15f207fc57d83cb019a05da0ffc3bf13962fa42c383db03f20fe457e8b87098a2c120bbc1c5035e2be4581839f15fe05dc57d83bf13962fa42c2839d03f211120bbc1af15f20e7c0e28aff070a181c1e58609073a11142458176835f2c0c1cf81c515fe00cc1b9841f06d60f141db89cb15f606bc518898f053906be33c858707b606bc2188a77024e0ab455b41af8cf216141ce81af088a2bf42428791160107e62458485156e2ed458041c588a6108457c81c50282272c01c8be90b020e6447e836315f60d1c0e8c2d315f907161d78141139506d65f483470bc906be1d581c50cf105de09c8ab682df04c453b40df87e62c141c58b008067074405780b701be02d40198ab705362bba043c3ef15f900ce0d789cb006606d461985810b16021a066c431025229da043c0cd016606240bb808681bf2c0406f8489156e039457740df9602) (ReplayFast.packedGroup 6 0x1e05a826917f500060078009000208a457c4001801e0e7c01c8a55000e272c01a8001036a2bf2007c00115fa003c57c800713962fa402a857f0906164c23b83d508da2c02007c01f0011001e00481b9000e00e42154007800e051c55b4009801e001c55b8009025a1a72007c007156e002400780d70085003e0008afd001e2bec5e1892d0b0e001c55b8009007229545558042801f008c0048007156e00e40d6800f119a1092007cafb00462bfc0048007156e003c02c812d13960eac0008afd0072295401a80d700da15fc301838d096e0fd401d843f006606b40f08bcb0669016657d802315fe001c55b800900022bf41fa8483074e00ec021c12d139500ee01c8a55006a035c07e4023800e2adc0988008801f001c55b800902622bec57f842d1602001c55b81d90045002657d8007156e29dc004800f0862051c57f400f95f6000457e834907ea29dc0078391160a12dc21a400f8072295407580330c1213240b280ef17da2c045568af700fa020a004ca7715f6000457e803914aa272c01a800f0d3a00245e1400f94ee2bec219843116022bfc0038ab7091e003a011c007156e003e0d88c5f16090026304892d0992161c0518ae2800f05dc518800f000e016c0ea4007800e122406c800115fa0fdc0ce8079007229540048c2b0bae308c0b98175155a250453b80431609002601d8af9001e016453b805d0012007e2b68b0480132bec00f869d074e002200fc00115fa0d246208c2901b200e452a8023003e2aac4e5405d800e122406c819d007229542df8075038d016612d8007091203640ce803315de2c140218c230b7e072a021c03914aa03ac01d8af9001e001c0b2856d15f500ee00781771462001c244800115fa01540ea400f800e122406c800115fa0fdc01c8a55073e003c57c8043068e0162007c00f04522bea007c39f02ee28c4003848901b206740008afd00660d2401d8af9001e2bfc21680230c1230a41cd8617010a17b201dc00115fa0d24003848901b20fdc02a840f1396185c00f8c290045007e0538006801304d457f400780022bf41f780091602007c582803b15ee066c0048aff1602000457e8079007229540198007139600d406a8c33010e161412f839b04de122c0354007960a00ec57b80091602070401c803301b2001c044825f011609ba003cb0100ba001c0308a7715f607440408af8811706ec0a8408996022c14202803b15ee002457f803914aa00cc0bb8a3100f602240ba8aad036e032c1348aee8113066c0008afd00f216542dd85ec810f016c5f98c32810b05cc04386408103000457e83470072295402183630bfe0f4c083807582e605d44a08aac80772c040198177146201ec041401f95fe0e7c1d683a715f217ec57d40099602002401d801f02ee1a7436c8a30803f00e452a8b0100ea272c01a80d500da15fc00f8c1900022bf40048afb07ea018403c81771462021453b80eb033204642ca8081036e06f45568af705fe0582042cb0102ee28c403d800915f600e452a8075139600d406a806d0afe00cc0dd808103362bdc041c2831609020603d800115fa0fd403080790066165412d80cb080a2c1203ac075007600cc523407588ee2be40008afd00122bec1fa803914aa120c06c8055081e272c30a86190b160e6c0c48a31011205cc09a835914ed00ee23b800f15f2000457e848300aa272c1e38b02801f0f04581400980120eec581400988022e9c1ab80390c8610a2000c03914aa003c55b800102aa28c2000c00f156e0204580819d010201d40b9800f156e0204580848907e6000457d80d9001200ec169840f077a05f44e540818002049c57d4075801e2adc06c8b01010a12240e34001801e2adc01c8a5500022be40508aad00ea065c052808b0106027c040803304b6032c0de8af704be2bbc12286b10471022e01c8a55001e2adc0508aad032e01d4041809f0116000457c8081006621540c682eb014a096c06581bd15ee097c0d08b04814b0e841f8834500c2036402183648143027c13a808380022be41d083f1001e2adc06c8b01010a067424481c7081e05cc30b817d1852020c4e5409f80022be41d083f1001e2adc06c803914aa0ff45808085033a12240e3840f02e605d43098aad07ae250453b408b81160ffc582408b935a003c55b80d900662c040ce8489010a071c0b98099003a0da2042c00115f200242df8c4117d2272c0428c3115f502160008af90b7e31045f489cb18522c04041c0a70c0d00ee0008af9073e0e841698afa801f027c004816f07e2002401d800115f2003c4e58be90afe306462080d700b600cc0b28b01091e111c0b18aad04b601d40cf8c2a807700e452a80eb02dd003e0a380088003002401c8a55001e28c40688afb0076034c0bd8ab7028e272c34e80010afe04c453b83d703d62c02007c00908a600cc1f181fd00a2026449d834f065e2e1401c8a550106272c01a81730012034457d80810752035c036857f0b02180c2d0810701d2003c07580ed00620ca453b8aad16fa12dc0d981250a7e0dbc0458566810701440198009078601c2004c085146203340048af907c60f62004c0a102e6033c0048aad01062c040d1803914aa03b457f87f70b3e30645e48a77067a0292050c0851462028406740cd810a28c4067804501062c0457f803914aa00cc57d842d019a)))) (q (q (ReplayFast.packedGroup 6 0x804436826b08ce2162035c8810682044402a8801103a1c2c07487c9015207ec4418bdb00d6221a074c4bd0cca252202ac88501d201540888823131a304c2f7405580aa1f32074c05502221bd438b86ea80ab044c02a80e90e2214ac165828d09f903a602a82f502221bd4074870680ab0154088882280ab044c1468055110e1d14295810111c6250408d410180aa0bd443580e98a42253203cc0b101d1015608988890e96047c17a888f051a22a411a88e31282240c17485510a56015415f807904d60dfc24c810107c1047e0e183210bde2dec4d3411b85960afa08cc40b00b9044e08885310ace154432687450e121cfa088c1110712044a088c1111109044e06b857d111d044606b888f0e1221ba087c7090fe5041e1038205037e0c6c14340eb8fda0aa442c409789ca090a02dc05b084d020e151808e80c30eb402ec05d1086018404b808280c3018402ec05d108d01860308083108601ae26e845501d50186421808300d6020c06b805d10721ecc41f880908de23d202ec8330106210c083805d0ac60182083c10f020e017425b808306821bfc40580a90fd60a3447982f511522284091410780ba041c419410f8f6a030c17d880a80bb043c041831d096e23cc13e82fb00ba1c6a087c72b01ae020a083cbfd108502a651484bd0cc902265fb80890571020e39a884310922f6c3248bcf1066020c08280a901a100ee274803a80fb01f41a040a381460d02081c03109d103f61a0896b0e4903de428877b01ee15ac32988790e821b145ff82b7149e10ec29c8455112d03de3a088790106041415080a98402119a04bc4dd0a522eea004c00515a629ac00481cd1485013e0548114806300c42a8849d0a5a0a34289804f120602c415b404f8e7622ec0188551093a14b41468513060a0dec2a8852d07d6013c104821b0432025c039c073004902c610280b0812300f40df4031868212745ed8649179e0c14100803101220a84082801517b619245e780fc81230d045ed8649179e1274182820118e21a5c24e8305040a08041a08bdb0c922f3c15b8091007a2f6c3248bcf00fb31c43f84031917600c45fe849d060a0d045ed8649179e0804638807c81df1b640d484ab0241024624e852d0c0203dc289407d80fa03ba018c1030fca0d045ed8649179e1274182820102060dec39e864501ee024401886bf04360dec296849d085214240088bbc82070d045ed8649179e127418280fd840231c439340f78a220a1414f842881e717ac1ee40ef843a200206cc37d044d0036088800c8153050c16c4077856e08ec212403f89ca0364273401d80fe02441958304803300640718b1480331b6451c8071148e011c59b8a5d00322d2c00e8b410152163401f8b47028e0624561403f868a0e8c0d5834b152604b4561401d80e200740778ba680331b640388019008e00fc52e8a3902e601dc0bc81b102d62aca01fc071003a03cc01f8ba7168103ce200803f168102a66148c23056a2d1c09a80a9152500fe5238b3700e2011c52e86d914720e8401f40ef88062d3a076c87b0c962242075c52b1309008e082802281d30adc1bf40df8aa206fa06cc45100d9035e22a806c817b02f41a040d583e60942069c95d04b103461508340819f00c41868af4819b2624107405780ae01241e5404b8856012c27b40cb83da18f2052c301018502162d18be50d3d01b616685630a9e2f2c042806d0196138c3da840b0149032e06580850ac6152c28085050a06153c5e58b9106e61ef2042c08509a2158c2a78bcb042a00041a8866b162d032e2b1867e810b02142b1854f09a2032c27187548197021418184d10ea21344042840b0e6502162b1854b09fe1c3a002c0cb0606032c21d800510f6214c01cc681050200d2002c441011e032c21d8531000a210c41986810e69001600288650d76021439d4005830e2f341b985110072001201ac9f5002a0dec0878034819710ec0658105019e10fc066820101162242067c43b10f6214c3408742819b146c19c8340819703340658860819b110c21f8839096221ea065c43b0dde0692060c2c702050016211841b0a12140c21583e507d62ecc467804d0792001427240bd99022002056c0b3148d02964608503149e1eea051cc711001028605080a3111102860528133014202944a28709112e26a432f86290b92223a052c40b0149029e0828082814b11bc290892f01422f3c05e86290b921daa050c0a5014e02b405080c108c6218a060c0ad0142029c168846f0a4203042af8413039e147c40840c18cca15dc130880e815b102c42140a582e6029409980a781461c2442e40a19352197c3308629190a1724050885d1352197c31485c90266215a052c0a5014607c2052c40b0df1028e0ad855a8143148421f8532813f0cec212406b80d609aa045c77f00fd022610081050d9201fa043c63b04d902161bb821e81071f9434c40818fca065203ec4df041901e6157847480eb0aec22c40738eae076421b8469089e0a0416a406d8ac61022035c4dd171a0192030c03d1751017616588d080b70dcc22583eb135e306c0f4405989ba02b202ac28d0589010e1128ae480772b841bd87e501e500e600a837b089e043c4fa8681006b0fac04b896507c900ce28d849f07a22ef2011c2f1012a05b4060401f85f22dfa007c3b717c9002608f80730ee5) (q (ReplayFast.packedGroup 6 0x30c3e1406d800a01b43ae828b047a00c459e408f827e0072045c83100090226069804a810b114c20c8227092e04da041c01d095600ea03fc4190845003606b85530a5222fc2a8850909c215142118425027e01fc169800d0bd101fe2a2829909c20134108407d87da01344df40798a3207b43284071894200fc59f8ab108be2cea031c04d00bb00d44ee405381e2053a027c3a100b901361d3805c807f0ea402e4039875e017201ac3b300b900c621e805c800f0314003402381620132003c0bb000d007e55f8545159d0076042805c80270d042618800800b004c00f801100ba102c002801c803f004402e844f08160072002c039000a225200ec0051125004e0028868801300444314005803e0014018801f0012007410080230a62004c02740238012008c0024009800a00d40608bdb0c922f3c00f82770402018c35a80d0800b007c004801100fe08041a0800500a500f6008873a804700d4011801f004a1cdc1848bfd17aa090403f4035804600d44148709006500d62988341006a008c2b38bdb0ca615dc00f807900fa00f401f871303f61934400403f8046023c5ed86530aee0c8c00f803500f2191c5bd81c300e200fc1ae407d8e0a080c430407997fa2184384885280c701fc100807c806b1cec0478035003d017e05b855101e5008e011873b003e017c01a808e80bf077c2b28bdb0c8e2dec5f588e88047008c06f801f0046024403f8201009f2f6c3248bcf00f9008e00f8023011e013c01a87f0809f2f6c3248bcf003e018c1a04023803e008c03f8207011e00fc0268903050d008e00880350011007e3ab810b089e008c085807501160014432853109d61b744cb81bf10560db400f828f0106200a011c04f00f21194011897102b203b402a40238eae0d044018bdb0c9231245e78a530046017a03cc08b00eb0044432404f8eae0d04432808f17b619246248bcf0046200c03a804f0cce059c153818e80eb14c44328551012a0bc4369404f820a024c1508201009e08d41a94035802214c401a406398e20804031807e80e31bcc17e86f680b715ec363404f85d20c44117404d85d20a3410282350cde1cdc0ed403f92060a342a88078807704541e5805c80672064406803306f6152422a80148067203440c881b0066002401ac1030101008e6388c810402008a019c0111019004e01d8011802200cc22888c70a06301c2b088d3138d0046019845100da231c20c8511180e04cc008803508ba00fc3398012807f164423b83130f2e2cb201ac033180e11441b9813f079e00cc603813f08a20dcc270867c806718940828035009a004401f83410066295c11b891080670d04008803506e618941f283d1009a114c2118411020a0154019859108c218ac5e08962806700fc02a8341009e004404480330e3d00fe01f804f0eb100fe4da803e809f0dcc5cb821305761894082803500222254002809f122a0d0201ac9b506e6112c2138035009e0aec02d404f86e60134225848300220e7c05f8313012e0b3c25b8797164e2cac04784490c3e0e74301858505622fa459489d9077e2cba026c9b506e62e5c01f8625042619ec3ab403f88a60052008c45306e6198c00a80110ead00d64fa8109092e01341f4401388a60dcc331823f07d5004622983730cc6005421189f50c4a00441f2867d130604fc09480c9018e045c312837308a6090c4fa84230a2219cc01f831680230dcc2298b9706da108c288850d0a12140c10d801107c9002601a85270142004c16480490116023c18e86d9041211ec03882ed11622eb4027813f02960e1c2558008809f01241138019095601dc0a08428806b02840098049011600bc1028071016e260c5de873a802b1a0401a401381161a1c009801506f601745de82d3009d014e4b587be8027022c0508053000a02940478531020e145c102830b05de08040eb810d09f630745a284f700ea12e4077829501ea12a429780130ed21e2c10e4053811e0bbc05280a1011615d40eb810d004a014c19686450135029604580a1040201741408bfd01fa110c3a940a1811601fc25d868906bd022e04783030115027e3e787090f89022e045805d08161d3a045c11901162f6c3238b7b10e6227402a408b8aca0bb41a08b810fa616bc15c405591121d2c02a8bfd10b501ae17d85d1179e2dec2f8868f11950156045874700aa022c035845b16f2158408880590e421cb41d2874880d701ac3a6408b80d601540458561111d022e47b806b00aa044404588250fba2de422d87a3103e01640528820811701ac04587ff00d6027c44b878301521c4204fc06b0da20154445849d10ba248c5ff82868117222402a845b00b22de404580eb0f71022e02a845b0d0101ae1a080550a2e01ac3868277040214d43248bcf0542041456d837b0e0101ae02a806b0116027c3f280fa813f022c07c820500aa1adc227807681171ce402a844f007101ae3ab806b0d9a0154227885706da0a3c5ed86530222207c04184bd0ff5020e1b6802b003627d43398235019e0b8c04f406b8222020c3e540638116256c364405580d6018c08880550fba1bd4050881480c701ac02a80630dc61d8c050877680c7015403580630de212d438340638386018c053810f0ffd029e17c81fb0eca03a42d4874d014e2172074cbdb1115018e0e187fd00c60a2417c80a90baa) (ReplayFast.packedGroup 6 0xbdc454850513ce03a411280ed15ca092c01f404582de039410b403f82e605bc17b88a90a22141414980df019a05d2013c00f005e00fc0b78173026e038c0bb82f7004e00ac45485050526037c074817501da1e82015cb31169e03b40a54027807e003c0b7802f026e05ec0228027025204940158b4f078a0e1a013c00f0022003c01f805f01d2038c022816f02e6051c126805302ee00bc09b82f71802011c170802680bf00fc017813702de05dc0b98147049a014c07182f70a0a22a401340538f5e041c11880a08093122c2428ac0808f0b6c1988185029900fe036800f00920f141df803f02c600bc005842308562c3c09480470c2203dc21a8060809300fc007810f0aae096406d8045002205b404c403f801e004401f810f0aae22c4007806f009207bc0424049821e155c0b6859c807f012400780ed078a083c01f855701a6036c00880a7013100fe00783c513f6037a007c02f001e006403882c9183e037c08785010966139a017c0fb022603cc06f808b003705cc038803f00a617a4031400b8016017c0fa807d003603ec04680df0196194200dc00b00be01ec1108271005e123404b801b017e2d0c5a480619662018454a405f8016017c03ec16f02e61a1202fc00b00fa03f406f855701d2017c03c407d81fa03a4450825d00f9002e04380fd01be03a403685570016228407984cd003204e4031400b84ae09540058265113e236c0798062810f07d404380fb011a037c2ab85b700f101c60b980708117044c03ec0f3003101ce094842a80bb004402e40618862054a02fc0ed0031017600c804d00be2c4c02e8b1680bf2c3c036842d090a2132026c0f302250066036800f009a006402f80c5161d017e007806d003201340308b33082e017a01ac0af000a0db2007c035001e007201ac11300da01cc262803513cd01ce031806d80da2d22038c0e305921b640ba403f807e0dc4029406d80da044c07984c5167a2c440a180e3007d01b621a8b48805f0884111802f0c35017e5a48061167101763d786a4801f014c01f800f00ba2cf2029c05300c200d44ed4053966a00e44f0403f809a00fc4f0404f821a039a01bc023030e11c40a940279662024c0a9402584e200da011c023006a01344f4402393d600fc5aa4015802a2d540278b52802b01840268b50800b008c0868023016e00bc00280db002a2d9c00d80270056037404580b308f22e9c02f816b025204fc0468025019e1cea012c0b5026a059403681808047001406d801516ce02dc06e808b016600bc5d3842503160cec0118119061d008e2f9804d0b79005605b802f000a00542f380db13060f9a00ac00501b6038c211842b0a0604fc06f855701a61d5a002c005005e009c00d8023017601cc00d8027004a008c002802f0176038406e80150139009602984e700f9008e03e805309ce001409980230036009c01583cd000a02dc0178053067e02cc09680550902260c08f8025067601c208fc10709250386029807d000a009c00d84e701de008c09980be80fb014c00e400580a6007406e808b000a014c273837b016e00bc19f803a800b001402a802b016e00bc029833f007602cc5f0847911ae01c60688070800b02cc05b802f00a60cfc06e802b00fa049423f8181030e1224002407d81ba022a029c0530436006c0178027063e048c029821b005e02dc013802b0036115c09380b718ad014e05b802f174e038406e80b30076107c029400580fa00d401f800481c3009c015801b08ae03ec05b80b5005e04cc56e81f709e2049a06ec02f016e2e9c06e80e1016e02d4278802b004e006c00e8457023d0376070803b01ba12ac3bf81dd01c202dc5ce8187024201520c3c18713f201344fe4187806a00fc5b0412188e211b442640dd89ce038401d80dd00be02dc05a802b004e006c07d8457030618c446a84f10241060e20f8016830303dc0aa80ab0121027e255863e8137100403fc1710b9a01fa00fc09f0135001600f800482ff027c117407d80fa0012006c00d0009017e04f805e80b7027c02d417d8c1600120bdc09f1149016602c800482f3178c0024177813e099a05cc0b9000905d604f84a4802f001404f80168247048c002406580ca00120b9c09f039105be04f822c811b02340024003813e000a0b6c4070009059e1c0800482cb09ec0024163813e1b1a0b0c09f03a5055e04f85a682ab027c18c4153813e0a2a073c09f01cd019e033800482a30b9c002414b813e1e5a0a3c09f0bb5050e04f85a48283027c3974139813e0aca09bc09f0c1904d604f85ea8267027c4ea413192be0012096c9870009049e32a80048243259c002411f89aa001208dc09f186d045e1cb8004822b2ec4002411397360012088c09f05e5043e2a780048217151c00241098a820012083c5610009040e29e8004820314ec00240fd8a56001207dc529000903e6228800481ef027c18940f589ba0012079c4e1000903be04f827c81db138c00240eb8a8a0012074c54d0009037e2a5800481af150c0024021813e0082068c2cb0009031631980b70bd1030e09980048067027c01940c18276022a05fc02f01770c3411a88a88163115400240a9889a0012053c549000902965f2850e810b02142da40a182ae001204fc0d70009026e4798826812f088c11080c500560492049ca95169a10bc5a4409181ee))) (q (ReplayFast.packedGroup 5 0x84006801d000201c436c8088805f155c00d800302c20084007800d005a128c00484d8805b0084061890d171a0192015c117000e02c402c849b023221ca008c01106ee2192000c08f000100a60958000804f04fc0004025828a0002010c1090001005e0818000801f0404000400d81ae0002005c13b0001001e000813b0002001c07980f5001600342f3802901d6109400784f6801b000400380eb027610aa005c00101a20004003800d01d603cc07a81090276000c0058425085623dc2ac805b002e0364127824901fe133407b814b0029007e253839502d20a92003c001029203ec08580030aae05840038b7d00ed001e00d80fb0216000c0048001000e04ec21584250d5a005c00885ca800f000c07d810b0aae058400f81730236128c003401f800204ec00180fb0216155c0b0801f012a109405c8864803f03ec08585570006058400d825503ea128c08e401b81a2000200cc297006d003e028801680070004058801f000610ac09f803a8007000c00c801b0b8a00842338860800705e4000817d00360084058810901a2007c0a8803d0a46000c2ac81110b8a03bc097813b1896003c2888027006600940344027800200f4058801b00420424068801f02a2148c00185590b8a119c3b3871c8043000401e801b0212006405880d109ce1c8c0a0874f02fa01ac1a088ad020a312c24d81dd03ca060a00fc01b007a02c405280f50ead006e02a80010162006c06080668037006407784770e9e020459284711099006601e8118801f00040588425083610ac06882db05560cec056814e801700440588034800302c400040098aae07d403c826508e605fa000c0010012044c079800a80130024007400b81de0062004c00900160454076801b020e2722005c0090186002c00dc0010e4623d40a04009800203f40b380e900da03b400483b700fe1004215804f00921d3a005c00100da12143a7400982ce0004077805c8003008400d804d086a00040b98b1680030004010801b01fa03a400580090b5a3022004c021003603f407483c500e500060008009004203f4074801b01da013406f85570aa6002c2e7856f0f520352004cb170003008407e80e9003603b402680df0aa6002c000816702de04dc23f8009170e05c44d8802d04560a3402a8be115ca089425040098042059c07e80df02de11fc00d804d026e03a4076855702c201b4005800100122d344f38485008608ac02b831f057a0bd400f4009804203f4074801b01da0134004401b81fa037c00d8018802b008c5238014804300bc01381570b9e008458b4027804e00bc21a4027962e002c007802b0002009c0b78173008a) (q (ReplayFast.packedGroup 4 0x940058055085611dc00880a5006d00060068c110002030c00680f7029603e43ae400181620024002810b0a0603ec0008424800b003424180f7000a11dc3ae400580aa00340a9800f090611dc2358013002a291c0578005009500560068153006211ac2418477001e004c4ca801701ee053c07880c70031004e00681530062265400b8029004e107c04f813d17a21a84266801e801f003424180f70856015401384770eba054c018846b13fa00e45ae400d801e05540bc800f02aa02a40068007001e055405480a50d56054c00484930f36004c24080c9023600942738223010601a2009c007015200740138066801f03dc0098015001e001c0548020802b05e4007c00f001200ac0484013801e030c009817910e5004e07c800c801f03dc004800f000e004c0548493013607740128015002200ea009c00f01ee02c400386ab00260044010c0a5004a008a009c0070856013c23b807f0155003e0bc880101ee11dc0588055001e004c0ad815d02be11c432e8b59158e197c5e780a3017a01042e085ec802711c455a400f82f200240ac82db001e02ac082862f08561094098859b076e031c5d3400f8eba004a006c011001610aa004c009018601d2004c01b0aae0084007800d00060584019802d094600bc00485370eb500ce2ab800302c2) (ReplayFast.packedGroup 0 0x21544004864d0005000600d8001000e003424180f70162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22484 : (runProg 6 (evenMask 217) (s22484,get4 s22484 0) p22484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h54 h55 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u52 := (R u56 (R u54 (R u40 Z2890 40) 54) 56)
  have u24 := (R u56 (R u54 (R u40 Z2894 40) 54) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s22484 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5568 u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z6883 u52 52) u55 55),Z864,Z864⟩,(R u71 Z2021 71),Z3641⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5817 u50 50) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7240 u24 24),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z4346 u50 50)⟩,⟨⟨(R u65 Z431 65),Z6260,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),(R Z7594 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 Z2955 121),(R (R Z5004 u38 38) u109 109)⟩,⟨⟨Z679,Z6604,Z679,Z679⟩,(R u106 Z1758 106),Z3352,(R (R (R (R Z5393 u53 53) u90 90) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5627 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z6900 u55 55),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u106 Z2177 106),Z3727⟩,⟨⟨(R u7 Z303 7),Z5976,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7277 u55 55),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2542 121),(R Z4446 u50 50)⟩,⟨⟨(R u76 Z522 76),(R Z6348 u55 55),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7727 u24 24),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z5214 u22 22) u109 109)⟩,⟨⟨(R u7 Z719 7),(R Z6721 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u40 Z1819 40),Z3413,(R Z5434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5689 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z7021 u55 55),Z1103,Z1103⟩,Z2250,Z3830⟩,⟨⟨(R u71 Z328 71),Z6052,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R Z7450 u28 28),Z1391,Z1391⟩,Z2642,(R (R Z4598 u50 50) u107 107)⟩,⟨⟨(R u76 Z587 76),Z6424,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1658,(R (R Z7752 u28 28) u52 52),Z1658,Z1658⟩,Z3115,(R (R Z5280 u22 22) u107 107)⟩,⟨⟨Z758,Z6789,Z758,Z758⟩,Z1858,Z3472,(R (R Z5473 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z7148,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2316 u46 46) u61 61),Z3883⟩,⟨⟨(R u71 Z365 71),Z6176,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1497,(R (R Z7520 u24 24) u52 52),Z1497,Z1497⟩,Z2700,Z4702⟩,⟨⟨Z620,(R Z6508 u24 24),Z620,Z620⟩,⟨Z1712,Z7827,Z1712,Z1712⟩,(R u126 Z3302 126),(R (R (R Z5323 u53 53) u90 90) u117 117)⟩,⟨⟨Z808,(R Z6844 u28 28),Z808,Z808⟩,(R (R Z1923 u109 109) u117 117),Z3591,(R Z5515 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z6887,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u40 Z2035 40),Z3647⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R (R Z5824 u50 50) u53 53) u109 109) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u57 Z1242 57),(R (R Z7247 u24 24) u55 55),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u40 Z2463 40),Z4362⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z6284,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1580,Z7615,Z1580,Z1580⟩,(R u121 Z2959 121),(R (R (R Z5025 u53 53) u107 107) u117 117)⟩,⟨⟨Z692,Z6644,Z692,Z692⟩,Z1773,Z3372,(R (R (R Z5408 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5634 u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z6939,Z1023,Z1023⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3735⟩,⟨⟨(R u7 Z315 7),(R Z5992 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),Z7300,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2596,(R Z4470 u38 38)⟩,⟨⟨(R u76 Z574 76),(R Z6364 u28 28),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1638,(R Z7734 u28 28),Z1638,Z1638⟩,(R u121 Z3046 121),(R (R (R Z5231 u22 22) u53 53) u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z6738 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u40 Z1825 40),Z3424,Z5438⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5703 u53 53) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,Z7064,Z1110,Z1110⟩,(R (R Z2268 u12 12) u42 42),Z3859⟩,⟨⟨(R u71 Z332 71),Z6080,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,Z7464,Z1427,Z1427⟩,Z2647,(R Z4622 u109 109)⟩,⟨⟨(R u76 Z591 76),(R Z6448 u55 55),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1672 1),(R (R Z7765 u28 28) u55 55),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z3119 u122 122),(R (R Z5287 u22 22) u109 109)⟩,⟨⟨(R Z781 u12 12),(R Z6807 u24 24),(R Z781 u12 12),(R Z781 u12 12)⟩,(R Z1865 u104 104),Z3512,(R Z5481 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z7157 u55 55),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,Z4074⟩,⟨⟨Z387,(R Z6192 u24 24),Z387,Z387⟩,⟨(R u126 Z1535 126),Z7561,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2717 u84 84) u120 120),(R Z4955 u38 38)⟩,⟨⟨Z646,(R (R Z6528 u24 24) u52 52),Z646,Z646⟩,⟨Z1739,(R (R Z7832 u52 52) u55 55),Z1739,Z1739⟩,Z3317,(R (R Z5352 u38 38) u90 90)⟩,⟨⟨(R u1 Z821 1),Z6849,(R u1 Z821 1),(R u1 Z821 1)⟩,(R (R Z1975 u110 110) u118 118),Z3610,(R Z5526 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5603 u38 38),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6891 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2083,Z3663⟩,⟨⟨Z291,(R (R (R Z5839 u50 50) u53 53) u117 117),Z291,Z291⟩,⟨(R u121 Z1277 121),(R Z7254 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2490,Z4393⟩,⟨⟨(R u106 Z484 106),Z6300,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1590,(R (R Z7693 u24 24) u28 28),Z1590,Z1590⟩,(R u121 Z2963 121),(R Z5034 u109 109)⟩,⟨⟨(R Z703 u110 110),Z6664,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1791,Z3380,(R Z5422 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5655 u38 38) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1050,(R Z6961 u28 28),Z1050,Z1050⟩,Z2198,Z3756⟩,⟨⟨(R u71 Z319 71),Z6016,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,(R Z7355 u28 28),Z1372,Z1372⟩,(R Z2610 u122 122),Z4494⟩,⟨⟨(R u76 Z579 76),Z6380,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1643,(R (R Z7740 u28 28) u55 55),Z1643,Z1643⟩,Z3071,(R (R (R Z5243 u22 22) u53 53) u117 117)⟩,⟨⟨(R u71 Z740 71),Z6745,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1833,Z3441,(R Z5448 u50 50)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5720 u38 38) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u118 118),(R Z7081 u55 55),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u106 Z2282 106),Z3863⟩,⟨⟨(R u7 Z336 7),Z6112,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,(R Z7473 u55 55),Z1447,Z1447⟩,Z2656,(R Z4644 u109 109)⟩,⟨⟨(R u76 Z595 76),Z6464,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1694 65),Z7769,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5293 u22 22)⟩,⟨⟨Z788,(R (R Z6829 u24 24) u28 28),Z788,Z788⟩,Z1871,Z3563,(R (R Z5490 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5794 u107 107) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),Z7202,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u63 Z2413 63),(R Z4246 u22 22)⟩,⟨⟨(R u65 Z415 65),Z6224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),(R Z7581 u24 24),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4971 u109 109)⟩,⟨⟨(R Z651 u109 109),(R Z6548 u28 28),(R Z651 u109 109),(R Z651 u109 109)⟩,(R u106 Z1746 106),Z3322,(R (R (R Z5359 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6859,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u40 (R u7 Z1984 7) 40),Z3615,(R (R (R Z5538 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5619 u50 50) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z6895,Z954,Z954⟩,(R u121 (R u106 Z2117 106) 121),Z3692⟩,⟨⟨Z295,Z5956,Z295,Z295⟩,⟨Z1296,Z7261,Z1296,Z1296⟩,(R (R Z2504 u104 104) u110 110),Z4414⟩,⟨⟨(R Z514 u12 12),Z6324,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1604 u127 127),(R Z7702 u24 24),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z3020 57),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z6700 u55 55),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1815 u107 107),Z3386,Z5426⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R Z6999 u28 28) u52 52),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2212,Z3763⟩,⟨⟨(R u71 Z324 71),Z6032,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R Z7437 u24 24),Z1384,Z1384⟩,(R (R Z2634 u52 52) u55 55),(R (R Z4530 u38 38) u50 50)⟩,⟨⟨(R u76 Z583 76),(R Z6408 u24 24),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1654,(R (R Z7747 u28 28) u55 55),Z1654,Z1654⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5260 u22 22) u38 38) u109 109)⟩,⟨⟨(R u71 Z748 71),(R Z6769 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1848,Z3454,(R (R Z5456 u38 38) u109 109)⟩⟩,⟨⟨⟨Z88,(R (R Z5727 u38 38) u109 109),Z88,Z88⟩,⟨(R Z1128 u118 118),(R Z7129 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u76 Z2286 76),Z3875⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z6128 u24 24),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1484,(R Z7491 u28 28),Z1484,Z1484⟩,Z2663,Z4666⟩,⟨⟨Z599,Z6484,Z599,Z599⟩,⟨(R u65 Z1701 65),Z7791,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126),(R (R Z5301 u22 22) u50 50)⟩,⟨⟨(R u76 Z797 76),(R Z6839 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,(R Z1919 u109 109),Z3572,(R Z5510 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5802 u50 50) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z7224,Z1222,Z1222⟩,(R (R Z2449 u107 107) u109 109),Z4319⟩,⟨⟨(R u65 Z424 65),Z6244,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1557 63),(R Z7589 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u57 Z2946 57),(R Z4991 u38 38)⟩,⟨⟨Z657,Z6576,Z657,Z657⟩,(R u106 Z1753 106),Z3333,(R (R Z5383 u90 90) u107 107)⟩,⟨⟨(R u65 Z853 65),Z6866,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1995 7),Z3632,(R Z5559 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z866 20),Z6884,(R u20 Z866 20),(R u20 Z866 20)⟩,(R u71 Z2022 71),Z3642⟩,⟨⟨Z247,(R Z5818 u109 109),Z247,Z247⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7241 u24 24),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2454,(R (R Z4353 u53 53) u117 117)⟩,⟨⟨Z436,Z6268,Z436,Z436⟩,⟨(R u63 Z1568 63),(R (R Z7595 u28 28) u52 52),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u121 Z2956 121),(R Z5005 u38 38)⟩,⟨⟨Z680,(R Z6628 u55 55),Z680,Z680⟩,Z1761,Z3353,(R (R Z5395 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5628 u53 53) u109 109) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R Z6916 u55 55),(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3729⟩,⟨⟨(R u7 Z304 7),Z5980,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R Z7288 u52 52),Z1341,Z1341⟩,(R u121 Z2547 121),Z4450⟩,⟨⟨(R u76 Z525 76),Z6352,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z7729 u24 24) u55 55),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z5216 u22 22) u50 50)⟩,⟨⟨(R u7 Z720 7),Z6724,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1820,Z3415,(R Z5435 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,(R Z7032 u52 52),Z1104,Z1104⟩,Z2259,Z3835⟩,⟨⟨(R u71 Z329 71),Z6056,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,(R (R Z7451 u28 28) u52 52),Z1392,Z1392⟩,Z2644,(R Z4602 u107 107)⟩,⟨⟨(R u76 Z588 76),Z6428,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1659,(R (R Z7753 u28 28) u55 55),Z1659,Z1659⟩,Z3116,(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117)⟩,⟨⟨Z774,Z6790,Z774,Z774⟩,Z1859,Z3501,(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5738 u38 38) u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z7151 u55 55),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2318 u46 46) u61 61),Z3885⟩,⟨⟨(R u71 Z366 71),Z6180,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1498,(R Z7524 u28 28),Z1498,Z1498⟩,Z2706,(R (R Z4944 u90 90) u109 109)⟩,⟨⟨Z621,(R Z6512 u24 24),Z621,Z621⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z7828 u52 52),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u126 Z3303 126),(R (R Z5332 u90 90) u109 109)⟩,⟨⟨Z811,(R Z6845 u28 28),Z811,Z811⟩,Z1957,Z3593,Z5516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5594 u53 53) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z6888,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u56 (R u40 Z2047 40) 56),Z3649⟩,⟨⟨Z287,(R (R Z5826 u50 50) u109 109),Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z7248 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u40 Z2472 40),Z4374⟩,⟨⟨(R u106 Z473 106),(R Z6288 u52 52),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1581,Z7627,Z1581,Z1581⟩,(R u121 Z2960 121),(R Z5029 u109 109)⟩,⟨⟨(R Z700 u110 110),(R Z6648 u52 52),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1787,Z3373,(R (R (R Z5413 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u22 22),Z6942,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3737⟩,⟨⟨(R u7 Z316 7),Z5996,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),Z7303,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2602,(R Z4478 u107 107)⟩,⟨⟨(R u76 Z575 76),Z6368,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1639,(R Z7737 u28 28),Z1639,Z1639⟩,(R u121 Z3048 121),(R Z5235 u22 22)⟩,⟨⟨(R u71 Z733 71),Z6740,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1827,Z3425,(R (R Z5439 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5717 u38 38) u107 107) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z7074,Z1114,Z1114⟩,(R u106 Z2279 106),Z3860⟩,⟨⟨(R u71 Z333 71),Z6092,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u76 Z1430 76),Z7465,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2648,(R Z4624 u109 109)⟩,⟨⟨(R u76 Z592 76),(R Z6452 u24 24),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1675 1),(R (R Z7766 u28 28) u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z3120 u122 122),(R (R (R (R Z5288 u22 22) u53 53) u109 109) u117 117)⟩,⟨⟨(R Z783 u12 12),(R Z6808 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1866 u104 104),Z3519,(R (R Z5482 u50 50) u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z5789 u107 107) u109 109),Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z7168 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2402,(R Z4086 u107 107)⟩,⟨⟨(R u1 Z389 1),Z6200,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1536 126),(R (R Z7566 u52 52) u55 55),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2718 u84 84) u120 120),(R Z4958 u109 109)⟩,⟨⟨(R Z647 u109 109),(R (R Z6532 u24 24) u55 55),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u106 Z1740 106),(R Z7849 u52 52),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z3318,(R (R Z5355 u90 90) u109 109)⟩,⟨⟨(R u1 Z823 1),Z6852,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3611,(R (R Z5528 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z6892,Z917,Z917⟩,(R u57 Z2095 57),Z3689⟩,⟨⟨Z292,(R (R Z5848 u53 53) u117 117),Z292,Z292⟩,⟨(R u121 Z1279 121),(R (R Z7255 u28 28) u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2501 u104 104) u110 110),(R Z4398 u50 50)⟩,⟨⟨Z493,Z6304,Z493,Z493⟩,⟨(R Z1601 u127 127),(R (R Z7694 u24 24) u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z5038 u53 53) u117 117)⟩,⟨⟨(R Z704 u110 110),(R Z6672 u55 55),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1792,Z3382,(R Z5423 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,(R Z6993 u28 28),Z1051,Z1051⟩,Z2207,Z3757⟩,⟨⟨(R u71 Z320 71),Z6020,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,(R (R Z7360 u28 28) u52 52),Z1373,Z1373⟩,(R (R Z2611 u118 118) u122 122),Z4506⟩,⟨⟨(R u76 Z580 76),Z6392,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1649,(R Z7741 u28 28),Z1649,Z1649⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5253 u22 22)⟩,⟨⟨(R u71 Z742 71),(R Z6753 u24 24),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u40 Z1836 40),Z3443,Z5449⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1125 u118 118),Z7088,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u106 (R u76 Z2283 76) 106),Z3864⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z6116,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1461,(R Z7484 u52 52),Z1461,Z1461⟩,Z2658,(R Z4650 u50 50)⟩,⟨⟨(R u76 Z596 76),Z6468,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1695 65),Z7772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z3195 126),(R (R (R Z5294 u22 22) u53 53) u117 117)⟩,⟨⟨(R u76 Z790 76),(R Z6832 u24 24),(R u76 Z790 76),(R u76 Z790 76)⟩,(R Z1893 u38 38),Z3564,(R (R (R Z5495 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5796 u50 50) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z7204 u24 24),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u63 Z2415 63),(R Z4266 u90 90)⟩,⟨⟨(R u65 Z418 65),(R Z6232 u55 55),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1547 u90 90),(R Z7584 u24 24),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4975 u53 53) u117 117)⟩,⟨⟨Z652,(R Z6560 u28 28),Z652,Z652⟩,(R u106 Z1749 106),Z3324,(R (R Z5366 u38 38) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z6861 u52 52),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u40 (R u7 Z1986 7) 40),Z3616,(R (R Z5551 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5623 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z6897,Z958,Z958⟩,(R u121 (R u106 Z2119 106) 121),Z3696⟩,⟨⟨Z296,Z5964,Z296,Z296⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7262,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2506 u104 104) u110 110),Z4422⟩,⟨⟨(R Z515 u12 12),Z6328,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1605 u127 127),(R Z7714 u24 24),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z3021 57),(R Z5210 u22 22)⟩,⟨⟨(R u7 Z713 7),(R Z6708 u55 55),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1816 u107 107),Z3388,(R (R Z5427 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5680 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u117 117),Z7012,(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2242,Z3787⟩,⟨⟨(R u71 Z325 71),Z6036,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R (R Z7443 u24 24) u55 55),Z1388,Z1388⟩,(R (R Z2635 u52 52) u55 55),(R (R (R Z4540 u38 38) u53 53) u117 117)⟩,⟨⟨(R u76 Z584 76),(R Z6412 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1655,(R Z7748 u28 28),Z1655,Z1655⟩,Z3104,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117)⟩,⟨⟨(R u71 Z749 71),Z6772,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1852,Z3469,(R Z5457 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z5728 u38 38) u53 53) u109 109) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z7130 u28 28),Z1129,Z1129⟩,(R u76 Z2287 76),Z3880⟩,⟨⟨(R u71 Z361 71),Z6160,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,(R (R Z7512 u24 24) u28 28),Z1485,Z1485⟩,Z2665,(R Z4674 u50 50)⟩,⟨⟨Z609,(R Z6492 u55 55),Z609,Z609⟩,⟨(R u65 Z1703 65),Z7799,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R (R Z5303 u22 22) u53 53) u117 117)⟩,⟨⟨Z800,(R Z6840 u28 28),Z800,Z800⟩,(R Z1920 u117 117),Z3575,(R Z5512 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R Z7227 u24 24),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z4322⟩,⟨⟨(R u65 Z427 65),Z6248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1560 63),(R Z7590 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u57 Z2947 57),Z4995⟩,⟨⟨Z663,Z6580,Z663,Z663⟩,(R u106 Z1755 106),Z3339,(R (R Z5385 u90 90) u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z6867 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2016 71),Z3633,(R (R Z5560 u50 50) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5582 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,Z6885,Z897,Z897⟩,(R u71 Z2023 71),Z3644⟩,⟨⟨(R Z268 u22 22),(R (R (R Z5819 u53 53) u109 109) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1235,(R Z7244 u24 24),Z1235,Z1235⟩,(R u40 Z2459 40),(R (R Z4355 u53 53) u117 117)⟩,⟨⟨Z440,Z6272,Z440,Z440⟩,⟨(R u63 Z1569 63),(R (R Z7596 u28 28) u55 55),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u121 Z2957 121),(R (R (R Z5008 u38 38) u53 53) u117 117)⟩,⟨⟨Z683,Z6632,Z683,Z683⟩,Z1765,Z3355,(R (R (R Z5399 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5630 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),Z6925,(R u20 Z973 20),(R u20 Z973 20)⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3732⟩,⟨⟨(R u7 Z306 7),Z5984,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1353,(R Z7289 u55 55),Z1353,Z1353⟩,(R u121 Z2548 121),(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R Z545 u107 107),Z6356,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1634,(R (R Z7730 u24 24) u52 52),Z1634,Z1634⟩,(R u57 Z3032 57),(R (R (R Z5218 u22 22) u53 53) u117 117)⟩,⟨⟨(R u7 Z722 7),Z6731,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1822,Z3417,Z5436⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5696 u50 50),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z7042 u24 24),Z1105,Z1105⟩,(R (R Z2264 u12 12) u42 42),Z3854⟩,⟨⟨(R u71 Z330 71),Z6068,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,Z7457,Z1393,Z1393⟩,Z2645,(R Z4604 u107 107)⟩,⟨⟨(R u76 Z589 76),Z6436,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1663 1),(R Z7763 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3117,(R (R Z5285 u22 22) u109 109)⟩,⟨⟨(R Z779 u12 12),(R Z6791 u52 52),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1860,Z3503,(R (R Z5475 u50 50) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),Z7154,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2320 u46 46) u61 61),Z3886⟩,⟨⟨(R u71 Z368 71),Z6184,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1499,(R (R Z7530 u28 28) u55 55),Z1499,Z1499⟩,(R (R Z2714 u84 84) u120 120),(R (R (R Z4948 u53 53) u90 90) u117 117)⟩,⟨⟨Z625,(R Z6520 u24 24),Z625,Z625⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z7829 u55 55),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u126 Z3306 126),(R (R (R Z5336 u53 53) u90 90) u117 117)⟩,⟨⟨(R u1 Z814 1),(R (R Z6846 u28 28) u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3596,(R (R Z5517 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5599 u38 38) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z6889,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u40 Z2048 40),Z3651⟩,⟨⟨Z288,(R (R (R Z5828 u53 53) u109 109) u117 117),Z288,Z288⟩,⟨(R u121 Z1274 121),(R Z7250 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2477 u46 46) u64 64),(R Z4386 u107 107)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z6292 u55 55),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1582,(R (R Z7632 u52 52) u55 55),Z1582,Z1582⟩,(R u121 Z2961 121),(R (R Z5030 u50 50) u109 109)⟩,⟨⟨(R Z701 u110 110),(R Z6652 u55 55),(R Z701 u110 110),(R Z701 u110 110)⟩,Z1788,Z3375,Z5419⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5648 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1046 u22 22) u53 53),Z6943,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,Z2194,Z3739⟩,⟨⟨(R u7 Z317 7),Z6004,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),(R Z7322 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2607 u118 118) u122 122),(R Z4482 u109 109)⟩,⟨⟨(R u76 Z577 76),Z6372,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1640,(R Z7738 u28 28),Z1640,Z1640⟩,(R u121 Z3059 121),(R (R Z5239 u22 22) u109 109)⟩,⟨⟨(R u71 Z736 71),Z6741,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u40 Z1829 40),Z3427,(R Z5445 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5718 u38 38) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,Z7075,Z1116,Z1116⟩,(R u106 Z2280 106),Z3861⟩,⟨⟨Z334,(R Z6100 u55 55),Z334,Z334⟩,⟨(R u76 Z1439 76),(R Z7467 u55 55),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2649,(R (R Z4628 u50 50) u109 109)⟩,⟨⟨(R u76 Z593 76),(R Z6456 u28 28),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1689 65),(R (R Z7767 u28 28) u55 55),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z3121 u122 122),(R (R Z5290 u22 22) u109 109)⟩,⟨⟨(R Z784 u12 12),Z6811,(R Z784 u12 12),(R Z784 u12 12)⟩,(R Z1869 u104 104),Z3521,(R (R (R Z5484 u53 53) u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5790 u50 50) u107 107) u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1169 71),(R Z7192 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u63 Z2404 63),(R (R Z4212 u22 22) u38 38)⟩,⟨⟨(R u1 Z392 1),Z6208,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),(R Z7568 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4962 u53 53) u117 117)⟩,⟨⟨(R Z649 u109 109),(R Z6536 u28 28),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u106 Z1743 106),(R (R Z7851 u52 52) u55 55),(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z3320,(R Z5356 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6853,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1977,Z3613,(R (R Z5534 u38 38) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5617 u107 107) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z926 20),Z6893,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u57 Z2100 57),Z3690⟩,⟨⟨Z293,(R (R (R Z5858 u50 50) u53 53) u117 117),Z293,Z293⟩,⟨(R u121 Z1280 121),(R (R Z7256 u28 28) u55 55),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2502 u104 104) u110 110),(R (R Z4407 u53 53) u117 117)⟩,⟨⟨Z509,(R Z6308 u24 24),Z509,Z509⟩,⟨(R Z1602 u127 127),(R (R (R Z7695 u24 24) u28 28) u52 52),(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z3018,(R (R (R Z5043 u50 50) u53 53) u117 117)⟩,⟨⟨Z705,Z6692,Z705,Z705⟩,(R Z1813 u107 107),Z3384,Z5424⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5672 u107 107) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R Z6994 u28 28),Z1054,Z1054⟩,Z2209,Z3760⟩,⟨⟨(R u71 Z321 71),(R Z6024 u52 52),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,Z7367,Z1375,Z1375⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4518 u38 38) u107 107)⟩,⟨⟨(R u76 Z581 76),(R Z6400 u55 55),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1650,(R Z7744 u28 28),Z1650,Z1650⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5254 u22 22) u53 53) u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z6754 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1846,Z3445,(R (R Z5450 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5725 u38 38) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u118 118),(R Z7097 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u106 (R u76 Z2284 76) 106),Z3866⟩,⟨⟨(R u7 Z339 7),Z6120,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7485 u55 55),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2660,Z4654⟩,⟨⟨(R u76 Z597 76),Z6472,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1698 65),Z7778,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z3199 126),(R (R Z5298 u22 22) u50 50)⟩,⟨⟨(R u76 Z795 76),(R Z6835 u24 24),(R u76 Z795 76),(R u76 Z795 76)⟩,(R Z1897 u53 53),Z3566,(R (R Z5504 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z7216 u24 24),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2423,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u65 Z421 65),Z6236,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R (R Z7586 u24 24) u52 52),Z1553,Z1553⟩,(R (R Z2877 u117 117) u127 127),(R Z4983 u109 109)⟩,⟨⟨Z653,(R (R Z6568 u28 28) u55 55),Z653,Z653⟩,Z1750,Z3326,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z849 65),Z6863,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1990 7),Z3619,(R Z5552 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5625 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z6898,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u106 Z2164 106),Z3716⟩,⟨⟨Z298,Z5968,Z298,Z298⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7271 u55 55),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),(R Z4434 u107 107)⟩,⟨⟨(R Z518 u12 12),Z6336,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1606,(R Z7715 u24 24),Z1606,Z1606⟩,(R u57 Z3022 57),(R (R Z5211 u22 22) u38 38)⟩,⟨⟨(R u7 Z714 7),(R (R Z6712 u52 52) u55 55),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1817 u107 107),Z3390,Z5431⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5681 u50 50) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u117 117),(R Z7015 u55 55),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2247,Z3789⟩,⟨⟨(R u71 Z326 71),Z6040,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,(R Z7445 u28 28),Z1389,Z1389⟩,(R (R Z2638 u52 52) u55 55),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u76 Z585 76),Z6416,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1656,(R Z7750 u28 28),Z1656,Z1656⟩,Z3106,(R (R Z5266 u22 22) u38 38)⟩,⟨⟨(R u71 Z751 71),(R Z6783 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1853,Z3470,(R (R Z5458 u38 38) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5730 u38 38) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z7135 u28 28) u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u76 Z2288 76),Z3881⟩,⟨⟨(R u71 Z362 71),(R Z6168 u55 55),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1495,(R Z7515 u24 24),Z1495,Z1495⟩,Z2694,(R (R (R Z4680 u50 50) u53 53) u117 117)⟩,⟨⟨Z615,(R (R Z6496 u24 24) u28 28),Z615,Z615⟩,⟨(R u65 Z1704 65),Z7812,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R (R Z5308 u22 22) u53 53) u117 117)⟩,⟨⟨(R u76 Z802 76),(R Z6841 u28 28),(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R Z1921 u109 109) u117 117),Z3579,(R Z5513 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z7238 u24 24) u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2451 u109 109) u127 127),(R Z4334 u107 107)⟩,⟨⟨(R u65 Z428 65),(R Z6252 u24 24),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1562 63),(R Z7591 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4996 u50 50)⟩,⟨⟨(R Z673 u30 30),Z6592,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u106 Z1756 106),Z3341,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117)⟩,⟨⟨(R u65 Z856 65),Z6878,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2018 71),Z3635,(R (R (R Z5562 u53 53) u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5592 u50 50),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z6886,Z909,Z909⟩,(R Z2024 u104 104),Z3645⟩,⟨⟨(R Z269 u38 38),(R Z5821 u109 109),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1239 57),(R Z7245 u24 24),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2461,(R (R Z4356 u53 53) u117 117)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6280,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1574,Z7614,Z1574,Z1574⟩,(R u121 Z2958 121),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨Z689,Z6640,Z689,Z689⟩,Z1770,Z3359,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5632 u50 50),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z6928,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,(R (R u106 Z2186 106) u122 122),Z3733⟩,⟨⟨(R u7 Z314 7),(R Z5988 u24 24),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R (R Z7292 u52 52) u55 55),Z1358,Z1358⟩,Z2589,Z4462⟩,⟨⟨(R u76 Z573 76),(R Z6360 u24 24),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1637,(R Z7733 u28 28),Z1637,Z1637⟩,(R u57 Z3033 57),(R (R Z5224 u22 22) u38 38)⟩,⟨⟨(R u7 Z723 7),Z6733,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u40 Z1823 40),Z3422,(R Z5437 u50 50)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5698 u53 53) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z7061,Z1108,Z1108⟩,(R (R Z2266 u12 12) u42 42),Z3858⟩,⟨⟨(R u71 Z331 71),Z6076,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1426 76),Z7458,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2646,(R Z4614 u107 107)⟩,⟨⟨(R u76 Z590 76),Z6440,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1666 1),(R (R Z7764 u28 28) u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z3118 u122 122),(R (R (R Z5286 u22 22) u50 50) u109 109)⟩,⟨⟨(R Z780 u12 12),(R Z6796 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1864,Z3505,(R (R (R Z5477 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R Z7156 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2321 u61 61),Z3947⟩,⟨⟨(R Z386 u104 104),Z6188,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u126 Z1530 126),Z7548,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2715 u84 84) u120 120),Z4953⟩,⟨⟨Z631,(R Z6524 u24 24),Z631,Z631⟩,⟨(R (R (R Z1738 u38 38) u42 42) u50 50),(R Z7831 u55 55),(R (R (R Z1738 u38 38) u42 42) u50 50),(R (R (R Z1738 u38 38) u42 42) u50 50)⟩,(R (R Z3315 u120 120) u127 127),(R (R (R Z5348 u53 53) u90 90) u117 117)⟩,⟨⟨(R u1 Z817 1),(R (R Z6847 u28 28) u55 55),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3609,(R Z5521 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5602 u38 38) u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z6890 u24 24),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u40 (R Z2052 u38 38) 40),Z3661⟩,⟨⟨Z290,(R (R (R Z5833 u53 53) u109 109) u117 117),Z290,Z290⟩,⟨(R u121 Z1276 121),(R Z7253 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2487,(R Z4392 u109 109)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z6296,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1585,(R (R Z7690 u24 24) u28 28),Z1585,Z1585⟩,(R u121 Z2962 121),(R (R (R Z5032 u53 53) u109 109) u117 117)⟩,⟨⟨(R Z702 u110 110),Z6660,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1790,Z3376,(R Z5420 u38 38)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5654 u38 38) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u53 53),(R Z6945 u55 55),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2196,Z3754⟩,⟨⟨(R u71 Z318 71),Z6008,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R Z7346 u24 24),Z1369,Z1369⟩,(R (R Z2608 u118 118) u122 122),(R Z4490 u50 50)⟩,⟨⟨(R u76 Z578 76),Z6376,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1641,(R (R Z7739 u28 28) u52 52),Z1641,Z1641⟩,(R (R Z3069 u107 107) u127 127),(R (R Z5241 u22 22) u50 50)⟩,⟨⟨(R u71 Z739 71),Z6744,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u40 Z1831 40),Z3430,Z5447⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5719 u38 38) u50 50) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,Z7078,Z1119,Z1119⟩,(R u106 (R u76 Z2281 76) 106),Z3862⟩,⟨⟨(R u7 Z335 7),Z6108,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7470,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2651,(R (R (R Z4634 u53 53) u109 109) u117 117)⟩,⟨⟨(R u76 Z594 76),Z6460,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1692 65),(R (R (R Z7768 u28 28) u52 52) u55 55),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z3123 u122 122),(R (R Z5292 u22 22) u50 50)⟩,⟨⟨(R u76 Z785 76),Z6822,(R u76 Z785 76),(R u76 Z785 76)⟩,(R Z1870 u104 104),Z3522,(R Z5488 u50 50)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R (R Z5792 u53 53) u107 107) u109 109) u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1171 71),(R Z7201 u55 55),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u63 Z2407 63),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u1 Z398 1),Z6212,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),(R (R Z7578 u24 24) u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4968 u38 38)⟩,⟨⟨(R Z650 u109 109),(R Z6544 u28 28),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1744,(R (R Z7852 u52 52) u55 55),Z1744,Z1744⟩,Z3321,(R (R Z5357 u50 50) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6856,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u40 (R u7 Z1981 7) 40),Z3614,(R Z5535 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5618 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z6894,Z943,Z943⟩,(R u57 Z2102 57),Z3691⟩,⟨⟨Z294,(R (R Z5864 u53 53) u117 117),Z294,Z294⟩,⟨(R Z1282 u90 90),Z7258,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2503 u110 110),(R (R Z4408 u53 53) u117 117)⟩,⟨⟨Z512,Z6316,Z512,Z512⟩,⟨(R Z1603 u127 127),(R (R (R Z7696 u24 24) u28 28) u55 55),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z5047 u53 53) u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z6696 u52 52),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1814,Z3385,(R Z5425 u50 50)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5673 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1060,(R Z6997 u28 28),Z1060,Z1060⟩,Z2210,Z3762⟩,⟨⟨(R u71 Z322 71),(R Z6028 u55 55),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,(R Z7413 u28 28),Z1376,Z1376⟩,Z2613,(R (R Z4524 u38 38) u109 109)⟩,⟨⟨(R u76 Z582 76),Z6404,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1653,(R (R Z7746 u28 28) u52 52),Z1653,Z1653⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5256 u22 22)⟩,⟨⟨(R u71 Z746 71),Z6757,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1847,Z3451,(R (R Z5455 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5726 u38 38) u50 50) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u118 118),Z7100,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2285,Z3868⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z6124,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7486 u52 52),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2661,(R (R Z4658 u53 53) u117 117)⟩,⟨⟨(R u76 Z598 76),Z6480,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1700 65),Z7779,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z3203 126),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117)⟩,⟨⟨(R u76 Z796 76),(R (R Z6837 u24 24) u52 52),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1898,Z3570,Z5509⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5800 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,(R Z7217 u28 28),Z1210,Z1210⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z4306 u90 90)⟩,⟨⟨(R u65 Z422 65),Z6240,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,(R Z7588 u28 28),Z1554,Z1554⟩,(R u57 Z2941 57),(R (R Z4987 u53 53) u117 117)⟩,⟨⟨Z654,Z6572,Z654,Z654⟩,(R u106 Z1752 106),Z3328,(R (R (R Z5382 u90 90) u107 107) u109 109)⟩,⟨⟨(R u65 Z851 65),Z6865,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1992 7),Z3620,(R (R (R Z5555 u53 53) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5626 u50 50) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z6899 u52 52),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u106 Z2171 106),Z3725⟩,⟨⟨(R u7 Z302 7),Z5972,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7274,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u121 Z2541 121),(R Z4438 u109 109)⟩,⟨⟨Z519,Z6340,Z519,Z519⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z7717 u24 24) u55 55),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5213 u22 22) u107 107)⟩,⟨⟨(R u7 Z716 7),Z6713,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1818,Z3412,(R Z5432 u38 38)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u117 117),Z7018,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2248,Z3823⟩,⟨⟨(R u71 Z327 71),Z6044,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,(R Z7446 u28 28),Z1390,Z1390⟩,Z2640,(R Z4594 u107 107)⟩,⟨⟨(R u76 Z586 76),Z6420,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1657,(R Z7751 u28 28),Z1657,Z1657⟩,Z3114,(R (R (R Z5277 u22 22) u107 107) u109 109)⟩,⟨⟨Z754,Z6786,Z754,Z754⟩,Z1854,Z3471,(R (R (R Z5460 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5732 u38 38) u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),Z7145,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2310,Z3882⟩,⟨⟨(R u71 Z363 71),Z6172,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1496,(R Z7518 u24 24),Z1496,Z1496⟩,Z2695,(R Z4686 u50 50)⟩,⟨⟨Z618,(R Z6500 u24 24),Z618,Z618⟩,⟨Z1706,(R Z7813 u52 52),Z1706,Z1706⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5320 u90 90)⟩,⟨⟨(R u76 Z803 76),(R Z6842 u28 28),(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R Z1922 u109 109) u117 117),Z3589,Z5514⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7239 u24 24),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R Z2452 u107 107) u127 127),Z4342⟩,⟨⟨(R u65 Z430 65),(R Z6256 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R Z7593 u28 28),Z1564,Z1564⟩,(R u121 Z2954 121),(R (R Z4998 u53 53) u117 117)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6600 u55 55),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1757,Z3351,(R (R Z5390 u90 90) u109 109)⟩,⟨⟨Z859,(R Z6879 u52 52),Z859,Z859⟩,(R u71 Z2019 71),Z3637,(R Z5564 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22484 ok22484)
