import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105557411708939) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 918828888695078956) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 1103478675124649996) (lf 14027448521) (lf 14027448521)) (node (lf 1007675) (lf 104465953390654) (lf 1007675) (lf 1007675))) (node (node (lf 81000834017446539126980612) (lf 123152013983755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577454263) (lf 8486484158687564480566) (lf 16577454263) (lf 16577454263)) (node (lf 104576584825608357357895706) (lf 1103503967650562116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440925)) (node (node (lf 1499289) (lf 8265060162915189489688) (lf 1499289) (lf 1499289)) (node (lf 15235326147) (lf 7822338327135587500096) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668572) (lf 999873890375893000) (lf 140752589668572) (lf 140752589668572)) (lf 3195211)) (node (node (lf 55528357437477) (lf 954873077803057192) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500821782538) (lf 9150566957436944203852) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17114718439) (lf 936857584076980294) (lf 17114718439) (lf 17114718439)) (lf 3506557))) (node (node (node (lf 1335443) (lf 139647305891898) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 1745107) (lf 134704134258768) (lf 1745107) (lf 1745107)) (node (lf 14093884496544365527102) (lf 8191291221909447508030) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302673) (lf 954846689523728408) (lf 1302673) (lf 1302673)) (node (lf 11585104749883086422042) (lf 981890277923356730) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869909) (lf 101165002981384) (lf 6241869909) (lf 6241869909)) (lf 3162411)) (node (node (lf 6107127827) (lf 9150593950447406153752) (lf 6107127827) (lf 6107127827)) (node (lf 112713432342661) (lf 9150566950839874437184) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808365607) (lf 828747003226963980) (lf 61029808365607) (lf 61029808365607)) (lf 3539285)) (node (node (lf 56628540137507) (lf 1035944469373550632) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 9371927890719907987540) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007735) (lf 855768597501820954) (lf 1007735) (lf 1007735)) (lf 83569594793995))) (node (node (node (lf 11074117765) (lf 918844284475113544) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766673) (lf 1144014369366425654) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1103512761596231716) (lf 117112149942421) (lf 117112149942421)) (lf 2105537)) (node (node (lf 3288473609) (lf 9371720692151699734552) (lf 3288473609) (lf 3288473609)) (node (lf 140200551833775) (lf 1008918473160097850) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 7453223270889304653832) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 4228112411) (lf 1035922479140667432) (lf 4228112411) (lf 4228112411)) (node (lf 113812943986883) (lf 9150503904843137646664) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941383) (lf 738675011216506906) (lf 135805726941383) (lf 135805726941383)) (lf 3375461)) (node (node (lf 1333088032240467976) (lf 819749694074175532) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 990906280989769868) (lf 1117012562409193562) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023635) (lf 7674728330355460833316) (lf 2023635) (lf 2023635)) (lf 123151745089547))) (node (node (node (lf 110511187435657) (lf 1008922871206674443) (lf 110511187435657) (lf 110511187435657)) (node (lf 2523172) (lf 9371846809433940754486) (lf 2523172) (lf 2523172)) (node (lf 66526963769429) (lf 134701986283568) (lf 66526963769429) (lf 66526963769429)) (lf 3293449)) (node (node (lf 14161191059) (lf 7822284261949826400280) (lf 14161191059) (lf 14161191059)) (node (lf 106115557171377) (lf 1035951066443415610) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070879) (lf 882806691161735176) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 1335331) (lf 112155286781992) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 9371954905720602493000) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 1071946881200668708) (lf 7315693613) (lf 7315693613)) (lf 3424627)) (node (node (lf 11068532857727317475340) (lf 7527136367765052981292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 134700107628552) (lf 14966989007) (lf 14966989007)) (node (lf 2040055) (lf 1071957877524906022) (lf 2040055) (lf 2040055)) (lf 1144008871808172043)))) (node (node (node (node (lf 286727) (lf 116553870163979) (lf 286727) (lf 286727)) (node (lf 7449485359) (lf 8265096202707324796972) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 1103496267310956556) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105589) (lf 107764488273988) (lf 2105589) (lf 2105589))) (node (node (lf 918813498284261508) (lf 1144037459110920203) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 136901614297241) (lf 8486511180285328752694) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439179) (lf 1103496271471706186) (lf 121510733439179) (lf 121510733439179)) (lf 3244321)) (node (node (lf 1499295) (lf 8265096191712208519192) (lf 1499295) (lf 1499295)) (node (lf 14161633475) (lf 8486421113790339317824) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 747678911399510028) (lf 6913040483) (lf 6913040483)) (lf 3490125)) (node (node (lf 88255274378863047984037892) (lf 1035937872303685672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 9150593979034708475980) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773452495) (lf 828752501724708890) (lf 140203773452495) (lf 140203773452495)) (lf 3408255))) (node (node (node (lf 1089541) (lf 954868679756480523) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 9150620983040286703660) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 1103496268250480666) (lf 1794259) (lf 1794259)) (node (lf 1153061708850118846) (lf 8781541999571487998020) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1433739) (lf 1035911484024356888) (lf 1433739) (lf 1433739)) (node (lf 35738356244535) (lf 1116998268757737530) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 81372987981832) (lf 6510321741) (lf 6510321741)) (lf 3326251)) (node (node (lf 86871821664394) (lf 1143997876692353048) (lf 86871821664394) (lf 86871821664394)) (node (lf 918844288368394372) (lf 9150593972437638709312) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13208400242012121219110) (lf 828752500785184780) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359067)) (node (node (lf 88859811120685952419553286) (lf 119853479051304) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 9371954912317672259668) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007715) (lf 747687704002871332) (lf 1007715) (lf 1007715)) (lf 100059182333963))) (node (node (node (lf 13221798021) (lf 1008916277022687304) (lf 13221798021) (lf 13221798021)) (node (lf 864788446912544912) (lf 8043645207327418089526) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 1103490771497566246) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227907)) (node (node (lf 5436219409) (lf 9371765728147973521432) (lf 5436219409) (lf 5436219409)) (node (lf 1144019871287656606) (lf 981901273039798330) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12913288357932668928030) (lf 7010510420318724866056) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3359031)) (node (node (lf 12819095707) (lf 864791188308672552) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 954873078876897352) (lf 15503777987) (lf 15503777987)) (node (lf 1892553) (lf 855768601528352794) (lf 1892553) (lf 1892553)) (lf 3506533)) (node (node (lf 10994466657705893576714) (lf 7822239236948668891180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 9372063002007264231514) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 936838888352776228) (lf 1728691) (lf 1728691)) (lf 136348770959400))) (node (node (node (lf 109961364447364) (lf 1035944471856726100) (lf 109961364447364) (lf 109961364447364)) (node (lf 1396180759362289702) (lf 918834386253217846) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526426865689) (lf 134703329247300) (lf 66526426865689) (lf 66526426865689)) (lf 3244301)) (node (node (lf 12013756563) (lf 9150449835259330035736) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231151800) (lf 139646433263674) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587295) (lf 7231979435594699227144) (lf 17114587295) (lf 17114587295)) (lf 3522881)) (node (node (lf 11208532131) (lf 6711361576) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 9150620998433449492552) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291503) (lf 101166479474730) (lf 69826438291503) (lf 69826438291503)) (lf 3408249)) (node (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 134702523547656) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 891803991590617126) (lf 17114783927) (lf 17114783927)) (lf 900819990360948790)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745237003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 9371900847131911159852) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 134701315686438) (lf 14027399313) (lf 14027399313)) (node (lf 2007229) (lf 114361558040656) (lf 2007229) (lf 2007229))) (node (node (lf 385041) (lf 1117019160754192486) (lf 385041) (lf 385041)) (node (lf 1116998273120780440) (lf 1116992771199893558) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 120410684874907) (lf 134705073340504) (lf 120410684874907) (lf 120410684874907)) (lf 3162407)) (node (node (lf 10268876937) (lf 9371900836136794882072) (lf 10268876937) (lf 10268876937)) (node (lf 55530505183301) (lf 8265096213702441074752) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 855765302456598540) (lf 1859747) (lf 1859747)) (lf 3260753)) (node (node (lf 11074289796) (lf 981896874993221672) (lf 11074289796) (lf 11074289796)) (node (lf 14698537163) (lf 1144026463994675276) (lf 14698537163) (lf 14698537163)) (node (lf 1958065) (lf 828755800259641370) (lf 1958065) (lf 1958065)) (lf 83565568262155))) (node (node (node (lf 2483134469) (lf 1008911876090232843) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605737) (lf 900819985864540214) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 1103486373316771876) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 999907975236354118) (lf 17249067257) (lf 17249067257))) (node (node (lf 1695919) (lf 7379472332187444281368) (lf 1695919) (lf 1695919)) (node (lf 69823216705591) (lf 981894675969933370) (lf 69823216705591) (lf 69823216705591)) (node (lf 761933) (lf 828747002958528520) (lf 761933) (lf 761933)) (lf 3522861)) (node (node (lf 221197) (lf 94561892663336) (lf 221197) (lf 221197)) (node (lf 1630279) (lf 1144019866924908608) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 828753600296828940) (lf 15504007367) (lf 15504007367)) (lf 3539291)) (node (node (lf 126456052375714) (lf 123152013983784) (lf 126456052375714) (lf 126456052375714)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 7305703376888051138596) (lf 811059) (lf 811059)) (lf 105557411561483))) (node (node (node (lf 1122313) (lf 1144024264971190283) (lf 1122313) (lf 1122313)) (node (lf 417811) (lf 9371810780636921724982) (lf 417811) (lf 417811)) (node (lf 1827027) (lf 1103503965637296166) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 11879456905) (lf 954846689523875864) (lf 11879456905) (lf 11879456905)) (node (lf 1581121) (lf 1117009263874179130) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 7231889363602151653384) (lf 123710025195679) (lf 123710025195679)) (lf 3522871)) (node (node (lf 14966841503) (lf 981884780365135912) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 8265123239698251857992) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878251) (lf 936833394821169178) (lf 16040878251) (lf 16040878251)) (lf 3539303)) (node (node (lf 783720904639398026) (lf 9371765739143089799212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 9150621011627589025888) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 792724799788285990) (lf 2023543) (lf 2023543)) (lf 94561892663307))) (node (node (node (lf 352267) (lf 1008926169741606923) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 8043735279319965663286) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 16443179096) (lf 66526426767385) (lf 66526426767385)) (lf 3260687)) (node (node (lf 83572884127876) (lf 8043681219631762702360) (lf 83572884127876) (lf 83572884127876)) (node (lf 1597507) (lf 7527172407557188288576) (lf 1597507) (lf 1597507)) (node (lf 6510338137) (lf 7305793433487435923464) (lf 6510338137) (lf 6510338137)) (lf 3342661)) (node (node (lf 11476983971) (lf 954868679756480552) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 8265096220299510841420) (lf 14027399365) (lf 14027399365)) (node (lf 13503584176538181550126) (lf 104465953882174) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539321)) (node (node (lf 97318390243469) (lf 8265042159511796252716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1103492968507588616) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7305793452179133595690) (lf 2039929) (lf 2039929)) (lf 981884780365135883)))) (node (node (node (node (lf 1597573) (lf 126450682773515) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 9150566939844758159404) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 134703328952388) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 7674737351848366751806) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385055) (lf 83566776352792) (lf 385055) (lf 385055)) (node (lf 34638576050203) (lf 9372062982216054931510) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 693635715602530312) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309863)) (node (node (lf 101165338624136) (lf 9150566928849641881624) (lf 101165338624136) (lf 101165338624136)) (node (lf 97926090784102505085681668) (lf 9371900858127027437632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 936830095749414924) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391829)) (node (node (lf 30239321546787) (lf 1144026463994478632) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921925) (lf 8265123246295321624660) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105521) (lf 882806692369694746) (lf 2105521) (lf 2105521)) (lf 900803493189845003))) (node (node (node (lf 10000343173) (lf 1116998268757737483) (lf 10000343173) (lf 10000343173)) (node (lf 11215908654132681342992) (lf 1008906378532044854) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531274456747122770) (lf 1103496268921569316) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 2105593) (lf 1071971067906162768) (lf 2105593) (lf 2105593))) (node (node (lf 139277) (lf 8264916047727113371672) (lf 139277) (lf 139277)) (node (lf 106115691372703) (lf 1117002666804314170) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 6493992579054663139336) (lf 15101305045) (lf 15101305045)) (lf 3260721)) (node (node (lf 1302559) (lf 954857684640038952) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 8043699260418551283784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 909828289194442764) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 22542605918217) (lf 136347495727144) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 8486511200076538052698) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 936849888569327652) (lf 2007267) (lf 2007267)) (lf 116553870016519))) (node (node (node (lf 79790579942186610048679940) (lf 1117004865827602443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100067571941522) (lf 8265042165009354391606) (lf 100067571941522) (lf 100067571941522)) (node (lf 2023647) (lf 1103489672657010736) (lf 2023647) (lf 2023647)) (lf 3178761)) (node (node (lf 1204243) (lf 1035911484024504344) (lf 1204243) (lf 1204243)) (node (lf 106115691421873) (lf 1035947767908483130) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862863) (lf 7231916385199915925512) (lf 140202833862863) (lf 140202833862863)) (lf 3473723)) (node (node (lf 532497) (lf 1116992771199516712) (lf 532497) (lf 532497)) (node (lf 44535120453641) (lf 9371927884122838220872) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973564586) (lf 101166076821540) (lf 15973564586) (lf 15973564586)) (lf 3342703)) (node (node (lf 59926403964941) (lf 1008900880973905964) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731143) (lf 1144040757645852772) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 909828290939273254) (lf 8523800679) (lf 8523800679)) (lf 1008900880973791243))) (node (node (node (lf 1400971) (lf 1117012562409111563) (lf 1400971) (lf 1400971)) (node (lf 105015642841255) (lf 9150539923744552026166) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 1103503967247908926) (lf 52232909905947) (lf 52232909905947)) (lf 3277083)) (node (node (lf 116558232961156) (lf 9150485864056349065240) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033746499) (lf 900825485301841984) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 7674737322161552801800) (lf 123710025212113) (lf 123710025212113)) (lf 3260743)) (node (node (lf 15235113123) (lf 1035933474257109032) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 9371900864724097204300) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1958063) (lf 104463537471550) (lf 1958063) (lf 1958063)) (lf 3391869)) (node (node (lf 792728653582860428) (lf 9371846803936382615596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 134700107661324) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 25233924184) (lf 7305793455477668479024) (lf 25233924184) (lf 25233924184)) (lf 100062269456395))))) (node (node (node (node (node (lf 90117) (lf 105562444922938) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 134702523580428) (lf 15101206735) (lf 15101206735)) (node (lf 1007725) (lf 891820490707484740) (lf 1007725) (lf 1007725))) (node (node (lf 95117487743109) (lf 1035951068926492768) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653869361651925158) (lf 9150566945342316298294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584816600607743361050) (lf 1103496271203270726) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473693)) (node (node (lf 12282224787) (lf 918817893578801176) (lf 12282224787) (lf 12282224787)) (node (lf 13624729795) (lf 8043699256020504772672) (lf 13624729795) (lf 13624729795)) (node (lf 140752589668560) (lf 1071931485487562760) (lf 140752589668560) (lf 140752589668560)) (lf 3244363)) (node (node (lf 6778331173) (lf 981894675969933352) (lf 6778331173) (lf 6778331173)) (node (lf 12175256455500754599946) (lf 9371927886321861476428) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 108861583982662) (lf 16040911055) (lf 16040911055)) (lf 3539325))) (node (node (node (lf 1597587) (lf 900825487919087680) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 9371954890327439704108) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 16442884184) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388927) (lf 999903577189843006) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1433745) (lf 981868287690604568) (lf 1433745) (lf 1433745)) (node (lf 12953559213) (lf 1008911876090232890) (lf 12953559213) (lf 12953559213)) (node (lf 6241869901) (lf 855765302188163080) (lf 6241869901) (lf 6241869901)) (lf 3195179)) (node (node (lf 6107389979) (lf 9371954879332323426328) (lf 6107389979) (lf 6107389979)) (node (lf 117111478853765) (lf 9371927879724791709760) (lf 117111478853765) (lf 117111478853765)) (node (lf 65428391780391) (lf 693631314334793740) (lf 65428391780391) (lf 65428391780391)) (lf 3178841)) (node (node (lf 56628540203047) (lf 1117009263874179112) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 1008922871475208276) (lf 59928551661581) (lf 59928551661581)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947)) (lf 1116976279800709144))) (node (node (node (lf 13221601413) (lf 981894679258415176) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 7379562420672666271798) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1103478676869480486) (lf 121510330671253) (lf 121510330671253)) (lf 17248821441)) (node (node (lf 5435957257) (lf 819738698957897752) (lf 5435957257) (lf 5435957257)) (node (lf 140200551833759) (lf 112156897542202) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701915) (lf 7674584199774221926408) (lf 69825498701915) (lf 69825498701915)) (lf 3473717)) (node (node (lf 6375596059) (lf 1116987273641295912) (lf 6375596059) (lf 6375596059)) (node (lf 13490512067) (lf 9371864833728054919240) (lf 13490512067) (lf 13490512067)) (node (lf 131407143297191) (lf 747682210471264282) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)) (node (node (lf 1333091880732491784) (lf 7084369473998944649260) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 990904631520952460) (lf 1144034160576069722) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 882795692824231972) (lf 2023603) (lf 2023603)) (lf 6711214091))) (node (node (node (lf 83572548509828) (lf 1008922874092453972) (lf 83572548509828) (lf 83572548509828)) (node (lf 1499191) (lf 7822338321638029361206) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1103503966308384816) (lf 53332287332377) (lf 53332287332377)) (lf 3326217)) (node (node (lf 1269907) (lf 8043645190834743672856) (lf 1269907) (lf 1269907)) (node (lf 141300197695665) (lf 1117015860944044090) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202699612367) (lf 891813890416492552) (lf 140202699612367) (lf 140202699612367)) (lf 3375425)) (node (node (lf 2617548835) (lf 116553870164008) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1035937872303915080) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315497005) (lf 792724803814817830) (lf 7315497005) (lf 7315497005)) (lf 3506547)) (node (node (lf 11068532859376786243596) (lf 7822284272944942678060) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 1103472077786349576) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 855775194571587622) (lf 16712130743) (lf 16712130743)) (lf 100059450884107)))) (node (node (node (node (lf 286731) (lf 116557561364538) (lf 286731) (lf 286731)) (node (lf 3154468903) (lf 954857685714108460) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 1103503963892465676) (lf 15101206733) (lf 15101206733)) (node (lf 2105565) (lf 936857586492899398) (lf 2105565) (lf 2105565))) (node (node (lf 918828891648401546) (lf 136347495727115) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 136902151184537) (lf 9150593966940080570422) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 134704133767248) (lf 122610245066955) (lf 122610245066955)) (lf 3277089)) (node (node (lf 100066162573458) (lf 954846690597830680) (lf 100066162573458) (lf 100066162573458)) (node (lf 8338874188302428700867) (lf 9150503900445091135552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 765693309909024780) (lf 1892579) (lf 1892579)) (lf 3178833)) (node (node (lf 94569074278532) (lf 1117002666804314152) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980291) (lf 9371954907919625748556) (lf 13758980291) (lf 13758980291)) (node (lf 140203773452463) (lf 738675007189975066) (lf 140203773452463) (lf 140203773452463)) (lf 3441023))) (node (node (node (lf 872488965) (lf 954868683447631936) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 9371981911925203976236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728707) (lf 1103473179177041956) (lf 1728707) (lf 1728707)) (node (lf 1153061708849987774) (lf 936856480538820676) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1695883) (lf 1116976278524985368) (lf 1695883) (lf 1695883)) (node (lf 69823350956091) (lf 1144019866924613690) (lf 69823350956091) (lf 69823350956091)) (node (lf 794717) (lf 999880490264281096) (lf 794717) (lf 794717)) (lf 3391789)) (node (node (lf 981871590588432522) (lf 9150620972045170425880) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 954873085387358340) (lf 9371954901322555981888) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13208400238163494748198) (lf 7305649320498383061004) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391835)) (node (node (lf 88859811120685952352403462) (lf 1035947767908483112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 1035944469373681748) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007699) (lf 7453250307880231714852) (lf 1007699) (lf 1007699)) (lf 100064886702120))) (node (node (node (lf 73735) (lf 109960491728968) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 8265006136212335362102) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1103492970520854566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3252619)) (node (node (lf 9731940489) (lf 864774695634288664) (lf 9731940489) (lf 9731940489)) (node (lf 1144019871287591070) (lf 1008922871206674490) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12913288357382577569822) (lf 7231871349203642138632) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3408183)) (node (node (lf 14966579355) (lf 900819985864507432) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 8486457146985404858440) (lf 15503843527) (lf 15503843527)) (node (lf 2040009) (lf 882790199292624922) (lf 2040009) (lf 2040009)) (lf 3539301)) (node (node (lf 10994520702000933650442) (lf 8043600165833586163756) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 1035951066443448416) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 828755801064947750) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 139646432772107))) (node (node (node (lf 109961364504713) (lf 1117009263874179083) (lf 109961364504713) (lf 109961364504713)) (node (lf 105015777091763) (lf 8486421108292781178934) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769417) (lf 134703463465030) (lf 66526963769417) (lf 66526963769417)) (lf 3162383)) (node (node (lf 14161240211) (lf 9371810764144247308312) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231151792) (lf 1117019159478976570) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9371954918371161129118) (lf 7305766411889671651336) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3547567)) (node (node (lf 11476967587) (lf 136347495383080) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 9371981927318366765128) (lf 14027399367) (lf 14027399367)) (node (lf 1648378493358686254) (lf 93468421193770) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3424633)) (node (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1103486371437723656) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 936839987864404006) (lf 2023655) (lf 2023655)) (lf 918834388870463542)))) (node (node (node (node (lf 1138821) (lf 123154631229498) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 134701986775088) (lf 15101206673) (lf 15101206673)) (node (lf 1810621) (lf 7305793463174249873470) (lf 1810621) (lf 1810621))) (node (node (lf 253963) (lf 1144050653250650123) (lf 253963) (lf 253963)) (node (lf 136351858475160) (lf 1144014369366769718) (lf 136351858475160) (lf 136351858475160)) (node (lf 999920078253867210) (lf 134706147213400) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211559)) (node (node (lf 12416393365) (lf 8265123213309972791320) (lf 12416393365) (lf 12416393365)) (node (lf 55531042054213) (lf 954868680830386240) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 882786900220870668) (lf 59930162274341) (lf 59930162274341)) (lf 3293521)) (node (node (lf 94569074278532) (lf 1008918473160097832) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 9150621000632472748108) (lf 14698504387) (lf 14698504387)) (node (lf 17248936145) (lf 765696604954247194) (lf 17248936145) (lf 17248936145)) (lf 774702701744422923))) (node (node (node (lf 4630618117) (lf 1008911878976176192) (lf 4630618117) (lf 4630618117)) (node (lf 91880723694654925561987088) (lf 918834384642457654) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 1103489671851704356) (lf 1744981) (lf 1744981)) (node (lf 2105599) (lf 1071965570348023878) (lf 2105599) (lf 2105599))) (node (node (lf 927837191354318986) (lf 7527046284777389129752) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 69823216705567) (lf 1008916274136809530) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305051) (lf 7010456377123196321800) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 761883) (lf 864785690750451752) (lf 761883) (lf 761883)) (node (lf 56629748359235) (lf 9150620994035402981440) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007335) (lf 828755799320117260) (lf 15504007335) (lf 15504007335)) (lf 3162463)) (node (node (lf 126456052433063) (lf 1035951066443415592) (lf 126456052433063) (lf 126456052433063)) (node (lf 121509793849485) (lf 9371981933915436531796) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 7453277329477995986980) (lf 679987) (lf 679987)) (lf 105562444922920))) (node (node (node (lf 40133852274697) (lf 1144024265844047944) (lf 40133852274697) (lf 40133852274697)) (node (lf 3959873587) (lf 7527172402059630149686) (lf 3959873587) (lf 3959873587)) (node (lf 1728711) (lf 134702523826218) (lf 1728711) (lf 1728711)) (lf 3449251)) (node (node (lf 14026940553) (lf 981868287690752024) (lf 14026940553) (lf 14026940553)) (node (lf 4362592305) (lf 1144030862041055290) (lf 4362592305) (lf 4362592305)) (node (lf 15101321423) (lf 7305676339897124077576) (lf 15101321423) (lf 15101321423)) (lf 3359035)) (node (node (lf 532511) (lf 1008906378532012072) (lf 532511) (lf 532511)) (node (lf 48933166964805) (lf 981894676641169480) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040681643) (lf 84672328171546) (lf 16040681643) (lf 16040681643)) (lf 3244399)) (node (node (lf 1417261) (lf 900814488306401324) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9371981940512506298464) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 855785095410728998) (lf 8523817079) (lf 8523817079)) (lf 94567328596012))) (node (node (node (lf 614411) (lf 1008926172627337306) (lf 614411) (lf 614411)) (node (lf 12819308727) (lf 8265096208204882935862) (lf 12819308727) (lf 12819308727)) (node (lf 12691792317210304249880) (lf 134705074077790) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293455)) (node (node (lf 954846693886673028) (lf 8265042148516679974936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4765294659) (lf 7822320312737077985344) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 7674728314962298044424) (lf 6510338129) (lf 6510338129)) (lf 3162439)) (node (node (lf 12013854883) (lf 981890277923356712) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 954875277900152908) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958119) (lf 107764488765508) (lf 1958119) (lf 1958119)) (lf 3187075)) (node (node (lf 103915728511117) (lf 900814490185564204) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 1103496267042521096) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161176) (lf 882798991359115306) (lf 206716307161176) (lf 206716307161176)) (lf 981884783653765174)))) (node (node (node (node (lf 1204363) (lf 136347495383051) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 9371927868729675431980) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 107762072641604) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529118) (lf 891817185730150462) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 647199) (lf 864774695634141208) (lf 647199) (lf 647199)) (node (lf 11585104751532957909034) (lf 900825483422728250) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 738671711876317192) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326247)) (node (node (lf 1269787) (lf 9371927857734559154200) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 8265123235300205346880) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134568224772871192612) (lf 81373256417292) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424597)) (node (node (lf 30239724216359) (lf 981901273039798312) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 981901273710936148) (lf 44535388921869) (lf 44535388921869)) (node (lf 1712305) (lf 891813891624452122) (lf 1712305) (lf 1712305)) (lf 954846689523597323))) (node (node (node (lf 11074084997) (lf 1116998270033264704) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681310224) (lf 100062269489206) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1531272257522516036) (lf 936838890701586468) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 17249018081)) (node (node (lf 3288473613) (lf 774702705502683160) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117047) (lf 1144024264971190330) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305037) (lf 828752500516749320) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 253979) (lf 981879282806915112) (lf 253979) (lf 253979)) (node (lf 12027736542807803314182) (lf 8265060189303468556360) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 936849886958714892) (lf 16577781927) (lf 16577781927)) (lf 3408225)) (node (node (lf 26940786663433) (lf 139646433263656) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 9150593986731289870426) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 7305766427282834440228) (lf 2007251) (lf 2007251)) (lf 116553870016523))) (node (node (node (lf 79791760533807327459983364) (lf 981901273039798283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 20669939748) (lf 900819987743703094) (lf 20669939748) (lf 20669939748)) (node (lf 2023623) (lf 1103490772168654896) (lf 2023623) (lf 2023623)) (lf 3211529)) (node (node (lf 1220755) (lf 1116976278525132824) (lf 1220755) (lf 1220755)) (node (lf 106115691389105) (lf 1117012562409111610) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862815) (lf 7305703361494888349704) (lf 140202833862815) (lf 140202833862815)) (lf 3506491)) (node (node (lf 794689) (lf 1144014369366392872) (lf 794689) (lf 794689)) (node (lf 48933166964745) (lf 1008916274405441608) (lf 48933166964745) (lf 48933166964745)) (node (lf 15168258218) (lf 882795696850763812) (lf 15168258218) (lf 15168258218)) (lf 3482023)) (node (node (lf 26941055082509) (lf 94564711350316) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1144050653250650212) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 936849888703545382) (lf 8523800631) (lf 8523800631)) (lf 94564711235595))) (node (node (node (lf 1663115) (lf 1117012563684425818) (lf 1663115) (lf 1663115)) (node (lf 12819292339) (lf 9371900852629469298742) (lf 12819292339) (lf 12819292339)) (node (lf 52232909840411) (lf 1103490773510832196) (lf 52232909840411) (lf 52232909840411)) (lf 3293467)) (node (node (lf 116558434312324) (lf 9371846792941266337816) (lf 116558434312324) (lf 116558434312324)) (node (lf 13356277955) (lf 8486403099391829803072) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490641) (lf 891787498916200456) (lf 141302345490641) (lf 141302345490641)) (lf 3293511)) (node (node (lf 8338730055520019054755) (lf 1116998268757737512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 8265123241897275113548) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 891820488291565636) (lf 17114718439) (lf 17114718439)) (lf 3416479)) (node (node (lf 846773498580123788) (lf 7822338316140471222316) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502259728) (lf 1103472078054785036) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058410315284664) (lf 882802289893998640) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 100064887078966))))) (node (node (node (node (node (lf 286725) (lf 109960491499578) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 9371864818334892130348) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 1103490769752735756) (lf 123709085556937) (lf 123709085556937)) (node (lf 893021) (lf 909834889216999492) (lf 893021) (lf 893021))) (node (node (lf 112711552868493) (lf 1117015860944044043) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115288719513) (lf 9371927874227233570870) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610379350219) (lf 134703462678598) (lf 122610379350219) (lf 122610379350219)) (lf 3490077)) (node (node (lf 1302675) (lf 9150503878454858579992) (lf 1302675) (lf 1302675)) (node (lf 14161600707) (lf 8265060184905422045248) (lf 14161600707) (lf 14161600707)) (node (lf 140752589652176) (lf 693635715870965772) (lf 140752589652176) (lf 140752589652176)) (lf 3342667)) (node (node (lf 6778363941) (lf 1008916274136809512) (lf 6778363941) (lf 6778363941)) (node (lf 120410416455883) (lf 1008918473428697164) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 936859783100235850) (lf 16040911023) (lf 16040911023)) (lf 3359103))) (node (node (node (lf 1597603) (lf 918839882200645643) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 1116987273641754668) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 134705073782878) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 7674737355146901635140) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695889) (lf 1008889885857480728) (lf 1695889) (lf 1695889)) (node (lf 12886450348) (lf 105559827677242) (lf 12886450348) (lf 12886450348)) (node (lf 761947) (lf 882786899952435208) (lf 761947) (lf 761947)) (lf 3244331)) (node (node (lf 85232590957989897410068490) (lf 1035911484024848408) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 1008911876358930496) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 6125057699778824273932) (lf 61029808136231) (lf 61029808136231)) (lf 3227993)) (node (node (lf 88858040197222780681601030) (lf 1144030862041055272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 8486511196778003169364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974931) (lf 7305658340891777351716) (lf 974931) (lf 974931)) (lf 94560953106443))) (node (node (node (lf 11074183301) (lf 1008916274136809479) (lf 11074183301) (lf 11074183301)) (node (lf 11879686289) (lf 7527136373262611120182) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364932) (lf 134702523793446) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3187075)) (node (node (lf 401425) (lf 7084369463003828371480) (lf 401425) (lf 401425)) (node (lf 864796144030826654) (lf 1117004865827602490) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451407) (lf 738665111585325064) (lf 69825364451407) (lf 69825364451407)) (lf 3506485)) (node (node (lf 6375858207) (lf 1144008871808172072) (lf 6375858207) (lf 6375858207)) (node (lf 13893181639) (lf 8043735289215570313288) (lf 13893181639) (lf 13893181639)) (node (lf 9076870067985174806694) (lf 792718206745051162) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 1400875) (lf 7379517379178834346028) (lf 1400875) (lf 1400875)) (node (lf 990906280989720716) (lf 9150621008329054142554) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859795) (lf 7674737337554715590692) (lf 1859795) (lf 1859795)) (lf 9328951336))) (node (node (node (lf 900803498022609028) (lf 116554944118795) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11437512784544503578662) (lf 8043699250522946633782) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1103512762401538096) (lf 66526426865737) (lf 66526426865737)) (lf 3178765)) (node (node (lf 1466515) (lf 864774698050256920) (lf 1466515) (lf 1466515)) (node (lf 869299194305118384) (lf 1144037459110920250) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202699612319) (lf 936849886690279432) (lf 140202699612319) (lf 140202699612319)) (lf 3408193)) (node (node (lf 2885984291) (lf 119852807700520) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 1117002666804543560) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 101166211039270) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 97318390292645) (lf 8043645201829859950636) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1103473177297993736) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 7305793449980110340134) (lf 17114783975) (lf 17114783975)) (lf 100064886734902)))) (node (node (node (node (lf 548875) (lf 119852807700491) (lf 548875) (lf 548875)) (node (lf 4228243499) (lf 8486457131592242069548) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 1103512759985618956) (lf 14027432081) (lf 14027432081)) (node (lf 2105533) (lf 108863999901766) (lf 2105533) (lf 2105533))) (node (node (lf 139275) (lf 136348770959460) (lf 139275) (lf 139275)) (node (lf 105565532897432) (lf 9371954895824997842998) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610245066907) (lf 1103503968455868496) (lf 122610245066907) (lf 122610245066907)) (lf 3195173)) (node (node (lf 1253401) (lf 8486457120597125791768) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 9371864829330008408128) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 792714907673296908) (lf 15504007331) (lf 15504007331)) (lf 3211601)) (node (node (lf 11544076450) (lf 1144024264971190312) (lf 11544076450) (lf 11544076450)) (node (lf 14698520779) (lf 1035940071327170636) (lf 14698520779) (lf 14698520779)) (node (lf 2105583) (lf 828753601236353050) (lf 2105583) (lf 2105583)) (lf 3539327))) (node (node (node (lf 2483101701) (lf 981890277923356683) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 9372062976718496792620) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 1103478676735262756) (lf 1728659) (lf 1728659)) (node (lf 1153061708313116862) (lf 1071964470836396100) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1433759) (lf 1143997876691861528) (lf 1433759) (lf 1433759)) (node (lf 69823350956087) (lf 918844280247222330) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 1071938084302340104) (lf 6241820749) (lf 6241820749)) (lf 3440941)) (node (node (lf 119857170497674) (lf 9372062965723380514840) (lf 119857170497674) (lf 119857170497674)) (node (lf 954875284410613892) (lf 1035933474257403968) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012120989734) (lf 7453223273088327909388) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3440987)) (node (node (lf 100067236438178) (lf 1117012562409111592) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912724082829) (lf 1117009263874310228) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 828759099465662500) (lf 1007667) (lf 1007667)) (lf 3892641803))) (node (node (node (lf 319495) (lf 1035937872303685639) (lf 319495) (lf 319495)) (node (lf 450611) (lf 864791190724673590) (lf 450611) (lf 450611)) (node (lf 1098999269653250196) (lf 1103496269055787046) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293443)) (node (node (lf 11879456909) (lf 900803493190123544) (lf 11879456909) (lf 11879456909)) (node (lf 9371810785588483047582) (lf 116554944118842) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321435) (lf 7305658325498614562824) (lf 15101321435) (lf 15101321435)) (lf 3424567)) (node (node (lf 1564831) (lf 918834384642424872) (lf 1564831) (lf 1564831)) (node (lf 1035941177416278210) (lf 9150539933640156676168) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16644882632) (lf 891797398547382298) (lf 16644882632) (lf 16644882632)) (lf 3408231)) (node (node (lf 11745468587) (lf 819749696892747820) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 1117015860944076896) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 828759099599880230) (lf 2040053) (lf 2040053)) (lf 819749693805658123))) (node (node (node (lf 106507) (lf 1144030862041055243) (lf 106507) (lf 106507)) (node (lf 101717107957927) (lf 9150503894947532996662) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287234073) (lf 134703731900490) (lf 53332287234073) (lf 53332287234073)) (lf 3211535)) (node (node (lf 117108257235091) (lf 7527172385566955733016) (lf 117108257235091) (lf 117108257235091)) (node (lf 1153027620231119024) (lf 1144040757645852730) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 12013838499) (lf 139646432919592) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 9372062992111659581512) (lf 114912455614601) (lf 114912455614601)) (node (lf 1648386740299874350) (lf 101166882127920) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3449251)) (node (node (lf 103915460059277) (lf 7822320301741961707564) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 1103489669972656136) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 101166478983210) (lf 16577781943) (lf 16577781943)) (lf 954863182198259723)))) (node (node (node (node (lf 1204357) (lf 6711361547) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 981879283478380588) (lf 7449600047) (lf 7449600047)) (node (lf 8265082710607389065360) (lf 16443179156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140753864720572) (lf 7674728344649111994430) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 385035) (lf 1144050654123114616) (lf 385035) (lf 385035)) (node (lf 1116998273120780440) (lf 9150620988537844842550) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 999920078253867162) (lf 666609719791681544) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227943)) (node (node (lf 12416393353) (lf 981868288362102808) (lf 12416393353) (lf 12416393353)) (node (lf 55530236715013) (lf 8486457142587358347328) (lf 55530236715013) (lf 55530236715013)) (node (lf 1603340847750594628) (lf 891794099475628044) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3342673)) (node (node (lf 11544076420) (lf 112156897542184) (lf 11544076420) (lf 11544076420)) (node (lf 8043708269824413548682) (lf 9371981929517390020684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040730801) (lf 792718202718519322) (lf 16040730801) (lf 16040730801)) (lf 83572212318232))) (node (node (node (lf 4630814725) (lf 105559827677195) (lf 4630814725) (lf 4630814725)) (node (lf 11215908654132681343016) (lf 954863182198292534) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51132995625029) (lf 1103490771363348516) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249067233) (lf 999910174259609674) (lf 17249067233) (lf 17249067233))) (node (node (lf 1187857) (lf 7822194189957278826520) (lf 1187857) (lf 1187857)) (node (lf 69823216672799) (lf 109957874253882) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832853205) (lf 693629115311538184) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 761869) (lf 900814488306286632) (lf 761869) (lf 761869)) (node (lf 56630151028807) (lf 9372062987713613070400) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 855785093665898508) (lf 16040911047) (lf 16040911047)) (lf 3244383)) (node (node (lf 1035927981531652258) (lf 1117015860944044072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121510062301381) (lf 9372062998708729348180) (lf 121510062301381) (lf 121510062301381)) (node (lf 13651140118577370775602) (lf 7674638258362913259556) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 109955994943495))) (node (node (node (lf 40134926016521) (lf 954875276826345483) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282388643) (lf 7822320307239519846454) (lf 12282388643) (lf 12282388643)) (node (lf 16577716423) (lf 134702523875376) (lf 16577716423) (lf 16577716423)) (lf 3547567)) (node (node (lf 14027202705) (lf 1008889885857628184) (lf 14027202705) (lf 14027202705)) (node (lf 175926223028272) (lf 1008926169741606970) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114603743) (lf 765686709349597192) (lf 17114603743) (lf 17114603743)) (lf 3391803)) (node (node (lf 532505) (lf 100062269456424) (lf 532505) (lf 532505)) (node (lf 40136939708425) (lf 8486484168583169130568) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761226) (lf 747687708029403172) (lf 15973761226) (lf 15973761226)) (lf 3285391)) (node (node (lf 26941055131685) (lf 918828887084318764) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 9372063005305799114848) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 882806693175001126) (lf 8121147495) (lf 8121147495)) (lf 864785690750451723))) (node (node (node (lf 1155211) (lf 119853479051275) (lf 1155211) (lf 1155211)) (node (lf 135802505339063) (lf 954863183272247350) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987383320) (lf 1103496270666399806) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326223)) (node (node (lf 116558434312338) (lf 900803495069286424) (lf 116558434312338) (lf 116558434312338)) (node (lf 5033730115) (lf 8043681241621995257920) (lf 5033730115) (lf 5033730115)) (node (lf 6510288977) (lf 882780299661443080) (lf 6510288977) (lf 6510288977)) (lf 3211591)) (node (node (lf 15235080355) (lf 1008911876090232872) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 8486457149184428113996) (lf 13490495625) (lf 13490495625)) (node (lf 2089199) (lf 111063023648842) (lf 2089199) (lf 2089199)) (lf 3219847)) (node (node (lf 103915460010125) (lf 8486403088396713525292) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 134699301928968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 891806190613872682) (lf 25233924214) (lf 25233924214)) (lf 1008906378532012043)))) (node (node (node (node (lf 1335435) (lf 136348770959418) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 1008900881242652716) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 134703463170118) (lf 5704933395) (lf 5704933395)) (node (lf 14093884496544902529086) (lf 909831584239665214) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81605370723245044590002182) (lf 900803493189976088) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104751532957909018) (lf 918839882200645690) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 747678911131074568) (lf 1810525) (lf 1810525)) (lf 3408169)) (node (node (lf 3959676955) (lf 1008889886126374936) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289283) (lf 981890278594658368) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603340847750348836) (lf 999880490532716556) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3473749)) (node (node (lf 56628003282983) (lf 1008922871206674472) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 8486484175180238897236) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248690353) (lf 909828290133966874) (lf 17248690353) (lf 17248690353)) (lf 981868287690473483))) (node (node (node (lf 13221568645) (lf 1144019866924613643) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 1035927976698921014) (lf 11879702701) (lf 11879702701)) (node (lf 1531274456545771588) (lf 134701180977188) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 17249018049)) (node (node (lf 5435957261) (lf 8486276976612030644248) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117039) (lf 954875276826345530) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832804045) (lf 7231862342004387381256) (lf 14832804045) (lf 14832804045)) (lf 3375413)) (node (node (lf 516127) (lf 1008900880973791272) (lf 516127) (lf 516127)) (node (lf 12027736546106405347334) (lf 918844281857867848) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15503777959) (lf 101164465717260) (lf 15503777959) (lf 15503777959)) (lf 3440993)) (node (node (lf 26940786647049) (lf 1117019159478976552) (lf 26940786647049) (lf 26940786647049)) (node (lf 990906280989769924) (lf 9371954915616207143002) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007219) (lf 855774095059959844) (lf 2007219) (lf 2007219)) (lf 116557561364520))) (node (node (node (lf 79791760605864921497911300) (lf 981901276328181844) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2523186) (lf 8486403093894271664182) (lf 2523186) (lf 2523186)) (node (lf 135254830104774) (lf 1103492971191943216) (lf 135254830104774) (lf 135254830104774)) (lf 3227913)) (node (node (lf 10403094675) (lf 1143997876692008984) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744825) (lf 1144034160575987770) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070927) (lf 7453277314084833198088) (lf 14967070927) (lf 14967070927)) (lf 3522875)) (node (node (lf 6510092313) (lf 105557411708968) (lf 6510092313) (lf 6510092313)) (node (lf 48933703852101) (lf 8486511190180933402696) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857051963562) (lf 891802896105521188) (lf 130857051963562) (lf 130857051963562)) (lf 3359091)) (node (node (lf 11068262641749675245580) (lf 1116987273641410604) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 9372063008604333998182) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 101166210547750) (lf 7986798647) (lf 7986798647)) (lf 1116987273641295883))) (node (node (node (lf 1155085) (lf 1144034160575987723) (lf 1155085) (lf 1155085)) (node (lf 12282388647) (lf 8265123229802647207990) (lf 12282388647) (lf 12282388647)) (node (lf 104576584825608357357961290) (lf 1103496271069052996) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375389)) (node (node (lf 1253523) (lf 7822338305145354944536) (lf 1253523) (lf 1253523)) (node (lf 13624713411) (lf 9150485886046581620800) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 8781541966586139164680) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663)) (node (node (lf 1351717) (lf 1144019866924613672) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 981896875664425036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718415) (lf 936856484565352516) (lf 17114718415) (lf 17114718415)) (lf 3441021)) (node (node (lf 846771849111306380) (lf 8043699245025388494892) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912858317001) (lf 738667312957390860) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040507) (lf 891809489148756016) (lf 1040507) (lf 1040507)) (lf 1116992772475125814))))) (node (node (node (node (node (lf 548869) (lf 112159514787898) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 8043735273822407524396) (lf 4228259887) (lf 4228259887)) (node (lf 14027432137) (lf 1103492968776024076) (lf 14027432137) (lf 14027432137)) (node (lf 208915397443676) (lf 936856486981271620) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 774698310208405636) (lf 1117015862219309152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 136902151184567) (lf 1008906378800791606) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350171) (lf 1103503967784779846) (lf 122610379350171) (lf 122610379350171)) (lf 3522845)) (node (node (lf 1499283) (lf 8043735262827291246616) (lf 1499283) (lf 1499283)) (node (lf 15235342531) (lf 918839883811356736) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 738671712144752652) (lf 1859683) (lf 1859683)) (lf 3457357)) (node (node (lf 6778298373) (lf 109957874253864) (lf 6778298373) (lf 6778298373)) (node (lf 13893214411) (lf 8486511192379956658252) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 111060607238218) (lf 17114718415) (lf 17114718415)) (lf 3383707))) (node (node (node (lf 873787397950750852) (lf 954868679756480519) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16040452263) (lf 1144008871808630828) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 134706147524718) (lf 14295916691) (lf 14295916691)) (node (lf 1153061708850118878) (lf 891820484265033796) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1302667) (lf 83569594925080) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 1035933474257109050) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 891794099207192584) (lf 6510321749) (lf 6510321749)) (lf 3309867)) (node (node (lf 120407194820755) (lf 1116976278525476888) (lf 120407194820755) (lf 120407194820755)) (node (lf 954875284611965122) (lf 8486511185782886891584) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 13208400242012121219142) (lf 6272631652368769122316) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277145)) (node (node (lf 88859811084653856798556166) (lf 1008926169741606952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114897932) (lf 9150593983432754987092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974899) (lf 7453232293481722200100) (lf 974899) (lf 974899)) (lf 94567328481320))) (node (node (node (lf 13221666949) (lf 1008916274136809483) (lf 13221666949) (lf 13221666949)) (node (lf 12953460881) (lf 7822284278442500816950) (lf 12953460881) (lf 12953460881)) (node (lf 1098999269653364884) (lf 1103486373450989606) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195139)) (node (node (lf 663569) (lf 9150404799263056248856) (lf 663569) (lf 663569)) (node (lf 1144019871287656622) (lf 1144026463994478650) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12913153249393756454942) (lf 828753600028393480) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522869)) (node (node (lf 1302683) (lf 100059450884136) (lf 1302683) (lf 1302683)) (node (lf 15503794375) (lf 8265096218100487585864) (lf 15503794375) (lf 15503794375)) (node (lf 2040039) (lf 101165405732890) (lf 2040039) (lf 2040039)) (lf 3457381)) (node (node (lf 90067113590792198824411146) (lf 7527091331768779194412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 9371981937213971415130) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 891802892078989348) (lf 1859763) (lf 1859763)) (lf 126453166161960))) (node (node (node (lf 109960827576452) (lf 116557561495636) (lf 109960827576452) (lf 109960827576452)) (node (lf 1396180759832092722) (lf 8265060179407863906358) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 48933972287513) (lf 134702926594110) (lf 48933972287513) (lf 48933972287513)) (lf 3195149)) (node (node (lf 1728659) (lf 8486367048604578218008) (lf 1728659) (lf 1728659)) (node (lf 9445602264933595545776) (lf 136347495727162) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587343) (lf 101164197281800) (lf 17114587343) (lf 17114587343)) (lf 3440961)) (node (node (lf 2886000675) (lf 123151745237032) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 1144024264971419720) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291535) (lf 891803995617148966) (lf 69826438291535) (lf 69826438291535)) (lf 3375481)) (node (node (lf 103915728511147) (lf 864785693166534700) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 1103478674856214536) (lf 14966972619) (lf 14966972619)) (node (lf 2089207) (lf 882796792335859750) (lf 2089207) (lf 2089207)) (lf 864791193341919286)))) (node (node (node (node (lf 548899) (lf 123151745236999) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 15101206729) (lf 134701181468708) (lf 15101206729) (lf 15101206729)) (node (lf 2007261) (lf 936859785516154954) (lf 2007261) (lf 2007261))) (node (node (lf 139271) (lf 139646433263627) (lf 139271) (lf 139271)) (node (lf 136352328261814) (lf 1035927976699265078) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 1103512764549021776) (lf 122610245001371) (lf 122610245001371)) (lf 3227941)) (node (node (lf 5972893705) (lf 9150539907251877609496) (lf 5972893705) (lf 5972893705)) (node (lf 46734412161093) (lf 8043735284817523802176) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 101165003014156) (lf 1859779) (lf 1859779)) (lf 3244369)) (node (node (lf 94569074278532) (lf 954875276826345512) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198019) (lf 1117004865827799116) (lf 13893198019) (lf 13893198019)) (node (lf 1958097) (lf 747682206444732442) (lf 1958097) (lf 1958097)) (lf 83565568262151))) (node (node (node (lf 4630585349) (lf 981890281211904064) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622121) (lf 864791188308705334) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569923) (lf 134702523777060) (lf 14698569923) (lf 14698569923)) (node (lf 1148553160883421374) (lf 936857580050448454) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1695903) (lf 774702702684110872) (lf 1695903) (lf 1695903)) (node (lf 69823350956063) (lf 954873077803057210) (lf 69823350956063) (lf 69823350956063)) (node (lf 761941) (lf 6051225685288554807304) (lf 761941) (lf 761941)) (lf 3457325)) (node (node (lf 981871590588432522) (lf 819749693805658152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 954875284611965060) (lf 1116998268758032448) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040911075) (lf 8781388846397831544844) (lf 16040911075) (lf 16040911075)) (lf 3490139)) (node (node (lf 126455515504802) (lf 1144034160575987752) (lf 126455515504802) (lf 126455515504802)) (node (lf 121509793849541) (lf 1144030862041186388) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 7231916400593078714404) (lf 811091) (lf 811091)) (lf 9328607272))) (node (node (node (lf 581639) (lf 1117002668079775816) (lf 581639) (lf 581639)) (node (lf 483379) (lf 9150449851752004452406) (lf 483379) (lf 483379)) (node (lf 14967005383) (lf 134701315194918) (lf 14967005383) (lf 14967005383)) (lf 3318163)) (node (node (lf 14026940557) (lf 918817891968040984) (lf 14026940557) (lf 14026940557)) (node (lf 1144019320927797406) (lf 1035944469373550650) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862875) (lf 747672310840082440) (lf 140202833862875) (lf 140202833862875)) (lf 3473719)) (node (node (lf 1826975) (lf 954863182198259752) (lf 1826975) (lf 1826975)) (node (lf 1646665) (lf 9371900862525073948744) (lf 1646665) (lf 1646665)) (node (lf 16040878283) (lf 909811797056897050) (lf 16040878283) (lf 16040878283)) (lf 3457383)) (node (node (lf 11611234467) (lf 9150404810258172526636) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 1144037459110953056) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 7305703377987562766374) (lf 2007253) (lf 2007253)) (lf 819749699509993516))) (node (node (node (lf 221195) (lf 1144030862913814612) (lf 221195) (lf 221195)) (node (lf 12416639155) (lf 9371864823832450269238) (lf 12416639155) (lf 12416639155)) (node (lf 66526963769369) (lf 134704134553680) (lf 66526963769369) (lf 66526963769369)) (lf 3244303)) (node (node (lf 117108257235077) (lf 7822320290746845429784) (lf 117108257235077) (lf 117108257235077)) (node (lf 1153027620096901296) (lf 1144050653250650170) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 53332690018385) (lf 855758701897170952) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)) (node (node (lf 15235063971) (lf 900825483422728232) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 8043735291414593568844) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538181550126) (lf 96766956077104) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785)) (node (node (lf 103915728511141) (lf 8043681230626878980140) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1103490769484300296) (lf 16040845519) (lf 16040845519)) (node (lf 2023607) (lf 855777393594843178) (lf 2023607) (lf 2023607)) (lf 954863185889493046)))) (node (node (node (node (lf 1335429) (lf 9328951354) (lf 1335429) (lf 1335429)) (node (lf 11879702699) (lf 8486484153190006341676) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 134702926299198) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 882809986475393086) (lf 2089087) (lf 2089087))) (node (node (lf 647179) (lf 774702701744554008) (lf 647179) (lf 647179)) (node (lf 136352328261784) (lf 9371981917422762115126) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253801626) (lf 5682227753418909384712) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260711)) (node (node (lf 101715094446217) (lf 8486484142194890063896) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042086981) (lf 9150539929242110165056) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603340847750594596) (lf 909808497985142796) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3375445)) (node (node (lf 1368103) (lf 1117004865827602472) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 2105553) (lf 855785094605422618) (lf 2105553) (lf 2105553)) (lf 900803493189844999))) (node (node (node (lf 9463472261) (lf 1035933476740448320) (lf 9463472261) (lf 9463472261)) (node (lf 11215841098488869093392) (lf 981884780365168694) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200349672429731908) (lf 1103492970386636836) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17249067201) (lf 1071967769371279434) (lf 17249067201) (lf 17249067201))) (node (node (lf 1140957193) (lf 8043555118842196099096) (lf 1140957193) (lf 1140957193)) (node (lf 96111964126363120197550110) (lf 1035937872303685690) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853197) (lf 6125057697579801018376) (lf 14832853197) (lf 14832853197)) (lf 3244337)) (node (node (lf 156136825372684) (lf 918828887084204072) (lf 156136825372684) (lf 156136825372684)) (node (lf 12027628456416746422278) (lf 7822338331533634011208) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040911015) (lf 882806691430170636) (lf 16040911015) (lf 16040911015)) (lf 3277151)) (node (node (lf 26940786663461) (lf 1144037459110920232) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 1008926170010091610) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 792723700276658212) (lf 2023669) (lf 2023669)) (lf 109955994943499))) (node (node (node (lf 40134926082057) (lf 1008918473160097803) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388627) (lf 8043681236124437119030) (lf 12282388627) (lf 12282388627)) (node (lf 1827015) (lf 1103486374122078256) (lf 1827015) (lf 1827015)) (lf 3383707)) (node (node (lf 936845489248239752) (lf 83569595072536) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115691421881) (lf 119853479051322) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321375) (lf 828759097586614280) (lf 15101321375) (lf 15101321375)) (lf 3440955)) (node (node (lf 794649) (lf 1035927976698888232) (lf 794649) (lf 794649)) (node (lf 48933703852103) (lf 9150566955237920948296) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761194) (lf 792723704303190052) (lf 15973761194) (lf 15973761194)) (lf 3309935)) (node (node (lf 59926403964965) (lf 981879282807029804) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989319) (lf 1117019159478976612) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 891813892429758502) (lf 8121147447) (lf 8121147447)) (lf 981879286095626284))) (node (node (node (lf 1269899) (lf 119856096378970) (lf 1269899) (lf 1269899)) (node (lf 12416639143) (lf 8486457137089800208438) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 134702925807678) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 954846693886673028) (lf 8486403077401597247512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5570601027) (lf 8265042170506912530496) (lf 5570601027) (lf 5570601027)) (node (lf 12986944728738600517712) (lf 8781532959386884407304) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227975)) (node (node (lf 12013887651) (lf 105559827677224) (lf 12013887651) (lf 12013887651)) (node (lf 14027399305) (lf 9150539935839179931724) (lf 14027399305) (lf 14027399305)) (node (lf 1958095) (lf 12349243480) (lf 1958095) (lf 1958095)) (lf 3375485)) (node (node (lf 846773498580123812) (lf 9150485875051465343020) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396576851988690042896) (lf 1103512759717183496) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161176) (lf 855780692129726512) (lf 206716307161176) (lf 206716307161176)) (lf 1008906381418037302)))) (node (node (node (node (lf 1597579) (lf 139646432919563) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 8486511174787770613804) (lf 11745452199) (lf 11745452199)) (node (lf 6107586579) (lf 134703731605578) (lf 6107586579) (lf 6107586579)) (node (lf 14093884496544902398014) (lf 936853182003937342) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187979) (lf 918817891967893528) (lf 1187979) (lf 1187979)) (node (lf 11585104751532957843482) (lf 954868679756480570) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321755) (lf 792714907404861448) (lf 6510321755) (lf 6510321755)) (lf 3457321)) (node (node (lf 3959644179) (lf 8486511163792654336024) (lf 3959644179) (lf 3959644179)) (node (lf 117111747322053) (lf 8486484164185122619456) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1071938084570775564) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 56628540153895) (lf 116554944118824) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710733) (lf 9150566961834990714964) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753461969072) (lf 101165405241370) (lf 140753461969072) (lf 140753461969072)) (lf 1008889888743620632))) (node (node (node (lf 10000375941) (lf 1144019867797536832) (lf 10000375941) (lf 10000375941)) (node (lf 12953460911) (lf 1116992771199549494) (lf 12953460911) (lf 12953460911)) (node (lf 1531274456747122756) (lf 1103503965503078436) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 2105569)) (node (node (lf 139273) (lf 9150359763266782461976) (lf 139273) (lf 139273)) (node (lf 140200686117023) (lf 981896874993221690) (lf 140200686117023) (lf 140200686117023)) (node (lf 1008927827197329612) (lf 7305649318299359805448) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3391797)) (node (node (lf 778271) (lf 94564711235624) (lf 778271) (lf 778271)) (node (lf 12027736546106338197510) (lf 8486421118188385828936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526599) (lf 7305793435686459179020) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 1333091880732508196) (lf 1144050653250650152) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 936861435992506508) (lf 1035947767908565082) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 7305793448880598712356) (lf 2023651) (lf 2023651)) (lf 119852807553035))) (node (node (node (lf 79791760605869320014209030) (lf 1008922871206674439) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 20669939748) (lf 9150485880549023481910) (lf 20669939748) (lf 20669939748)) (node (lf 53332287332425) (lf 1103496269726875696) (lf 53332287332425) (lf 53332287332425)) (lf 3260681)) (node (node (lf 12013707411) (lf 7379562404179991855128) (lf 12013707411) (lf 12013707411)) (node (lf 141300197744817) (lf 123152013983802) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587355) (lf 792708307113869320) (lf 17114587355) (lf 17114587355)) (lf 3277119)) (node (node (lf 10625756967207314849808) (lf 109955995090984) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 44535120437257) (lf 9150593976835685220424) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 90169886310436) (lf 7315693645) (lf 7315693645)) (lf 3391859)) (node (node (lf 11068532859376786292772) (lf 7379562415175108132908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448519) (lf 1103458883646619656) (lf 14027448519) (lf 14027448519)) (node (lf 17114800375) (lf 999900283486847014) (lf 17114800375) (lf 17114800375)) (lf 1116987274916986924))) (node (node (node (lf 5167751181) (lf 1144034161448697946) (lf 5167751181) (lf 5167751181)) (node (lf 12819292327) (lf 981884781036519478) (lf 12819292327) (lf 12819292327)) (node (lf 104576584825608357357961242) (lf 134703328460868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391773)) (node (node (lf 1302681) (lf 8043699234030272217112) (lf 1302681) (lf 1302681)) (node (lf 14161584323) (lf 9371846814931498893376) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095056) (lf 936823495189987336) (lf 123709958095056) (lf 123709958095056)) (lf 3162443)) (node (node (lf 3020234789) (lf 918844280247222312) (lf 3020234789) (lf 3020234789)) (node (lf 12175202411205714526218) (lf 8486484170782192386124) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718383) (lf 107762072354884) (lf 17114718383) (lf 17114718383)) (lf 3473789)) (node (node (lf 846773498580074636) (lf 8265060173910305767468) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 1103473177566429196) (lf 14027448525) (lf 14027448525)) (node (lf 1007707) (lf 936853188446388286) (lf 1007707) (lf 1007707)) (lf 1144014370239397942))))))
set_option maxRecDepth 524288 in
private def p30424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156a78cc207018a0b4c1194efb806e3c62351cefb0d453e462758f4188521262176c6330c590b96176860d05c91c1637087048def00e437b469980223d0434c4f8f82d2089c7c6c537035d19c60b48190813b027433887550e6e131a78dcf1b0395395e01e8e569f1700ec0334f8987c2167a7c3c54900cd3e16338809c9e33045478c4f8386de019a7c0c0d507be02ca7bfc0d507c202ca37bc11100c519be04e866f0eca1bdc7b04f639dd21962335c09d1ec619aa327c04b00e6193c7b24e7d809639f27bec2f9070506a60d4809c9db3082c76c4f7b8dea1c063ba87009ef301e410b80b29eef012c04e866b0ee6196402e800503293dd612280b29ee70274335866f0ee61d9432c86f700b6001c19b46f38de61dcc38583fa9ee308640594f6f86be0fd27b6c05f1e273c4c0af4f6b84c60b3a7b4c02b010119ce04e86730adf1ce43ab856e9cfb06ec73e4f658792012c17c8f649ecf012c7b2c359067139f673e8ed89eb73d6c04e4f638ee61c2c1fb4f6180960d6419e4f5f881a02ca7aec0cf03fd3d6e337865d00b919d633a809c9eb318642654e5f89e6397a325c04b0c953d5e335809c9eab074c11b4195832a069a73ece7d04751d7e3bd875f0b693d4e15589469ea3012c0dc802d00b13d3e32e86b69e9b0b4c11d4ef189e60fea0d4cef103511b7e3aa86de9dcb004404e8ee50c8d1a9e39c86a69e9705ac0fd46fd8dc21bf27a4c0411e8f07ac7a2c16b031519b6336809c9cbf02741fd8e5f0cd53bbe0b48eee8cd3197433441c78532071a3b7c071038d1a7e34f876e9daf1dec76b4ee185560b5234fc75b0d3e06fa36ac77b0da91afe3b4877b0d7e1b8a0f8c075019a07c47704f438ed20b227a0c7390c993cfe10c81ac9e7b17d479dc6070ed21dec3bc4f398d863cde3ad869e9e4b01dc7924f33849e3ccc12e4f359e120972799c6c70dd61dc41644f3184323b42395c77b0e551dae3b6876a9e5f19cc04e4f2d881e141238cc77b0e311b8e127825c8da70b5437186d29e57102c2cf4f29849e096a793c149059d3c9606e812c9e47094c158829c8f0b1e1c3c28eba9d87093c7614f2187de13aa328c0cb0ca13c7e0a6827302153c461278f109e3b072478dc09d1dca1a8a350c7730d413c6606580629e2f034c1bb806a9e2b059c29281aa8d2b1d9434a4f138d1219763b2865c9e23096c752829c9e1f1e1c3694f0d815e0b3a785c25b1e133ae42fa4f078d463bec11b4ed78d7e096a333c7750ccd3b3e76b82369c9f16d43038e4f0eb9187e767861e9dff3b3c75d46578cae1e147554edd8a2e16d476e87409def1a4c779c7750d453bc677b86948d23013477f465180ea3bc2327c6fd013a194433a46458d221a64322864f0cb21bec7794f058cde0272325c09d0cd619bc322864b0cb21bdc779cef300b93c0e3b286f69e031a6439c86fa9dff059c0d34efd8076399a77dc7750d693be603d83dd01653bde3b2866e9deb027433982390d77193c35d4ef3800e0ce2778c037010d3b5602c809d1daa1962777c22504e206b233cc7550cf13bb61b283289dbf3b7c3484eeb8ee61a42774c7730de53b9e04e866f0c961bdc19b4677813a19dc772c7750cd93b8e05082489dc301040434edf8ee6196276ec7870eb93b6e3278698832b1a6404e864f0ce506360c68017032904be03b812e9db3059c0d2412f81c604ba76bc09d0d663b563b9866a9da7028405182ce9da305a40d645f78ba617dc30e4373807a0dca767c7850cae1dde3bb86069d9b01dc0974e458ba63912765c3eb09f90b262e985f4858f0b2405682c69d9302bc1654ec789423a82762c6330af618a2368c5cf063e12f422246558caa1b42761c29d0da6195c3b385f49d4b3a943694ec18b9e17ea75fc17302ea172a2fbc5f70f093af62ea85f29d77174c7554e939d261b4a75cc7691d6f1dec35f46538ed6194c37382d48bef195c3b385f69d6b08b416a4eb38bc6173431e82870bf53ac62e985f69d5f05b401346e38cae1b8a756c5db0c3d1b263c386c89d5717f430f4ea98bae17d2753c7851d4b1e1c35e46c184ba05be303816f0d813a8e126825c9d43106421c4e9f849a067c13247618ec216d274ec40d0b3d1c6e3b6871a9d37177c3144e99808a063a74bc72f0e7e1b6a74ac7170e531e1c3944e938f0e1d9a748c6530d9a099a747c47f0b6a1cb43b687609d1b1a04745c76d0d813a26123823f01653a1e11081d09d0b12dc1c683bc8e7b13dc3b5876d0e793a0e2ed82ad04c93a0615189d489f70c0c27d4e7f81e200840c84e7d8d221dcc3594e7b8c6e39e615186149cef17ac1a64e7587ca39ce1a685310a72172a738c0ab004d39be28e8e6d8c0e1d140b7c76d0ef905b60b6816f0b9539ae25d83c08e671dcc3994e6989760f12733c37700cd39962e685df0bf5398e06880669cc30dd40334e5f8ee61c2a27dc07b07ca0e5227cc4fb09f2185272ac07b05fa395272ec3df06ca396e17d834c86e7034c1b980669cb30f842754e5781a60dcc0324e5587520f741ca4e538c0e0b543bc877b0dc9394623e86070e52393e3c387769c9b05c40e84e4b8bea145c3b487438ef61d0a724c4bb0c29391e24f847e9c8b17d430e87671c871e1c3c2412b81d604aa720c46b0bf138fe2eb85f69c7b109421380269c77180412982a9053506d60b8821f0369) (ReplayFast.packedGroup 6 0x42562ec861ca127085c0f2816b03a142463c28766a11f0e6c1cc8d12a11b403419b508b851a17ea844c3ed0c4d421e02280f6a10b086c162508380f20884059508181d23b3426f82c68c8f191c32d507f8092064283ec049004d41ee26a82c6a0f30904151808503f51a8e10182330d461dba83bc20302ca07540e45075816202940d7801700cd419e1f29066a03312c403f83a7203204da839ce8b0dcd408625c9020a0e3142428b4edd8a123b72837c63d0c2941b625c861481f712e422240f581f6005407a506b88461b42834c4230889419e181834ca0cb1a1c09b50218a0a14041778fc905d1206681086d7208a2062197c25f0b62146a193c32700320cba831c6390c29418612686c704b5417e38f877ca0bb12d42118446a0b716c428a50598e321d0c28a85af086d415e211844a853f0aac14f505588421122796c63f1e59414e260861aa0a309341568266a09f1084223504d81ba04a2825c38d200541262888026a08f1b5c822ce8b0dc5410e2d9825c8e7712dc1c6849289ef1cec27b50418496097281fc4c3090140f6396903b8e3610e281cc221059540de3b485f2a06b190430a50338ed610e42d285f2a06310a424a502180de01c48104f75847a3dd2817d01d0b3d406e250901aa05b15fc059502b8bce408a814cf0f0cf9409e3978480a04b181c2d085f2854318043bb824f1e1e0a82811c5750c51408640c901f849e0a8279dcf3b0be540761f084130165406e20c84829e4f088479350198e0e1a0a005c04d0df63c0c76d8f050016069a80bc4b7093140560218088a0270ce47b1805ca023142c2aa500f805e0d5419c900d9ec6016a805d00b1bfa0d846fc500b86aa0d6c6fd5009806e0222803c4dd0852124a246c14701c604a2095c48d0255140e2f3862889ff140c30584fe9cc3034401e8e60a00b044c0855003885212cc2668492a00304640854fff817a00cc1d080809e0f07547834f99805a01722a0c5111f3114fe29f85410b953ff62f486269ff7135427e4305860e0c142e54ff98dfa0cda78dc071041a0a6478d4ff789760ef27fac3df06993fce21084449fe3058c7a88edf03493fbe32082e89fdb0d9c1a64feb879a1bfa7f4c16f04bd3f9e0a680b29fcb0b8430a4fe38bce18d426a862a9fc30d8c02d8fdf8cc61c541fd4fdd829e042a7edc5870c4d3f6608a8f1f002a018a7ebc14d04360b6c13982c49fab15d42ac4fd3893e1d72335c3cf0cd53f46284851a9f9f02c420a4fcd82a20b127e5c4bd0c2916762ce86149f93086c0a88f7e9f8f142c2ad4fc588421b427e1c4f507e93f0617983369f7f15dc0594fbd85fe0caa7ddc24f05353ee67948ea50535399e0698e669f6f12f42234fb5804a06427d9c3df08293ec62cb86149f5f033c1dc808885bb0b7430a4fad804a0ca27d5c6ff0cea196437e805d000e0cda7d4cf2f0e7215b27cfcf9f05893e9e0b681929f4b197402e4fa387da396a7d0c2c7058a179c7cfc2290c4d3df62f386269edf036c0854f6d85f60d9c1954f698e160fd27b3c62504520b327acce6d0a353d5e16882c49e470bec1954f078406059478381c885ff0c0417f85ca9e2b050c37f4e658c623992788c6350bce13543134f018d921af277fc03900c53bc606d8ec3822603c2756c0cf010d39fe78083389cfb012c7b64195809a06520d4c04d0351187e2fe861e9ceb175c761464f87a2193a723c2051cf9191602786449c8b0c0c73a41c780e2071a3c3c0c31edd1e0e1e68ef08f0301cc7be477f87b63d623bdc04f1e291de62fe8efe8eeb17f47224773808a39fa3b6c3cb1ecd1d960368f688ec31804788475b8c023c8a2fbc5fd0bed1d662fe8eac80bb012c02e40598096016202dc04b00b5017e025805e890317fc240447d8bfe11f20d2c04d034902060368080839301c40e4412580de049219dc04f06750ce6027833886ff01cc1bf4337809e0cda19fc04f067d0cf6027833c835701340d541a7809a069a1bec07306f90e060398380839701c40e5438380e60e0a30dc5fd0c350a6e300829a890717fc241447f8bfe11fa3abc5ff1c8d0a8630082a0853f180414f429d8c020a7230ec5fd0c3918862fe86208eab1db43b046cd8eda1b323a2c76d0e891cfe3bd87788d571dec355467f8ef619fa324c7650c911c963b287248d1f1d9434746ff8ee63d5a375c7730dfd1ba637586e88dbb1bac36e46c78dd61b1a358c6eb0d611a1e37586868e5f1cfc397471f8e7e1c7a384c73f0e111a1639f86848e9f1d6c3a747078eb61c1a3a3c75b0e8d19363c3864c8dc31b843ac47158dc21c52378c6e10de11ce639c87568e6f1d5439b47278eaa1c9a345c7550d15191e3ba86468ddf1dd4377468d8eea1a32303c7830c0d1df63c086068ef31de430347638efe181a3aec77d0c0d16d63b185b48c9b1d742da40118c9a0042324c6490021191e32380109db3013476c4f9d819600dc0314ec18bc23b02743c0791d0d0e5603d839483a301e40e84e4d80f23932223c5cf088d022603a8088810f01d4043408b80ea022a226c5cf089911262e78448888b173c222444b8b9e112a2fdc5cd0bf504ae03b812a825301dc094412d80ee04b2731c03b1cc53bf60698efc9f3718d430a4f6d89ea0d8c7b64f998a1e009a357c75b0d5d3e5e169820704753d360dd8f4c9f2b0a8c0fb4f938b72)) (q (ReplayFast.packedGroup 6 0x430e30090b0a17f1b1c37150af8c0e1b1c8574405880a14122dac5b5216b1c7c21b50af830a3ca2819c5650c3940ae39f8ea18ed217e2748cd470262343a6f6c5d71e79365e12e8d918d8e1dc42f94d339d160972690c07500f207ea44ac51710871d1c361483f8972413a41dc7391e5d20de0988d0690674194303480782de3ca23fec8430ed11f160bf81850f891fce03d807508160f023f5c4a708c21df43ae871f20651f7e2318ea08f9f10e43e4c25d0a5f1b1c390449b80ea01e40fe418b8152029c03a801b00f2042c0c587cf0a5e1fcc40382cf09361fac7eb828b0f9221ec091876102fa05fc0fc87de8fd71fcc05480a703161f3c2978807059e18dc24d85e7217a1ff443d8253094a048c14e86db0e5e1fac2d285dd08fe2244260857b0c4d1fae0c5852f0f9e029c3f990bd0ffa094c0548807059e126c3f5887a905f00ac02c48218c6e18aa3f9c52f10651f9e26087588f6718e43e9452f8f9e062c00d80a7021602a400e82a71a661fcc091882f107e179c7f18821107617343188e9b0c561f4c2288113035a09642e5852f112a1ecc0ad87e68f670aa43d9819f106d225603b8d4290771ff4154883a905f1f3c0c5882f0c7a18dc690482f8316029c00d810b0f9e0a9c41787fd056240ac44a4d49854634d603a801300f200740c881fc9a67006c053810b1b22126c305883f105e34863fe82b1112920be14587d28fe721ec3f98d3305521f4c145882e8fdf1d8c3a385148f9f1f3c3f782a700f601e46908d350b22156269ac6130c160baa690c18b0fde217441fc83f0ffe0aac3f3483f85520ac441f487f802600740c8449b80f601dc21484df093521be300873e8fdf1f3c05480a710661fbc167885d80f601e47ea47ef8036029c08587ef0c26182c08982e8900f006c053880690873adc7944833814e02a4162801b100f042c03a87ef022634d403b8d968fd342d46a447cf814e36440c580a90f9e413c3f487f304a620cc40382a7059e210c42e87fb8bae1fea421c6370fad201e6c887f3209e1fbc158887f1fc621744038079053235aa3f7c075216a1fba419c18b0fe6175c12980a9014e01d4162882f0552099c85a829d10571b5436547e9814e1f3c827818b015201dc3f482c510561f9c09188431fc61ffc1558d48905720cc43782a90562430c415486f82461fbe03b8d488fd3029c3e7904f031602a469086430a021f5c26082cf0fd2048c3f7880690a73a443c547ef80ee048c3f7886f056235223f7c123094a1064232847f0e621b743ad8f2d10a51fa63f78123100e119479687e89a531fdc1334d218f9e413c0c5881d108734a4419c123100d20762eb82531e69201e03b8d528ff7099c2f987f78caa1dc23f5c123053a3a4436b47cf814e006c6c8818b021602a408987cf054e0b3c16286370fae20744198421088a201c3008ded0fee1294091846b049e0a743f486dd063e181c3f5855f0ff520ce00d801301f120766f687f28faf135428047cf8036029c08581131b22062c30080130f9e20cc3f990af04a60a8c3eb80f9084211146f682b1103a097443f86c71fc621cc255846b0c0e210c2b18561063e2df2419c18b024642fc419801b014e042c088811303160434009801d04b203e42108d20a1873f8c41f4d218156007c03b881d1a4232c41a7835b1ce6366a3e7c7cf10661852860c4a50d8142fe30084a52163093c36050af8036029c0858113215e1fca419c01b0026173c07c47cf8f9e20ca857d0af105d20ce00d80a70216044c85890af0c8218fc41950b18c7e1fda6cec4c308fd34ce1548d329b2301ec03b8f408f9f01ec03b80a70036004c07c84210932111408581110226062c086881d08d61f3c3f990af1bda34ce41782b10c6e21fa3e7c24f0c0201d403c849f0f9e37b412e86c70c0e348414c81311a65348603d807500f201dc6ce8d211b2232c41cf80b903b240ee015805b0cd21d923e7c24f0c0201d403c87e902460c7c3f587fb0abe1df43ae86851d1604dc12f807f02fa07f43e74ded8bae094c12e8f0104cd217642e846110e534a63f784610fed20ae410846110560aa43f7482190660aa43fb481d80f201dc6cf8ded053238023e9c5e10bf5062e41090b10c82062a0c9c7550f15062e0538821216202a40c582cf03261f4c40bc2a304860bba405d03b0eb9064e40581931025202e78884d509fe14042ca861305dd064e85e881d0326201e03a8077100b367c0988d3c8327205c0e98075002600742358461100a202c21086d1100e01fc0c981851a5136262ba859e8f5f1d0c39f85a90a2d062e41090b10f5e01d4009801d00ee0ba415187d3031605fc69481311b1142f62f090bb8c7a17ea410c01b014e042c05490bb103a0a2c1628821100542ee3f290b98bae42de1268f34a16b04c468850b38abe3cf2410c7e50f5e42cc410824d00ea01e42ed82670d961b3475b86e704b60b540be817f045a07e43e950b190061f9405380a9058a42be03a90b1215e34d60988d34a1670ab4410c8211fc6056c40950b180ee365c857c15b05520ab44098fe3104142b610f8171035d42ae10c90a0a153267c4c783111301429e3bb8f0f053542960bb81790b95428e03882031e5d42860b481ae9fdb0bec7f6509f87aa0be4292833ea13b149419e509b80e60f4c37f509989de132284bc1490251) (ReplayFast.packedGroup 6 0x17ca915c46b08de23d2914c5a51d55489e2f385caa44b0a8c83751cf8c62473a911c123203d4886011801901ed487e20480b2a43b173431d8614a4370a5c61752198bb60ab430e52179eea167a90ac6370c4d484e2f5845ca42317ac2a2520f8bc21172906cea51f75482e15582c91d263eea904c5e50a8947868f0878aa40f3a8c753861ca40b051c09751c98be61da475b87192391480e2d98438a40344b42fc51d98bfa47628a8c73f0eba1da474591510be947fe38f843ca3fb417c21e51fb9d1609828fcc6bd04b547de16491f5830647ce89d8768a3e3106486651efa08610f28f6c4c322b147ae745872ca0c7173483151e980320642837c5cd20dd479e80f8ea51e5147963698fbaa12342442f951e385562b9a75cc24d1d7238fa8f0c76b0591477e1219184a3bb1d748edce8b1d45476639f8f42a3af0aac3b051d588be11845b251d382ae23928e8c43f0a5e09828e7c5df0c5547360b58190a38b13d48e251cb856239d28e4d0430871471e2fe85d31e7547162798c90a31b0a3c63843a789620e9a800c14f20013c6e0a08f1a9cfb030c73e4e758c0239d2886c0c3231943de061910ca13301b487b50198ac64062840c3cd21313f960a890808c9f030c3274e478182391a018c0311fc91f7e25087dea1e3050c8784707896e1c1a86ec5cf21b942761ec909ca07f127c81f41c7841a071a3c1c0c70f053e5e0628f96a3470f541c1477f828a1dfa3bdc20f0ef505ce0b991a29e8b01247a2437d87920df28e1c14b2285205e3208816a1770a2c85d51c1855a1d627b3c1511ecd46fe06780889fb303447ec51bd81a23e0a3b2c0b70ec946ae31b91aaa2fb14cc8be51bb8c761f4a8dcc63321bd43b601b90eca36f0a2c85e412b829604aa7d7c03f1f5d3a6e3188e9a9c9b087c72648518a922142322c5250c8946d60378071203d36ce1f78cdd844602ca660ccdd198206ec6d94cdd836e06e466e4e8d9d1a09728d9c5fd0bfe21f28d8c6010ec546be0c281e0a35b133427e51ab857643e28d4c1810ac241c28d3c21903654236010801503213dce7b98003001a42328d2c0db002a008c19591390651468e13681b0a34305a40d8519f801a0cda809c0cf01153c660ea8f188c8b404c322519d87de054431284eaa00f059c803519b8bce10a426f845ca333137c8185197808a03e247fd195094212b447f5195894a241a8c9c0d509fd464618b831312fd463e5d88317172546361b184f507f5462e0b1821103494026065900881e700e406d811101e53d160f28f44a313108c24a5187829641328c2c6410b3d0df617a839906f945ae29a90fe8923034c1bb806481d703ac2488ecca1eb052413980e31e4e3b3421490f50bce11726d2cda5037645aa7fec2cb1ffa0b128c1c0e31e3d4606287838b0aa945fe00c80f0a00b036c1379004a2fb16fc2dc85c51d7e08640d740bd86ba0e8401980bd07960bcc88386f51e061bbc387831908c60fd28bdcf03066d45e601e837500c945de2af8514a1c3175428490e10be9440e2929102a2eb12f422544378942106421b510982c64422851c6330c4d1dbe3b786a7214545ce3198614a2e31c041bf516f855645628b6c3b91f6145ae0dc8db09fcb076c04042e385c63f928b4c1630349459e36382609c07459c67183611c05459e1ad835319c13ae675c825c9c230d64708516586c6382a8b1c525220945860b38194a2bf15840c2915d84c2456e421851c8d23082c3484ff183723fc28acd0910591455e1a98cdaa21306dc8845155884203ea6c8cd910dc5454e25e8ff2a2a3169c12e514f8ed2453675b8ea2a297074c16882a4a29335340988d14a28f346c0988d52a28b1b0c79b81c0a287123c7665141854640d289fc5090a2944f689e81b9037a37ac2cd8dd0a27b36a46e481bb0b3636da89dceb704c144e625e904ea26f0d5470351358ba6186a899c38d0aa944c61558ebaa25f0be41be512d9dae1da2895c1831e5144a635f85f8a24f32540988c98a24b06142b0851ca24744846715013801e001480950c58ac24312890c35906be380a807c6591dd20cda6e7c2f3201d36966d281bd1b9d447e0db81b919bd4476421825aa2373d3c11b5119855a1d6416a86e90f19445e75b825ca22b079412451138a5e1b8a6d6c1bb037236b2888c195221f003c19f510d8cbe1be41ac910b866e001c02d5109840a0652322c645034d441e1798353066d44160b191038426069a7d2cfa50e1d440601b80cb00c939c6738834ca1ff0fb41a650fd8c663f6a87dc2fd072943e62f48628a1ef082405d8f04a1eb137c76650f39d7e06b2878c47b024943be24784faa00f082c0d54385896e0e1480350ed8196019a874d0e90d3543ae0e486a921d31b842b5483b907615aa873c54f0b951f5e31a87d6a1cb1414796840b0651438e0d7801d016543863b487430a293a3e25285ff04a6048c74750df8af6179431350dd8842436e2f785caa1a7157c86950d98c8639e286bc03900d10cbe189832f087616bc2d9851b10860972197c71d0e421d1c363832ea1ab16c412f47cf8b4a169c3e748218bd20aec41050d386221452383c38d07850e9e2b1807f0ec61c1c1d350d18bde1172867ce8b0e8a416c12e50cd893e130c23e50cb80f601e47e350c9854e3b162f28ec4a18f163c2ac50c5830214723f9c4bb0fe5))) (q (q (ReplayFast.packedGroup 6 0x1a2726c5571c9a15121e1c07500f60f0a9c9c07700f612629c8c2750b954b5e20c843c91870aac46152d1a5a24b5a213c423084e3b3299bd33716694e3e0f2859ea71b11bc5b8538b898214029c4c4cd20614e1e1278e36a70b075416a5383899a14029c0c5ff0c022b729bfc5730aad4dc60ea8fba9c6b01ec9b84e1d9c3a38d271bc2ab0539387671b86191c3902a604f80a904910a0e1418101052d4df69a990db8852436a9bdcf91092d4dd60589374a6f3085c0e852f381424bca9bbc23103853b8e0568ee2a6eb02941245373828e038c085537185fa009a9afd35f15661194565535f88c24d7a9b7c4c122b14db64ce819f17494dae12181fea6d30c241ca52d1a5a211ac97a53678daa1d7c23c829ca6cb08940d7536385a636529a7c3eb069941462ed9050a66f2bbc1548a989e0349747809050a5eb295452c846114bd34a62e98d291d613d4e2f693530b9539c699b92f49b5b0aac5184cd785f639c24bec95b12da0aa44be4949a69e3d4c4a44cbb99ae32ec6d68da2a6c305fc0df535f88d62aba9aec17f1e512b4658b82ab15a14d6e05180a105954d662ad857903a14d5e4f8846113d94d4e12a9352a6ab27dc510845f141d4d26057834c99af4d2466b535384ae009a9a8c3e108294d3e15682b112b94d3611381aea6974d2c477846f168d4d2e234846111e54bd655482b1149d4b7627a8dfea59f4b7496792f5174d4d260de81b7198d4d0e2f7842d04ae172a9a0c4c126554b6e9a1934125b54d1e7948ad2a5af4b5c53c534588c228d2969d2d315fa2c5c22f8b28a5a74b4c232846115ed4d0e5b68bb508be2f529a0c46508c22d8299fc2a911b9335e6e68dad19ad4cf612c82fe9ee7013c7b9533b808e03da99cca9f0562291a99bc2ad055628fa99acb2109862ca23c5c6cd0f154cce06f80e10b95483679482ab24194cc6127824d14714cbe3fe82c89e37059c78d532d936a067c5e8532ba3c244d2994c91b08ce2d62952c18525494c9e993846508d222c2993c9ed08e222d2992c41909424ba2991d15b04b54c867ee845ca5870614961531f9232128c48242cd81460284166531d830a28a298dc4c123814c6610d82cca62f13548dc5273830a49ca7fdc6351ff54ba6974877683c71ac40f1462d89b218b232bc4c10cad4c5632082eaa23b447428b5313863a112a988c5b308fd4c3e2b0930ea123174c848530f830a459a986c0491f4d4c2e1bd847c83bf08b40ef53098e524b82983c6330c514c162738626a1f318cc87c476f84061dba981c52f087949fe0c2927ea56b060c95a520388c61d74360871b24054c068e08ea724b94aae955861ea5ff061496381e0a43f0a242fd46b18d621d2a1a0c19f0a510c2e1a0830a87fb0ff490f52fd82fe261a97dc28d0fa54be601f80f6a5ef09343e452f588da2d32979c0af08294bc62f28628a5df15941538e9aa5db10ac91352eb88560d0c18552e98e5211fa3efc4c1054e473a3e4c7c90fbd4b9e23491c8a5cb130431552e3898246e239ec73d0be54b8620c8756a04b4094363825b0b5a169c79d4d9d8832367296ed2dd259d4b7e230846508d223ca96ec46308ce2d7a96dcba908d62d3a96ccba908de244296bca8b08be297a969d2d316214b5611882d4a5a711ac57952d194e6119452c52cf924223e422f890e952f174c2eb85d5152d388627884f51c41388e70f84f31c4540963b89024a59b174c6cb52cb82fe096a964c17d1e154b1e8fd86aca58b05fc92e52678c62499a907c421241d40ae81585a10b5a365a961d275059144762d3911ca58347cc2fc5265830a158493252bd8ac24af2948c56125214afe0c2818312794af60c290608a1b17b428685caa57706140c18942a57312ac2528bbaa56f4adc58284a316354ade24f84a916054ad60c2893aa5673a2c12f4e8d849a3a3409b52b1896a108c222905d255f0bf4956c04706514aae3ae85a71a654aa62e985d517294a9e0bf89b0a54b225413052a3896212ac5c452a1895612c45c2529f895612c45c5529d896a108c024804508954a6e5d18a092352267294cc18525094a5e25284ab1731194e32985f4a52b158439f5293830a060c4995291830a39ba947c1ad0a894a36024832aa5170c5c82c528988c22d42943c56122cd35866aa8d610a4a357292cc4af24b1495e2579256a4d712ec935528582fe267a941c40f09fd4a063e4843ea4ff060c4a2527d802e3cfa93dc6c30e8e41c293cc24d0bba193293bc2a71d6949d63b48eb704b616c47255273830624e2938c84304c144b68968e3ea4df17f4303526d81ea303a935c40b09f949a62f5834708b9499e2ef8626a4cb142444a925ca4c7177479e526187e215942cf525f830a4976126825aa4b706142fe9167a2ce181a92cd2471445495e9238bcea2ef0c5c8bb52558eba1d148bb5061a0c2181a929c5bb0929494625784ab09622dc2927c041011149360c1897aa4971d243a586c70e3e491412f5249845a07da923c461239149162d9843ca45b17542fa50b78baa42da3e7c7cf2459490e08d9030a4830f741f4859ea47f060c83850b38bfa174c859523d8d8a1b1c38f86070b5610f291dc55f21c1417e82f843ea3931f3c8e452399cda145a896c24d225948de2f585caa46b1b8c12e824d147548ce0ad8155123948c67e2854ca45f16640ff522da3e6) (ReplayFast.packedGroup 6 0x52d601f80f8a7b30e649ec54b181b652c2a59c59b18dd46362e6918ca963090c07e88c58b9a23127f0c0c31fc152be0c189b4a95b17341478be8a95742b485581fca953173414b8be8a94f173c08680f5118b0a5c60a456d841e15b2243c14b090e04ba461c8c31189529606783b926a1528ea5294a2a07b106481e847c94730aac1568a38a94b055c0aa8974a9472294a50c15b1135527e275937b016503a60748128a05b034c8164dad855a36b2a4eca7b15a60aa458c549ba52625daa4cc5fd0c022aeaa4bc6e3156527ae2af89eaa92b00f4033549381a201aa9f5c3af090a4faaa48c017004a0caa922d2450d81523e25784b116e9523609191d6a46f108491b548b849e1f229bdc0ab014e01ec03b937a9dcb3a5c2414837906e350208fcf032789047608e811f1dc9522603d80790ab5521e28f833ea90b1bf4a065145a28a097aa41d1f305910966012802304b1520625584af15954fbe011842f202e4fbc249547f89562c42a3ec605117151ee25284af159151e625284ab15a951de25584a5163551d60fe80cd011151ce26f8f7ca8e342b48be8556a8df12ac39f46698cd21d92a36c4c10e7551ae1c38554a8d31d0c76bced70b621462a33c55f2239317e06180c118bd519661c859b1859518e22b8378a8c30aac4b1545f8bae3c2492e4fb580923ed419552a7a57e4a9c50e545983061d8294cd2990b9e516449c52998b9e4a62a2ec03b032205ac0c6861121da398c0fd545b9dd21c8aa2cc18314153d8e7b193c49d7f158475f545782a2420aa2acee90dd9514e1db9014a8a314243f7544f86ce31a2a26c0c3274550ee00f943aa897135c280544989ce43f2a23c4130a0951162e685cf26aa0614a21cbad23aa2f32a1fc465287d51065ad91d5169150fe2358ba2a87b00f4791543b8c1e173c009807b07820cb2a1cc32717d950de2858556a86b060c9975361897a41ba1a0c5dd06813ce679c9360a867142c2c08556a4930aa471d82d5038a4922a18c4af0d81394e3008e529f73093c7dc542f844a43ca82cd017206f461c2494ebf830a44722a2d059206d09e62e585451d7e09e2a16ccc306b637127d6c0171f5909e6112827903595056a0a904e8f3f2474452854712421e7c45cc18322391e7e48e879f0ac2157c45c89010a161604a0793bf0c6646e4762838702a2420c7ba8e9ca857160493354298bce13a431547f78562175c9d587f70591509e1f783e7202150962149368a757067c9d553fda7ee06f49fe52c38ba61584961542385760b92a10c5cf096a18527e4d2671f923a6aa0fc4c3226950762598ecca837184c0fd541993b6060c4984ec38842413c7618444a82f20fc25c9415808e1112a09c2b104a60a6a9bfc50b26fd504635b823681c3037407084949fef102c7fb540f8ae64042322c3d90c89503609e80c70ce94a5e2ee819f252d502e257873e9a87350c68454098262352a6a1c1311a85501e0c1817f13994fde01693f6a80b00b402d54038d161ae2a00c35b1b614ffe99980f09d87036c0238ec2a7f742940e853f987ce123c87d53eb87ce43ea6bbc1711f1932c6658883e996711dc7664cb18972190c65993eb02624fe4280918727f60b5c22b8d771961366e8528e869aef04c46bb835b1b354ff67a78232a7f712e42e78fb127e54fe69f993f90b360b92299c5330b954fe641f8cb327f2011c1a7832900463b0a9fcc40b27e54fde0de8058996720fc0238cb3021a3bc606d80f09967190c25c80b9107e140402384ed086632cc9fa865f0e4e3bc42398d769967190c25c80b927d604c441f85010b9e461c30a82d109da10cc65a8cb3027a057c344872508e532ce65982d719614fd6015805aa7e7190c25c8504a7db00549f653f184a60a729f7c14b02514aae2fe92aa8d4705940ea86a2a7db008c194533d804a008c99e53eb8c8612e41b985049cb318ec2824e23829e3962710ce211c454fa60b8821f03594f9e01c80f6a7cb2f2c5d5846117ad0036006800f03294f8e9f18b2b02ae23aa9f1c15b02aa248a7e1c3571f854f860268268a7bf0e3480b53dd844e06ca6bbc1311aee461c6cf5275896a466288ed2750b46447293ad2750be94f6e25791c8a237030488d805ca7b30f241fb419383263aaa9ebc3e707294f4e9e988b908c222d29eaca0f1442118c45f53d388de11a450453d195be0ac45434577a48215dc2aa42b985720b929e7c56523bd4f3625891d8a62b0a8c12193149e03176c78048538bb6214c3ac4f5b80963d6a9e5c53d1fd94f261eb9106a78f01e410f80b2a78b0f4417c833682f307440bc8554a787038c8e153c1819e0f741d6808900320e529dfc5750aad462625a9188a5cb0a9c97253bd818201729ddc4a7248d4ee68a68788a59b093c96653b79d4e1b8a9dac2a927594ece254873ea7630f640b18e7ea75f0dec2aa53ad849e0a729d5c25304c94ea608d875aa74f12f422253a58c02093c32646478c8e017294bc2530552099234cc1630d32462a87bc3cb21ed02ee2579296806302ec018538989664e229c0c5fd270141a625a9068a43f178c31d921ea043190c8104e7f8a4a39fc88153a386be00bc02d53a18d2e197c02c8005034d4e7e251875ca73b12e43eb502d807201922c5c5e50b1618a22bec57d20594e6e26c90fca7330afc15e80b2a72f130c3ac5395807a)) (q (ReplayFast.packedGroup 6 0x344c0b481af035a17b413e810320f907e66858d071a1a07e40ea8930a9d7028405681ad002e03fc03154b3814202b4a5986a9035a005c96ad2d500c553a606294cea96702b464a94e9214252caa74cc95009604e428f85370a7a347c68a83d9029a051c0a78d111a0a347410a861900de02fc33946f98e6e1be2a73c10f1a35539628f8f60a9c7086485594b3836652cc68354e187920bd41bf54df87961c3c7819106a9bb07e40ea81bd1269536e13f8d10a9b3080c0ea8236a9af035468c83cb079a53569e98d14a9a704340854f57840607547ab93fc9cbf0f3472f54d186d63462a67c59b1a194cde01d8d07036e4cdc68654cd8b363462a65c36f25bd41d61b7853d20ea0d32a61c01300f6027c68b806706ee34641b794b11a2952f606880b2a97304f410386fea96f04a4682420d80e2083478254b38372343c13b8d08a0fb0bfc83e54b18dc2031c08f94a78e1e1d9468d54858b22347a6bbc201040608141048d0b1a1235dc68f546187de0fa468e8d1700e604fc7828f030dc24f12a06cd0d037a032410490ad046e0754685527d85b6343a882c3cf1a3d43ae7b88f791a123f646855039818601723a9c0c907f51b861ab8d1a8d6b43d468481690ea63c0c2b6851f03621aa613b8d0e8adb0d64157c3d9067908e6101807120ee07543548ef30dc21ad4336856d055e08e21d7d27d00cd0c267688d068357083c87540918aa6347c68e83db042e09240f280911a0e34240b182130ad61d4c34a9105035606e41318c951a1e04541464091a15a166c68c853d012103ae1388d0e8123085c85685731a3e0f3c28f824903ce0c245fc8d150b32185424480eb015e0e541cb83af1a260bcc1a883390df63c0c39c870f0ad602441fb40eba15a170468a804f0ae6347c1e7851f207203ac6888d05042a01bc2b586e1281940e67bc9039284e43f28b0c07122c150be0db81bb1a0e325477ed0f51dfa346287ac52507b2032468d876506ae43d438753d98192084c0dd93d586b219129e9c4571a394d2e8c18d0ea68b04ec9e18d04a217373c68750f59e060cf2806cd0f1fcb04547b3cc951cff0d6c68d4dcf827604fc09e8d051a3a34449b9810d022a115c64a8d1b1a2a0d6c6e78f030cba442a6e7c45108b22fe435b8dcf285e34226e7c45721ea342c68a9373022a325468d835b021a373c68f8f6705a20b6c68681bb0475373e3bd909d000e40323bdc3d90a4a059c0388213009a2fe473f8339037606e437d8f030dfa34346838edb0cc61dec13180bf1e0a4d140868dcf00b6344c014813b027e04f46828d1d1a2201dc071845908a20b6c0b68fe505fe009a9a2d373267f04ec6824fd9a66e0dbc7ec8d14a66f034496fd2d500d53f667308d1301a201c4109804d0a4a0f641798d0f1fb20454688806b069e0ddc19c94851a314b5608a8d0ea59f149417983d9067d478e82393aca09b0d9c8b54f89a5aa41cc9654e2ba09a111a67fc633016615f47c490fc99eb33fc67a83591c5533fe1a8835519fd458e967934b25be11c42358908a07722ec481c56312053ffe2b0855f14093e962af88b29ea351844d24edfa3c62cba6c2ca9316620aa45744c8f91d629341588aa491d70ab41558a3a9193232446145438a864f72464d33f11d5230e46188c8991b39c499b4c7d9ce231f41558a39055a4d1263ed33908c231d652582b1154531b658c8b2b08c22cd2626c3cd1fc130a69e993d4984f116c2e54c1f8c6650a2606cc0d1b0a0e7468c4c0d87420e6468b4c0981863e949ec48c58dee3052346c8c504861a34601d4a9020252b2462c24504861bdc462811518291d961e584f506ae0fea346d4b904861a346018bf9022652f2346c76501861a34a5b802d181a016c32d866703a640ec7ff8397073630a41218c090226303434681d30eca030c81d839b072e52dc016805b0cb6199c7ff86591dd618440be81fd0b9e306460f83270aa6309c1b38549183a52ac60881b922c530a62e78c6918da0bf41968047182930262e78c08981b090c2e694a6981303d446247658b9a090c3b2810d052e52ca3b2c68d0c2252dc0be81fd2962173c0e9876501f2011ca6180b720764fd432c8c09212e166c0988c28981302dc036804b0b3631d463e813d026230a42a991c3191e323410a8bff87b61bfa3b2c59b18411a36a5b85cd03a60d3c2cd85910a9a147c5ff8c09191e1a34626853d19060d6c645468d816e0d3c01685cf0372058c88286931dd6199c34686590eca06247a883970622043419380f518312ffe2e6834f0a9a1644a5b824301860d8c1ac8bff181a3b7c086829718e13b7e2e6854d1ea2313c29e8c84981b0d8c1af834f0b9e074c32d86670eca0e5c1938c7e97ff147ca5e8c0d180a043429e8bff03723d4476f9104a993012419654c7816e40ea63ecc7d073a3222a62d37f0a99530e2cd8c08a97b173414b8c02a96f52f40f294b6a97b52f4a5c8bfb298602dc121921b021a074c81d83970b9e0e6c1d08c3718660bf41968047181d486e2e6921aa98752e45fd80b700da18440fe804b0c1e17342e78245045a074c1a7854d0b361644a328c4106be0d641e78c33186a0c9c29e8397078230ac3b283e5042619947bc81390dfd52fe17a94bea98345c41fb54bf87324f648b8d1710e1952f61169464a977011c07c54b983d252de2dc85910aad) (ReplayFast.packedGroup 6 0x3a1c01182811a3a0f6c2658c950a7e34541c0851f06de0d321c0c04d018a3cbc35d91611a1608841c0453f818a14948848efd1a0d132e0d6804d01c634140378e871e0a3c0c7978edb09963454292910f2205132e0d680e31a0a01bc74381410162039c072802317f20f8c1a78e7287c73ddc7ad851f005e53c2140d4d5009a03140d6814101c634140378e871e5e1aec76d828107033e5c68842818442342c0b391031f1906b6071933e82830f8c68f94d501c6341409d828107c6347c00d80a7070202cc05a81ad1a1201340378e871e5e1ce40a08570850314fc68a838101c634140378e870046147c1a68457069e3fb41b5836f1a3634746898d190cde32520a0c0e31a0a04ec0378e870036029c1c080b3016a06b4684804d0cea1c5429f8d150046185c0a0851f069a115c1a7836b1a3a1e0c68c4141835a34240718d0500de3a1c00d80a7070202cc05a82810282132c688453f87c6347c140801b014e0e0405980b5035a34240718d0500de3a1c29283d90276002c88843e3814e050468883e3020e0b3a265cf6b03510f8e00d80a7070202cc05a81411a2206b4684804d01c6341403780e701ca3a1c5fc86170c4618942e58d1d0286153c68b83d308f63e1439b84ca8503006c0538381016602d40a08d11035a342402680e31a0a01bc07380e51d0e008c5fc82811a2a39cc1a7836706d60dbc6898d19192a346c01781bb1a1e343413982db059a04ec13f866f0cb2347437f862522090a060a08d11035a3424140853f1a3d0a0607180e501ce0e0400d80a701662fe40d68d090d7202d40a08d11009a34140378e870502172c33c86251a3a050c33a870507c6153c68b4679814e0b3c1398d0e8503188c14082ce8a7f50bc6878fd71a190e061c080c729d234621c0c3c70282344474383811a1e0ff61398dce87030f1c0d68d09009a038c682806f1d0e3cbc33a87390e0a0ff468f838107ca14fa1c0c0e31a0a01bc74383c7035a342402686750e0a0ff468b8d1f078e01bc743804d0cea1c147978739070211ec68e83eb0a7f3454292856a87030f1c011801507060e0417c82f5072e3454689836706510ff61e383ed07de0fa468a8d1d1a2e0f8e23d878082830ff40a083e301c634140d68d0901ca039c35c804d17f211642e585510efd05061fe83e301c634140378e87028206b4684804d01ca039c35c86750e0a14fc33c80d917f234746138d1708f643c414c8d0b0aa2172c1c182f908b63452613cd05009a154c3bfcf1b1a151ae65fc86b91a3a0f5c1e98d151a2e1be62a78c268d732fe422b8d150d720f4468b46b98a9e11642e5453f87fa0f8c0718d05028206b4684804d00de039c0728e8700463e1429f8d1d0d720f2c7c646b98046039407383fd01c634140a0806f1d0e06b4684804d07c63e1400d80a7078e02cc29f8d1d0d7234647bf80d31a1a3d3464a453f97f20f341eb8d150a7e534487f43e38036029c05a80c701660f8c68c43fd81c634140d68d090036029c68f83fd016a031c0598d1907be0f841ee8d151a3a345c23d909f0df21dfa1fecd1f01c634140a081ad1a1201340378e8729ee53547c28f050e6e3c0c07e83fd1a2a4b3c84e8d13069e4e547b343fd81c634140a080230036029c22b8d1d1a3618643bf908108ee11ec68c8d171fea0ff427d54f78bd6039c0728bf90a16172aa6ac3db07b253527c6c4571a2906b635481ac8a672fe42f58532835b00840d64e879d0e080401081ad1d0e3e3468f821529b53e36743820100423e32743cd09040a3434053801b040253dc1088d110166082c68582131a3e00845fc8e870aa209049a182c4a9ef34241028d0d0422344410080a729ee49f416554f78426161c68f54f58c4e16fc2aa54f3813205146e782731a2131361f294f1189a32529a5c143028a34146888c4d021a4d2a626c02f09de3132337c04b09de0f3406386ff0e161e1c337839709f611dc04e517182ea05c42ab4c0d879e0fc468b8c0d0cde0bd48b854ed827e397a7c0c3cf07b20f5468c8d151a2e01ec7c054e5879e085478254e3827a3442855c1bb27793bbe387878297ff0fd41cb84c709f519be06383f11a2e30341e483f4898f11dc2634339867234242cd942f1a190ce617983d906a6147c19c8f03009e166c68680c1037a08246838eef04ee34449f48dcf041a342a13fc0bf021e016a0a3c35907b2051c0a28d1104fe147c337427f86b20f6413f866f818e346c27794ec84ff1494684827f234d051e1ac80c707b2013c10780710dfe19640a3866f0a4a34248558d07005a538c02e466f80e2083c1ec804f018e19ba0a3c04f018e19d437e94e4814f2ffc64a80a7069e051c68c80a11a3652541ae8d1297ff029c0a38d1906c6346a053c0a717fd040e38a8782814f051c68c80c70206029c684804d027208440a78e5f1a3953c67f68d12a9df00bc6894fc186a23f02a76c6f30679051e0a38c9506ee028496f54eb822a01aa0a3c14717ff05346884147a99e02fc0a38d0500de053c68e80a71a1206ec0538d090422013409c858f1f2e347c5ff86b2a967163c68f410380de051c68240a7814e325435494ea814f539c05380bf0096053c68e814d1a2252cc09c80ad00b2198432e86bb0d5206b49f481691a16341c78c820d1a1a0f6c1e68d1f0b2a3462053c0ad014e2fe4016802f1a0e)))) (q (q (q (ReplayFast.packedGroup 6 0x521468685710122342c10594cf1a32031c2998c950096058c0488d0b02ce343c68685710136538c10d82db0b22092468f81d3035506b60488d0b041614cc64a8d0f299e34640638d0d001a15c402583c707d60fb468e8d1f29e6058e038883a812314cc64a81631a1e06e468394cf1a32031c686800d0096029c7bc80911e8a0fac1f283ed05b6344c68e8d171a3e34441af8073042604f472f4163a99e34640638d0d001a15c40538d0f041a3de40d683c707d60f941f68d071a3a345c68f816300e6084ca798194841b343ca678d19018e343400685710a66325402580a71a1601c410586910d2a3b6c171820d01660f1c1f58f2f29e63472106c07b041a1f1a171cd0b00e2031c2998c950096087410d8d1f1a22538ca72420d8a6214d42ae41ada99e3464686800d0a6632540538f791e8a0f946898d17028f00bc1af8c08801b166c0068d150ae214cc64a80a71a32031c1ac83cb028e345c7b28f030e1e06b468580791ee234242c883f71a3e423c10986791e8a06e468341ad9a2a15c42998c951a32051c68b8f650df63b6c1e580c7035a342410590070c9e07be131910a835b07140a3800d014e45f40d6855c828f0034053807b1ee2342468a8e890a6632542c88d1f1a32084c33c81b91a0e16645fc81470c2a07bc0c641478a66325410986790372341c0488d0b028e3474687835927d6344c179877a8123085c88a400d9a2a15c42998c9517f20b8c309820d0cea16442cd8d1f1a321a4c684917d295615bc29d86a11a2e0f9c68e81471a16024400685ca8d4314cc64a80c71eca3c0ca53469383a60f1c2998c95042619e40dc8d0703ca342c0b381aa8cf314cc64a80c727a919d6121820c8adf4fa479881fc841b15c42c88d1f0a6632542cd8d1906b2031c9ba83c70096018c053856f1a1206346838d0f05b6344413b813d27d2534c68594050cba08322b7c533192a0d641e382131a1e0b6c688813d0c9e345c1f38d1d0f0618642b7871285c72fe433a82e326e919d60e98571078e2fe42c88d1f0b3218540f381ef1a16341c0b281aa85c70b8c687462386b240e22b8d4cd0c46164468f85711a12149468a851f0cea419c68b83d50a66325405380c70cf2085c7bc824907d6079468e8d07037200b468d867b86c613bc7ef90388cf3164468f85711a12149468a851f0cea419c2ac467787aa0d7ca5f46758ae234242c88d1f0426029c1b58d190cea3de422b8d0b1a3a01c433746238ae2342428f80a70b22166c11f8d1f1a32084c2928d150c460d3c1b38d1b1a2619d4059807b09ea303233ac3eb07ca347468b80730cdd188e06380a71f0214cc64a804b0c46419c1f58d171a3a01cc93e8d110c3205147d4466f86ce344c68d834f0a6632549a5866e8cdb3d8c02e46238166007c1a645718a3e0cfa29fc2091e0914ce2998d1906ee034c96f45338a6604fc68e84571a2a52c49a28d168a67029c2998d0d01a2530c2b886230a7e347c68e83e721d515c668b94b10ae2345229fc4c10a6634347308d130a7e0fc4336836f237a0c0c68d84ff20ea0d744c293371a1119b61e685331a1a3984689853f018e34541a882f30de60cda311c3e9043a52f22b8c5331a1a0344a65453380c6029c5fc85331a2a343c1b7811529d6042c03480a508a609bc00c8e728a6714cc689803d06ea343c08a80688a7f13d468d453385e60d441e58d77018e013c03180a7066e3c0c782806f296d132e68a8d09040a013c06383c721ea518468f41719a3e0fa468b83ef1a3a1b8417c8073009e031c1e381711a16080c09f8ee687030514a6d433f8d52469a19ac0a32142341c33086bb066a344413b81b51e32342a19ac0a32142341c05a80a704e206d47ab8d0a850300b413f40d9837608140628063014e197434a805f01b20434131810a84db346c10480c506b609b4684942f0c8909b613b91a083f30dac8338ff503970c1c2aa41c786b60d8468a8e5d1a2506b6113853721c503ae17d904c81cf159411280e71a1603ac68a81418a7a45c40d740e787aa42b4774851f0a7a039c68a40eb844a0be477486a107aa03ac83b8d07290e4282075c3d505f23ba4686948701d6469a092c13f213500361368d0e8017002c006833e81cf0be419f40d9837642ac00281a480c73a1c06c8bf901c603940738d0500de05040d682811a3e08741148223044e34346888d0b1a12031414c804d00c6345422b8d1d0df2345c87883d30ced018e0a082811a3e089c68482231a16059c00a80a3043a343426580e31a0a08a46888299035a036401081f900c6049433d86a7038e074c0c74063802a050405182811a3e089c684821d1a1a132c1118d0b0396343c0b38e87034e018c64a804d018a06b40718d0500de11dc1c0865b0cda0f441e583351a2e34648558e5529dd0e060a082811a3e08a407182231a0a34446858299044e0e02031c11500c5132e0dd92d51929072e0a082811a3e089c68480e31a0a08a468882231a160a640b38e8703961a4a140c4cb02820a0468682191a1201340718d05042e342c0d6806f1d0e53543368fd9017e3252265c0e31a0a05041408d0d0436344410b8d0b053208641c0cd0902ce3a1c0e5cef303950a061408d091a1e0394073802104ee14cc0d842818282028c00a8281037650bc64a8f831a290a0606281ad028202c40718d0500de) (ReplayFast.packedGroup 6 0x3c774800d0016035468c8533192a0d6484e948480bb003c774800d0016035468c80a30a6632545fc833f0a3e43cc2298d1529ae3d82007cd1b001a14cc64a800b001e342419f85eb0cb2035468c80b5013e018c5fc8363021e0a049d18d071a263cc40b4827d20f9003e3918659001a002c06a8d19016a14cc64a800f0372341c6878d1b06c6043c27a827f274611cc0148d1308663d146858f6d041634541e58f7307fa538a007c00d0016035468c80b50a66325468d8363021e017a005c533192a34340488d090376002c68a845308b6115c68d8d1d001e1964385805d1a320f341b184ef0ea5017600680b5013e14cc64a806317f2043c02f93f700b2071c683802906923aba007cd1b1a1a024468482050a6632540dd800d016a01741b18d19001e071c345810f0a3e4e8202ec00b1a2a115c68e8d1b0a66325468680911a12003405a80d90d121c3c0078d19079a13bc1fd400f8e66002c68a84571a3a346c68680911a1208142998c95001a02d4025810f027e13c4092815f1a2e343c16882d31a2209cc166861709920f6c1b58d1f0b02419a005cd0d012234241028533192a06ec00586591dd23bac02e809b01ce069c007833a813714cc06b800c80bb14cc7b3400b8a66325468680911a1206ec00680b500c6029c005810b021a403402f400b8a66325468680911a1206ec00680b5013e018c5fc85ef001634742288d1b06b60a0402e805f1a0e00bc0f7816d20fa344a005c2050a6632540dd83d7027e003405a8533192a012c00580e71a320d6404d409180c6029c04886a90215026e7d580030c45024600680a317f204040488d1508a6116c879409182020434686800d016a028c2998c95012219649fb8308812304040868d0d001a02d40518533192a3ba46878fe51da2341c0de93f7066a147c19e83d90a6e347a006c1411a32058c04d8d15012234240068533192a115c68d8d1d06c613bc06c870f0ea505062c7809b1a2a0f7c2998c95001a024468481bb018a029c0ca81ad2106342c0d4851f1cba344c01781430e06197434a805902823b620a1c18f013634541ef81a90a3e0d3417881711a2e347c053819500c6468c23b84571a3a050c7668d048353347c04d8d1507be029c0ca81ad2106342c0488d0902c600341028533192a06ec8748690832b05c468b8073032a00340488d09040a03140b88d1700e614cc64a8163013634541ef81bb07c6147c0e38d1a832b058c00680911a1208142998c95037603140258063014e06540d4800504c6534c76a41ad9a2205149e9418f8136063a0b8c09b1a2a05c404d8d15068e0244053809b1a2a3be4006822d1a3e06b4115830300f60f7c0318bf91cee114c22b90a50c5e009c01481ad1a22026c68a8163001a03140488d09040a115c68e8619028a114c18183df0a6632540dd804b17f239cc0f787cb1da907be03180a7021a042c1378d0e835b026c68a83df014e420c1b5937f20cd05c61b5906682c7026c68a84571a3a0f341ed94b31a3105061318063014e534a073c5252965026e2998c951cfe026c68c800d012234241028533192a06ec06286452965026e198800d012234242998c95014e4f642658d1f0136342c03c8cdc81370244684816700e20f2c2998c9506b2003410281bb018a012c7d583cb0a6632541ac800d0122342410281bb0136069434d8eeb0cb242ac0038ff8813700340488d09040a03140f74091801a03142998c9501220804113821f1a3e342c04d8d19079e050468a835901ce341c35a81630a3e15aa0b1c533192a00340628091043e342c04d8d19028234541ac80e702c6341a0a0c1410136346404882271a3e02c400680c50a6632549e5853d1a26419c33b8d16828302441138d1f001a026c68c821f1a1601c410080c50a6632541a780e71a0e05c40a0820d1a2905060a0851f02c71aa48d041418282058a0b8c00d0122080410f8d0b01363464038820d1a2a05c40d6420d8cde4f4a0d6c53301360cc41bc409b8122087c68582271a3e00340628533192a026c1a780e71a0e06b4687836b06e2345468d8d13067209b20d6c21f1a16089468881ad041a1acc7cb420d80e203142998c95009652e20d6c2271a3e0f640c7c36b1a29039e01681bd00ba198435d94d88137024410f82270136345429e8ff520ce0c1c2ae409b8122087c68582271a3e026c1ec82251a2200340628533192a012c07382391a0d05c62998c95037a341c073c16920fd026e2998c951a260d5404d8091043e342c006822d0d524684a6e8d068137024410f937e812300342998c95014e026c68c8ef91a2e024468a80e7037a341c68782771da1039e04d8d19014e0dec0738d1d07c24f1c86340e78a66325473f83d100e6026c68c800d018a14cc64a858f1a3e0824073864b1eb6147c01690a11a0d039e2998c9500c6029c1c081451a22039c0858659021a017a04dc00d0a6632540488d150796026c28f85371a3e08240a08163037a341c35a856a82c703142998c950c4600a4003802d0eda341c37d81690d763d540c741418a66325432c8ee90ad9026e0488d15001a08b42998c95014e4284683802d037a188c33086bb281a06bc0b890e28123050429e80a707da438a006cd0d001a0244684853d067d0246a678d191a1a029c0d68091079e0f2468f8d17043a01ec05940919a1a)) (q (ReplayFast.packedGroup 6 0x10a426f91990bce18ac913814901d11bee73584dd099a137c21486132726138430682a30abe392c7ba848d1e82130437d8e0b1b0a040471286e30d7a390c7538eafa3a62c92753d1311c9136161518e7f1b0a392692b8bae9b0b0a8c73f8c8f22b11bee2af87d30df6323c6c2824d10a639226c2ca4d02b62a1a647cc8f1b091bee1cb854b064e162413780f50df6153c2cf8415019e002c1d194089d0f17ac2f0854c9cff2f340ad8b2e9cfb0ddc2cf4e4b9c9639b624692749c97183430993831cd613047254e6b8c2612348184e5f8aea51ca725c55f072e10a430982a320ba0cfc9588e4b1cbe2b7c592854b05562f349db8eba9cbf0a8c72f815b0a962cba72fc2a302b63ccc5524e4b8abe39265988e2782b62f3a712cb2f179a05744934e0b959a2b7c9dd8ae69c03139c8444dcf8562481a096c12d0931367607680ef004d1f1e2af87c68ecb031c3b24d77894240f268fc5cf246d0e261c493ee9a3b12bc09b4d1b87a244ba68cc39929c1345e321876c870319041c04d1587963f02106c4ed0419344e3199022875f03441d74d11897a4c4a687c0b727e934361218f9485730a1415c4d0b8bce5122684c421282d341e03a943a9a0b033ca294d018c024d9a67cc63921151f3e25787ce99eb15848d74cf38ac24bfa66ec2a326d5101625d8404992b12846ce450d84aa14320b5c18d032205aca0d436586ca3eca626c0451d5d309e07880f5008e41a2606c11720590b7e02182fd07620ca216cc2d905be1852339c1450c3219ca0cac19519ea0d6c1ab835319e506560ca8c0d06c20d7467c4c0d9c4a0d8c6784195832a389a604d1231c152fe611281b296f70bec776454589520c5c2308544942b16cc14e46938d263b02464c4df2332460c8e748c38bba4eaa439c57b2355138e27190fc908f090c2b7936a907703bc19184488ffb129409192e88f8f12b494547818a120d023bfc4671afd1dee284855f1cda434a3b6c4b90a0108e62e782388e7318fc9354195832a38ba0cec2a30c82067239bc3270656010c7354723830a41c2389c51710863ca2382c12317911c0e09f813d212113e627c8615294a07fa37dc5cd0bc250942e546f980e23c72379c48d27111b8696e8e008d73096418246b581b64c82354d19b28e603ac83446a783061a8e93890708d43178c14486390bf51a562ef90ba8d2710848278445008e0ca4011830105f611740a781130216401486e46918a1212f47f9830d05cd1a2615889dc8cf31a740e046778306192a33ac4df0cdf10a439d464b8ec6181c3a386c70c95193e2b081850e863adc325d0d50a2d05060a085c527bd19163fe8eb08c5f2c5c2c488e0894f129c901459988d63ac22c4c2890fa515c645c895e8adf06347a581908adb15042ad456b849e4c8a2aec423071a4164225453fa732307c2be453b8b12189a29bc5d51e150ba631b82e889e73aec3c486d50e564c4414e412d825204b40a584928997132c27989948a67011c910832a89e742a4265830f130d132e8c890a887fb15d48d543d787ae13c419b945b08e50fde7cf862a87db0aa41588afe8533031416982990d450fae1ee839487cb0d5433643e38c460f2c80743c78c723b021c0c2a328410cfe81b8f40867b00fc8df4089807e022219dc63f0c290ce62ba83358bce4c1a184c5630abe2852183c02503a2088c8c042e7830607bc13042e3871a3f52166c03b00d1078e0f185168503180479d427d82a23b12136c183049e3c2a124c4bd20c5090631f8e48847318fc83642278af23efa10fc32522e908762d48e4a8353182c1e240fb841a03ec2ea8bb91d8a08344d3820d043a2edc2eb820d14fa03ec16182c110e606a42e885610abe284c5bd863328923dd474e8cfe843b083445c8bb6841b03ec0d48f1081f717542e985a70b462ef45e38bc3135e060c12d86c30e8e146407d854916b107be4218518835b060c4d740fb862606b407d41c78c1a184ca2541ad88422e820d4c5750ba617542b98bc681f70c3418980fb1741069e011917e834b23f448084611209067612182e683373404681861919dd065667a835f19f5063e31a939b288e02ca0b8c24d1b2d05a62578163a22610fa0b0cea70eb1050e0b792c482830e342ad4125895e12ac5d340e78bfe4c9206cc0dd1d99029e062853e8123230c46482ad0562232a031c0c71fd501760218e34801f0eb4045400d870e4042005c533192a539c0318d0900ba002c007800d016a14cc64a804b1a1e09cc688813d04221bfc03880911a15002e00694d7001502460318d090a66325404881b91a0e003400580d51a3202d405180a71e8a344c9d185910cc6347c38a8f81221a346a048c09105a2018c684800f1dd601741318ed91a161ccc006800b01aa346405a8533192a424c6838ff12316535c04c82131a22347c9ad86250c2e347404dc4f3099102460318d09001e3bac02e82631db2342c080800d0016035468c8533192a226c120937902c2069468d80991cf9018e354805d8016018c684833f0bd60172031c00d0016018c68a84571a3a04fc06a8d19079a346c27a8533192a0d8c8c9800f016a012c04880d9068e261452c8847013503664d98a891032026e0cd86fe8123003400580d51a32018c68a8d1b09ea115c8c98d1d001e02d42998c950096147c6268d17024a06740d1895280c7) (ReplayFast.packedGroup 6 0x7cc6828d751ad235646b68d7305ea059401a81bd0c8d00de07a8133025e351c24880370c9b04c400544918c261834248850482c30a8c0b0864d1b0a1834308861302663bb441f939d1a1213b465a825d0d7a1b1c78787711556361c6c18b209b0f097436387710d7a1ca41648b2302461404260847f0b4a3cd2555caab05922aa26c2c24b049a093c86e8a2e9b072cd409193ad1ce235e69a1810101e135ae57a8123245a407c57d8d53838a4dfa65accb5094a2a8265ac24f094a32d2326c64d02c132d6590890181f63cd2326d1551a12184c306830121c905860d2811d02660a8c26084d709aa04bc0b0864d11c62c3c23484671642152c57a464d81ea4e04306864d153e2384091824f094a240458b847104ba1b0457986bd0d8a10143948685160212041cf81369203184c30691bb021e141464c80d306ee53aa326cd3d119611a423387631551186e0918cb482c3040409984d527021304151890102c228bc550947b153e1fac2ed824d08321af472187290c9a11f430d837b0a0e15942aa416182c229245238d3d894a048c69e41618562058269ec419196b11fc63ed0450e5924065288aab16462c6420c84a1024611fc8ed872c905f184c3068504900b0b243b48eb71e661fae7518a2e89e7048c25284f2823b184c306811d0a091e1631784a716411de60248f6c85330ac46bc411d8266071c09782991b3e04cc08e81c7025e1de40f98113228d1de608e8101023a04cc0e3812f0532365427682a30c1a1dbc6d08d9f26c6081c08681d30ef21e1465a8e67022e00dc8a3478585460a3c0e980c127fa06ec6c58d8f0a8e46823bcc207021a04f43f5476fa0f63e8214cc60d0c26140409882991a7a04743b782990c1a1e143bc47eb818a08cca01815e8ef3046407e94b48533047426a81310ef20a8c0808113058e002c6bc81ed03ea07cc6b58d5f1ade06f414c47798ef204723c2d009080a43b23bcc113022a32a23b7c6130c1a20fc3b69155230e341476188048d5302dc417411d823a153e6848ef1107d047609986130c1a074c07a81a509ae04bc22b8d531b0601bc0278505228e4f040f681f503e6341409d8d871ad6357c6b78d7f07a20be41018165006a031408e876e894f444c76341a58c26183428041338c1a184c9c184a705463cec0d286a90266240479d877915ca153c5d447799e3a18043f58f31163104ce35482a302663cec9f1413385460694309848d1e821aa479d8c7d02662cac3bc8aaa8267056c5729331151a180437182a90d821af4787813327e11de625590c28d53184c214848d092a3d0425382a3034a1de4354878502b613045718f1b151631f40aa892098fb41742148613088a011c17e93930c224df42888ea68f0b2ca455485fd095642c2354c2a3034a129c3544779854606946c28e370726471c3098429091a125426081a5094e0a8c6c28e3707261de43c2846f08c231f408088e09c6f1e146c285fd0546069471b84ab23ba3b9c5174e378f0a093c25585fd034a1b023c2c2a31b0a2a8c12785fd0c2612340d2878528622c423c2caa3085212542608ee7049e292c12e82b10f0a1af26c2cd850956184c214848d092a13048b78613091a3d046c284b1071a2b026c2c1a523b12f565ea815b1669169e15585fd0eee187c78785a71c6d1aa62fe81250eba3a2c37186a915c524065778bb50a9f18042a746fb89562b8a05cc8b912d9020605c80808d53056c55444a78de63cec15181a51dfa1aa4253860d0c263bb41518a9f02b62b2a253c60d0c263bb43549481094e2a745558aa30bfa1bec3b1c54b1535129e30686131dda1aa4a408d850ec650c43a385b1120216242538ac122ee2b7a253d481286216cc3be871f0872129c22f854b119936162fe815b15c92406303877d28621b1c38f824d2662491478c831724691aa630686130d511bee187845f20bd1aa63008eed049e4944360454f895e42c21c9c4af28fd06961c9854b1cd613342608d851e761aa437d82a31dfa153c5c4890102020692705cabd08c22b022a7cb890a9e4eec0ad8b008a9f2c142a78ac0920311a49c6454f9c163d121c9cd850202123421493df1cd6133435486fb0726153c5b88b3708da23f22a7c54f1676118c476454f88be119c48043938d52361473586131e820e4c07a84e109ba10a49c98f75020e451c0f68d851cd6133427084290c264e4c308854f26fa155c04182268a9f1834288854f004e167c04193509eab0c4c0b44f4d8be215327a2cb8b27762de279dc6131da93cc60ad8ba89e3b2b4c9dd8aee82c3058437148538982214a78dd3b723813c660ad8a449e174ee48e04d859b0a3bf6214848d27bd3bce8ed86809dab12348cc4d858c1a184430982a30df610a476a8ef31b0a2b1c537824d04ba1af478793b50236056c9c48b8a9de7397c5864ed585461bec3098ed5148a2a7412682b104ba1af47218f0f0eb21d6c26092429dab183437d86131c4a056c9c18a669d774ea49c44e25849a097435e86c920a1361626f94731c4a3612354c6a90c260e34214905922711aa637d82a30c26183435493831dce3bb45c48ebb1da93bb67618ec09dcf417408080db184d3b565868f3315393aee75d8ed182b62b0275dc24f1e663cd42eb8a6e97132c2c0ad8b889d4f10a49c98e4b9b3a413a712c54f0925382e15590909b0b))) (q (q (ReplayFast.packedGroup 6 0x31b42f387058e0a31f4970454f854604cc0fa84330c1a1fa42a7810d0b121e14554454f9d8e1c8436386e30a9d1fa625387eb0a5f14bc76347e5a76a20ac94b471b8daa1cac14e85b30ead1c1626093350c562cd2310c6d70db61c6c3978ec709e24b82073c4190246180407384f1101517ae15181f50a8e188455481331642048c01b8b290bd62cd42b99437202207141bd901f1d2e40fa2f5c2a303ea151c3108aa902662c840918037257217ac3068ec5054e4eb436d85810c4e4044260837b204d188601b81f50a8e1884382479f8a16347a310c03703ea04cc2a382a302b62eec091876f15160404310476f9d463a949da470582b62b8a310c6e302461af4787938727c605543cf43a386f6503a1cfc5e705f638041a641f583ea0e8c12780370266183437186bd0e523c3c1cf8f331e6a16942e885d501f61294091829d203e11fc24182a7038a13041bd862b1f8e2f4a1cfc6e30d8e1dc472041f5873e056c0fa439f83ea0e8c01b8133054651dc37192470d7a1b1c78787710c420e7c5878123245a407c6a98b148c431b8c36387710d7a3c3c6b5439f87461b8c3638771006e04cc1519477049e180436086130c223fcc191904f1f8a20741cf862102ae040447246218abe48b4584850b1af114360e7937e873f29342af8a4483eb0e8c1278601006e04cc151860d03ea2c945ad8bb7094a048c37186c10d7a1b143948f0f0d0a0a749da9387026e0a9c5438bcf0bde18ac260847f090210641cf8ba31f8a2e120fac3a30be200dc09982a30a1a18142af862115ee2c6c58281231f8a2c444ba91c923ee060c0fa8c6c8c4314342af86050746093c01b813303a61b8c36186bd0d8a1b1c79b8f0f0d0a1dc491686211772048c4d98155053a04dc0c182d3298e070a310c3a30dc61af4787803702661884091854916a118866a9901e8a1b0e8c127813321863cd425280fa874700dc09994790a1a2b542ff91510a1a00dc56f855f1582188421080370a1a204c3098445061a0c9418e87052662041c1d147059e6a168c17389668c4300dc286813328f22b2c8e4935f0a922b8456f896723ea48b22d3c7691d6e09840c189628a1b056c2868133006e51e41519247153d1436099803728f20a8c309861102b62a842ff850d0b4e3ae451745a78546056c080854f82ae232a286c803084211bc235904f088a232c54d830d1f8a0c6c54e8aa51b3a157c91d91dd154e143451743e99b5a2aea1f2c58120210e8e9a980270a2243720fac761034b0a9c19c4161898613ca08ec2a706725272048c3e9072900de01b8161034a0aa412986130fae0474099809104ba1af43648f0f27e2414438241c78d8e1dc475441a58c1a184c0b0811d0fae00dc0488aef1d461af42808e432635024685c80378c1a184c2808161006e0a8c099811d012228fc51b86130fae290426084d723c244d40e387691d6e410c0d241c7859229020d2c565098212943f2860d0e5611f41bd855903ce073481740918c1a184c3eb809105560694260916f1506129409183a3270d02463008a850ffe1294091824f0dc61b0435e86c50e523c3c342829d203e04dc0e281550a020244260847f090210641bd839f293a29bc684883f22aa03b42ad831d2091047601b81330546184c30681f5023a1f5c52085010982093c5428123094a1b8c35e87291e1e11fc14e84191dda527208ec1f5006e058409982a3023a18340e3876f1fc6094c1f289af02464ed469986d687cb0aa42a383e50d964a5c5e38bd90923048ca2c43e584a6445a08ec1f5023a069426a854b15d22aec4b6818324ba1b0c79b874f07ca151c57643e58bba067c284852b06b607020fac6130c1a4e2c8dd86131d860584785803702c207d41558a35128e0aac2a58dad0a8e28f46a38a3a83eb00dc0b0813303ea1b8c35e8e431e1e3aac9c385d90246151c54043a38db61b74397878d245211fa0faca37146a51ec20c92ab03ea1af438b8261087a144c51d41f59c861ca43108eab08fa15942ec837b202228f201bc6130c1a511c080810709221834309811d0212140422b84d30982123401b816102661414796840b1a7a153c1d18075278207b40fa81f3220246fc05980290b4e32845678d4b1a9a32646a28d4f1a8205640de83e48b4f46ec2c7827704e608aa2a7c6130c1a04040838491107e140401b81610266153a1d1c03702c204043098d3d023a1834282840b1e5a1404260848d0266074c0358101020e124400582ab107e0e8c8dd82730fd10e8e65088ff159e352c2d38c9906c20e8ca634ca18556043c6518273194134f6309860d0a0a102c7968101020e124441f8326959f048c8b789189557184c30683df1d95153e26084d502aa246c69e8910806f04cc3068613023a00dc2c4850109aa4e04260854f01ea51ec2a58547159e2aac44c88d911ae23346a3c509196b0c4c1734acf92c62b345678aaf0a121dec1738abd061a0d741a9840b1fee419c6c04aab88ce2ac455b895f156a1064284867703060b9c2af8261061a2ab435e8ff70e524c2a323c55f0ced153e76191ba892303d468480f0806f040401b4165839a1562090c023003203e201bc2a3052e184c306944b0202153c306861302020474099812f02c203d46a3803719421414025806f01ea05640aa813111a2236c469800b08ca04849e081ed03ea) (ReplayFast.packedGroup 6 0x2abc5a481231302060c6c187608edf039c50a8e370ede1ff431987df15ee522c2c488de8fbf18cc0ad81550b1223ca3b7c0e7142a38dc2a387fd08321dbc57c8afb14862bdc12785090bba048c310829d0fbe3a3a3b7c1230ede38fa728d1db0dad38fe0ad8a589c6f2a6c6d0c15b1565360e1538d12942b039c2ef85cd094612ec7cd939b054a27b42ba926693db1fcc205863309b63dd46c44849908646a2073ce5101ce2d145578b49169a27b40918185049e14dc3b090c91695039e07384a31b06342c4248461109e2852424ce011a16212450ac53f081a091c50a91849b174d7c55c4d839ca2039c2d48e370176360c5a98b5713de15843ae876b1d7a2d542bd91ab1c7e295a6c1ce51094e2bd655a8ab913a615842b84aef9a92090c2ba8577230a39ec20683ff07564e646d08554942b15ec2a640e781ce2d245a68e511d7e27b2420c4a50eee3c3c09191b91d8a13041538a151b05039e6c58e371ca2039c5778e6b0ac221049448b56908310642f386330b5215d442040e78176039c3fecaf502b62d42073c5a908323a5c0738afd13be2bdc2b0946f0ffa1da42608e6681cf039c2b08ea182b627c2073c0e7083216a43ae876b1d7a056c2d48b5d25c61ff274bcaf91ce3056c5ad4e6ba3aa2d6a728ce510945039e0738b5e9ca318cc2ba885d0aee39ac728859f081a0eac7ea855529ea07342df8cff02a2344a735c0370c2915de42e85750c6616dc2dc868d1a26189c9df85770b3e05441108f5e9ccf46e475e8afa9cbf503c2a64e51848a15348dc8ec5281e4dfc1f394569c9b142c7264e418aea3c4271bce010945362e55c84a31b16380620584bb1ff5210631384c10ff9128e33884a30bbe1734319857510ba344c93382bf057a361c24592250e8212fa251c67109462bc442085df0b9a18cc2ba8d1324ce05446c38221058a122c3a08b3b0b12057447647418c664e6c80e9216891708840bc848b1b35128e3388741168a2d24251855f155e15d49338d87038a177c68982a7049e16a485347418ce2380418b855f095a177c2ba82791a26499c1538d87038a38dc72087411e1e3eea720c3170abe44fc28e8183131138de5588ab7083244fc8ff87489c032be42ef86330aea344c93381511b0e088416285891e2223d40ae8b5a9b0f3f546c393be8ce3153413cd1b91d8a05442bd85e50c66142ca07937f284e13ec24583952106482472682790032091433886111eba167a6d9c50b281e509c27d8395004a4a3a6d0c5bf1a25367e153829c8f8f1f1c750448b8b824da42458fda87070a8c17741f583ea0e0a39bc7371d0936563198e5e8a8315042e54d8f896e18526c3c50f27ad361626f91ce8b5316b488b874d0c02361455c94990c6218042ff8ab10b4216a48cd84df28e60cc4a1585650a4e2ada6c2cd850c02361c6c5d3bb1565361e2ff8601156212cc3eb94989b0b17fc3008ab1293239b45574d83894a4ba26c0c5ff1ca135e618e93a699e3332c2928cf09aeb0bcc18c4d7385e64ec26b1c46927b5355e0db8be4993f358c64f81b91aad35b62588f3c9ad7173c25c8f9a9ad312cc19d4d59896a415a6a7ceeb0cb242aa6a6c2a9270a38ea6a5d1f32459351e2ff939e9a8b18d497845458abe15126a0c55f0a12495269eccd922ae337a699c1bd199d328625c8f2c993315cc2a64c7da47a09742d685b323f931b630291d097730b0c60f453f8a7e4e6419a4b358072019a150c12305412c3e304861105dd2bbe3b1935495db00dc0ff4ad5858a48541674acf8b96122e24583e726d12a9e25c844c88633674224442f8b9610c42178026948300ec0c84a3d8c723bb2517c04103212566209859e91ff157c2b5482b8bfa1804577481d8abe0a820e4c16704160722409c511039e155a405c4af22cd200e03c8db28fff01bc78a47eb8a12060c28c47e98a1e14446ce47858b9e3f2a3b1c46508c227c2382c5fd20c119969a993908bd705347f78ee28a9f01c41018f04899348f412e448792a62564230894e87a7061429b41f59ef64f120f1c561046206040f1412b8256461c2438446826704cc5c78563144904ce2b0855f140504760c1927b2255020628490d2806f00dc0fa8133010204741e98ae31776048c3b78a8b02aa0404490447f8bb2130c755408181020f4e0ad811c810304cc01b860d0c2617ac77680bb023a074c0408bb915aa269c37186bd0d924a5c53e858902aa244a040c60d0c263bb40408acb15c2259c56f850905ce0c4c2a58ab28103048c040860d0ede29cc2c481551211020609184190dc6054c35e86c50e523c3c342871f203611fc9c38d1d087a0f4c1ce8033010213243998664823b17ac0fa80370546184c306811d15462ca45938eed16222c94284897503063ca436187470a9614641898af6823b04cc15185eb03ea184c306811d16422c7c5508eed161e2c744b9850903063ca436187470a9614641898af4823b07d408e82a3165e17ac2a78b170e0a157c9188b0a8e0b04742ff82a303ea2aa41278037026651dc3ae924d256504763068613054607d42a78eed153e048c4b881570c5e2c4c0c18761267204722a7c2a30a9e117c38287630e43048c37184f126121af2382c1f5006e04cc151860d1552048c31093ad054e1c842f787048e430a8c0fa8aa9024610cc31093ad054e00dc099860d1ce2)) (q (ReplayFast.packedGroup 6 0x4a5486c89d2899f2cf49cb43ed82e20fb47998ab5155e362c25789ef21662ab21f6c4e502e2453c758417189ca175c14080e70b522aec5b3817107da2d842558f3d0b9e19042af8561168627e425e8e7887db039c55d8641097213cc8aa938316b2129477982e3996204da0b8c0e70bae0b8c96d817085c7039c5a7825316ce16a44f78b430abe50c2140c0e705c60a041f685d7099e187c3fd8e370ffa208c57c8af7095611bc21091d911be157c2b08af113be44e49d3831d1b3a204c2b28dce8ffb175c073815b0ffa130475587891d6e525a3fec15b1462046c091918916a11fee7588e370ed21d9c36a857127e2048c3fe461f81ce0b8c25c863f26de1402267c0e716ce2bfc3b085d70b5227bc5a1855f1ad90fb607382e314c2296c5218e3f0ba618fc25c89ef0a02294c260855f0962187a140c0e705c60a0426787fb10964d7c969944102b62d1c25788210abe2cec1f6941327e2071408d812302822d42410c86f1041212e42589f513de295459b8cff8abe4f3252ac9ef095e47642af8a552395295e1ed8ece94ab046c0919389167127d607389f514630fb43ad49f582364e2478c49ef8c7e27b2425c63f156a2abc25791d90abe27b455647fb899e0a040738abb15fe4b6c27993b507db1b5c3b583ec89e7046c091938916b1133e14080e705c6298452d8a3114aa4bd425784cf14ae13cc26087392166294a140c0e705c6212c14087fb1c6e094c69447fb95fe1d860ad8b608503212c07382e305023ac4848876909821fec2d48ab5155e502c2af8760850318fc2eb80e715762d9c5a784af0502157c5a189ed881612ec282484b81ce0b8c5308a5b1462290c52a85d3212212bc260828102b6157c4258a58930750d44c149eb838a3432272c0e714c2296c2728a3090971ce452948218ed20fb23fdc2530ff51d8639c8aac8e2711a46c8469594be16162b886bd04a609722b8c2b11c863c3c3ac84c127e2046c8c444918246129424844f98c860bba272d4351295133e37992d089231ddc787875a87db17d416485d714c10fa62c1858501650b8e1718a4305c60fb454d42e387d20aa46d68a6081cf0b8c2488eb3099e0b8c2ef84910316039c16c8d9510950b6668982bd057e15d431985cf097a0f4c16c8cfe899f124417180e70546151c12185df0d2a18cc2e7857524ce477c0fc84f9211a1084990448b8c6615d42458d128923039c17184cf1cda4e7431984e50a8e34ec2b887130bbe056c6c184908e272bec4b78af10a12060c2af87128ae316a4556864712bd139625e8eec89c708846c344d98bbe15d4689926702a213642ba885d1a26361c1108740899f39c457c42e385c627b21e9c2471d390b8e267863301ce138c1e985610abe13942b889eb05c627ba2b8c38105461e1459c44e5899e138c1e9856109ca274c1fe812310422712272c477099e039c31984e487a7133c3b085711d4e138c26780e71b42383c1e984ab13ea16a498789c487a72d441e98a589c1f16a45188e0723b9368607385cf0b520e0473d8a57093a37b24fac5a923b90f4e70783d28ae3133c2b8876185763a922b8c57109c616a46d08123094a399c3bb8f0f27e20a9c76292630b524af44fa43d384a627c40c283d321921d82733c5a9215e27121e9c9f107a62d726d0c4cf0ae2039c2e78e7b093a048c2d487771e1e309e9d68b3d854e4c52425c5750b9e179c2108339242a366c6c345718ae2138a338c24d0a6d138e2678ab509c619c44f98563167a0ff433a8a5b16a6048c410c339054e39d2338c0e70c66133c1c084e585461e1433844e3956a212c26785a91d4e2d6c25587771e1e309c6d08b5309c6477452d44e38bd2208414284e309ca3a24a114da1849e048c0d2829c984f2d6c2558c272055133e26789ed96ca18cc0738ea713da15842af89f71e2a2d024f6cab90b522d7c25588418c0e1b1c895898a899f18cc07384cf15f23c1445c896e899f18cc0738e71099e39044208f1b13d521063198f150abe056c59d44cf9ce2039c4f684cf0c66173c1528f110b52368440381851d41133e4f68e7101ce173c2d482a5099e090477e873f0ed248b42b88807030a27bc42089f493db39c407389ed1cce18cc78e803728413c762d4873f0ed248b46d088b9131216a4420898293db039c73884cf1e3a3bf439c84d989b227b278ec5a90c0e1b1c37185709e370a943c24e719d4e39c278cc12316a53c5601b87849e0b1584782803713bd3c4624e86149e0b157c3c28af08917122c6c3449196a212444c24c2796ca48ac5ad44cf897218d4267850081c303846134efd894a12c459c4e678956399a707c11b24e9381e2558ab29c0b12945584d3b896212ac59d4d399a7634e41cd83991a6d34e670283a11a7134ee69d8e0f073a381a773c2bb03164e6229dc5e709ce14ea765c18512693af61c683e49d4f4e74073462d8c6e136c31682ea9d4b3b142a6462d848e18dc316453f9a1614fa316ce890afa18b2045c0cd01153a5e42187ea9d1f0a9c19a45bf8ac216fa405c50f25d916fe0c2880a85c715d41c682e3226605e42df8e6b8442344a4f5c56113d5039e6ca80e69ccf22e44c247c789661f5a251c4690f8d039e25180e716930ff40c58b459a1614fc2068247142b15d48c247df82fa33723b7c1830a12093493c91f881cf039c2ef876f168a) (ReplayFast.packedGroup 6 0x29de2ea85d714ed3a9e26f85e71daa182c75383f6891718cc2ba848b0c4d31d6186855c9657157c3034a39965628e463a49ff8abe15844ff4fefa5620cfa7f5cb910ac6289a7f2c5fd0bfe2f225bec30916f927862af856113c13e8e8338fa30aa90e2e8338fcb004a3f92183c50f060e0e2a595cae516560aa45464fe58a1e3f1a5b9d441287e510a4fdcb730abe15844fd4fdf87b20cda5bbd47503ed0c3e5bb830f17592dce505856316e53f6e25784a5173d28d6a4e933905560ab451a430f861e0c4c5c74b7786220c4c5bb49038ac2240a594c15702aa2ca27ecc5c5291238f27ebc92102b623a27e5c34d21fe419c058886e9f8f4d642aa48e7923e239a7e1c5e70b0e4c127e0c5ff0c022b6a7dfc4af23290e2e1c5855a924711a44914fab952e17d27d4c31106262dc27d0c4d309fd3e7e4d2896d136e22b4a4589ae9f3705441674f9781420b3a7cac3551b89135e28284ff09ae50727c6c4d709a63a2241bc837224d339e7c68ce706aa0d7c70c4f8d9c2a33a41ac8e12993b326c0db8c9c9f0b4c9c5078467117d38460578f6e9c1b008c1954d438ae6393241bc8370372350a673cceb06a233b2671cce319cd302660481709c1312e486c4e039c063822665cccd06a6332a673ce0d1c22339a699cd33223e33140dd8db69a6737446998da89f0733146e483591b8d3e0689e81b906be370a7a7c04706550166102805899cb33946674059818206ec11d8f4f00b133966f383551bd1330e65f8cc306a232f20afc0bf02bd33861b0835b201606f46df4c099812338489b8ce499c73e04672835719c53e061ad91649c133e047044ce1a2420d446704f0d81623c327c0cce706aa38327bec69d03853dee2528ba09eef12c45614f71a0b63cd233dc3cd0cf53db623293da9ed73ca451b4ded8c0237b27b3c5af08793d962588dec9ec7130439c4f619d6e3d7e0c1925c9ebb469c9ee859e9d1f08b42c88e8f05a908960d993dd044a0cd275dc1bb1d750d261a4854c9eaf039c5a74eafa4663aba0b0c5f102c1256631f8958843b168410e409b879a026a798c0c71e613d0e0a4812e9cd3102c7344389896e0e225b3c0e716cd28c631a8a309a2310946884699809a1a620c9c5fd03251a4e2f086928cf7030c33d43e386b20f8a10ec6030439157625b855c9c570314a5c4063827e018a04dc13f0135109e2138e2a9e7712dc82c4f3187963f0a403c601100d1d8e9aa93570ec611ac5044f1d86260c4447e4f1988ca11c44884f1189622e426c1c4b11b053c1632184049dfb12c425289909de712c44ca4eed896229a2770c24d1b413aee102911a9d4f053431544e989d23df274ec5d70baa2a3a738cfe71ce10186208824700c2035a738c633285215f419a49f1895e27c2316c6250c592f4e5d7846912512a265d9846117a529de544846114ed10ae011842b2641399e546846114f538de25584b114cd383e25784b116f1381e25884ab132519ce1ed8672966f12bc59b4e0589622c1a6e7c4ab095e2e8a6d6c4af09562672264c24d062e13226d0c4af25010cfe19f905c9b2f048c8f3471b907e069c38d4d8b819e493a6c3c4b1094a2992225c421096a124c24c844b09c203a26c1c4a516f935b6156898c9a771af43648e829a53252430e4cb1859e0baa52fca5f03ed2da62eb824d08d2365a0c7c2c10c6617a425c8a31031d0b7685682dc96a302141e042c1858215fc87c4b378962263a16ec1af043207da16bc2d705b92ac625284b116fd2abe08380f094c3104c2018fe6923f05540ad891e94bf493c0fd4a55881a0ffc0594a318bd20b0c26d862a8c8b3ac43b886e90ed21b54155864526e23b82517c55f276527d6259861493e312c45b9498394164eec50e486f82f2156219fc423096a0cfa425ca2700fe2e42423c0a1014a13aa420c2a3108d20be16182c10801112e2e784230b9500e601c844a8803100420880b2889b00fc0ff4447897a11342238445063a3672226c4bd084a38f46ce83250899208e0fb8a2f03f520863468ee28e7b174c24f84c30e791c6e684832922a9186e252861a8b0b3ca48398ee089e70934964417181ce16a40b08b6d16ca297c55c817109e62d7c25585850d2a2d5c1c0857113ee15843bb469585624e5c26181230e361e222c2c16101ce2db45b28a5f157205c42798b5f169a0ac4129858516ae039c5b682b1085212ac75186950d7a390ca36875889e7190455c80e716da2d9427984b910424e0c5ab4821894a048c3ad86db0ff71a14171c2e322a913ce5a684f316ae3a8c35e8f0f1d7513ce12985db0b52048c20c875b0dae1b6c3aa872f0a1213cc80d469596ca16a45a0855f108116162ed85a9272e130c20c878903261cac28491f109e70e8c5b444e58942106498186e282e3058457e817102b62d7a248c42927bd05c60b08ab914be094c5b280e716da12442e784b902e2157c5a0840b105e0cea248c5a9169a50c42af83ed93de2d02140c40b105d05c652f85a909221a545ab4161850213940b883ed09e61fec410858513060ac432085a902c212442af8561167627c4151878490430ac45ad81610b0a2d4a3fec6bd1d451fee2d48ab51566381c95e89d307022ac459e91ec89e70a04272817107da13cc32082b126de1db230fc4b9270513ce25c8641156a13cc9c18e0489e712e42e78f430b52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ea360c24d0bfa1b024cad1510b42410a201cd4923be2564201939926290f4e32083d2926f10946bc484b8ae636ca339cd0b1ce1085610a86728fef031ca7642d990ba0b62070c4b501c24172316c35518fd128e31b8fc28543060ca2f416188ca472205cc0b902c215d466e8d4923be033c29f41c79a920a8c0e3857b0c5a4a0c2a641c79a92090c8ef89590806103c9cc8ea482c302e41fe82a102c2128c3fb8e07038d1d5e6ca82788947066445c41c79d7e24c46f6892e833326540e38b8c82c302e41fe82a1254205843fb89691bda25520b0d2a102c2175c53489cd280e28ec2b1880682c305849508f3d208a0662150cee70171066630089da82c340dc2fa824f0ed23adc965907681730584425929f0eae066468681c509460e0449b855f017222e4150493793322b1c5c181831b2d128e7a28a01134a4eec4db4161909606645fe87570546090c68681c51c1e2ba40b08999158e2de40c186e3108624da0b0c64315a633fc0c189a509460c5c8e488ad09ca119417489af20c2058267fc24f0ad614dc83d83170a922eca569c96d15a6060c18b915c95d3157c4cc8ac70306093c8f38f350236048c9c4820c8eaf212c0cc8cff179e34340e28ae927762ebc1c08bc30246407c36b86db0ed61cbc2fc85f50b4a13c43ab4cff90962e440cc82a30486343411c81cd175e12b40d582e9262a28560a682ce9097382416487690daa066468681c5109628542a283811c16157c8fb8cfe8a8b3bcc2a24a1585921da475b86e311ae055c56f484b9c12212c50a8e0ba3b222e47034a159096066468681c51c120b243b486d51d6e157c2a28381142a33fe4b09223132128562af8199286a205c7af82851465151616487691d6e174c7888a150dc6151250ad4350306382c3e7484b9c120b243b486d50332337468681c5039a205c1428cff142a415442593bb159a504c53a4f11957a50d44c74ef38abe22e459b91d89c1338240cc4e8193e23ccc46b92e7159938266a48d0d0486190c98a82a704421dd42b28a610b3d33fe0448f9726292ff62e78e0897a7028c7cb82ea972b167c7d78448928b507c930873c90972a1ca098ade833306644258feb1d7e22e44a2421d843a3dec79e4a059d7e281249bd0710a3a2e5418985491685212e0cc884b126e4b0c839943513aa28062af88b8926f12e496185cf19fe24dca1a8e812069212e0cc91f71ec906ae5d78bd3239106660d58a27033226ec0bf8feb1e22212c5e7902508de0404494484b833206ac7888a011096289c4dd817f1fd6361c5fe91509b0f404c9f94a01975e47240808bd2835706640d582c90ed23adc2e985fd1b0e3cf45008ef29b0f1fdc9ae9036940305fc13041ab8356416c50e810102ae22ea0d5ca01141612b49e692e70202240a0ccc1991eee41d43fb85d30592361c3b48767061a1d0c8188f7103553dde7b289a5128a26ec4cc895b062e41b442191249ecb2cdc818419983323ddc75f8183043a3fac4e88f6514093dde0cc8a931eee289a83dc31706223d5a6c3c5d30bfa41a46c350779d46273283ac9451d7e26ea839ce07206106660cc82c90ed23adc4ca88b8a0db251492f89ba82eb05d42ab4671830619c24cacf5f17191fde3fb8994a077190c2804fa593f611a4481d03b12063e92830c40f096646b282fc565275d10c62108430a0b7040482d4ec995a6488c5d040b181623b22666cda5199a32fa82dc83f09f3342455742e9850a13e2150c2a1135d0aee15d82e8a0b3291482bca33241629ba658c19f1765285632082a30486337468681cd202a34140508a1519613b9e26a8fe31a163b9c20984fea09b4c0c751504981a207fa822c5f50ed23adc96292cb1c6e16b479e50438b5a3cd26c3c5f50ed23adc6c38f3c8d5318044b646698cd21aa2753cea709c540f60a580b29eef05fca2f4d879d46361a491c46112453c6678c8b4f08d223ea7a8cf5112e13bb68568cba9b07190c4fa443788ca10da5c6c55f0ac2271a3fbc55f0ac224da0ccc2c90ece174c2fe81ab1e7a40dc0cc89cd0ac629a20ccc2b1033106ae6c18f7713e215c4776419985921d9c36487690daa1dd48ac83db0ba61fdc129941304ca07140cc937f0356158c5c650379586158c4ed50318ba617f41648f3d0ed2265494a855f126d265649f8563132940be27d940e9ff7163c0ca458b9eea162a7f8c5911ff53f5625892389def143c2ba8ff11fa93b6676c8ef7039140b683390ff0ab133366d28ccd036e336a7fdc58f01ae15f22c5c5750c66167c200854c89c715d431985e709c60ce22a2c96312ce15144b044e39ff6138c31342bd8c6e0af42c543b9814608f41108a5f03f60ee42cf4d458bca16046a283e49cf712c42528b809a8b351473d502b830248e26a0c3171a81409e2e385c31ff607349df5023867215d415fc2bd057e407620091dea01b1294257899a8117022c809859e8fcb048c3f24d45890a48520a4c6350b0250dc86f8d45039a0522567c5e50a16437c56783e4a00f17fc30088d29cd739ac7fd500589622e4a76fcedf17b53fee31985751ff6344a7fec15b15bd231e2ff86011541136ea04800a8293136c162412f825e05240a5862a8553236c15488c69ff73f343134623805a188a7fcc2270aad3fae7ff8fea9fe318cc9eb839505da02bc7fe4f7b8b4648e276ac4af1ef5) (ReplayFast.packedGroup 6 0x13a48b983b9058908de24384370da20e1411b859302b642e45284593951a28e45728593177908de0e9823702b6121c402423785921dc437487691d6e121c51c933122b21dd412d83db030619d416a80c5041204fc783823724161acc408880f0dfd19d65518a4b1636164e0918e74870b1b440a484370cea05961c684b726f610a41c28f410e76052c2c983c1010a527c11381648b27164c0b28a548ceb1b440a48437096e4dec01b849289a318fc20241e7881618fc2b9937f0b3e1a340f3824083db142493c41278fe6102c31f84bb071a124c74283c1008602140f981ed0b3e05042b68127044d10de0a48487086e18cc78d89c709a2152433a85f914ee17d233ac487029210dc2ba84d11d7e18cc203859f0ee21ba474789c32526517a268c9c7029210dc33a80bb0be23afc3b185f90ed23adc2688f5f0be21d8c31985750bce3d3431383e509820dec49c8d771275271e7208437938e1b4421b49d18c7e3c6a368c9ef0291121e24385cf0da2052425e9140890f1b440a48aef0292270415186411a92124c24380bb13aa175c4e849d59cce472453d49d18176121c2fa87691d6e27448e48ea31ccd274636a8eb7268e3b240be89ea892712dc1c68d8f0b7616e424990172266052c2bc822714aa2d424e0caef0816477c2bc93151f361ce2368c9c1029217c44e882d90b821794368854c93a3121c4e3c9c724fe517a4e0c9c10316121c0a48ebf168a496450849c79d7e2742375c6eb1ed12516a0f905f219913468e489c8890f19044e0814905921da42fe89c705461e14268848701761cfa243c1490c82271c15184d10f0a270416487691d6e181475182430c820b243b38e43029217c44ea848714e62514a0f92d10aca101c8ef44878be247248fb848693ab29c49dd8a7c89a3363c2dd85b909a1271e4e0843785921da42fe84370e7e447425592be938305244acc64313d913ce21184d1a2661cec2b29340886f05242b0843705921da436a945f2832504c3ad81c50236048c0a092b4886f174c497826d13810fae1898436838f17f42ff89ae829306ac0e38149033205f4a2f819902fa3afc5338a45138e4eec53185cf09a229ac9bf81c5159e415a0e3c1c70bae13cc0cc41c7829206ac0cc8a6713aa4dfca078573031a3d248ef93bb1082298c00c929d07d505260d581c7033205f4a2f819902fa44745c6895914d64dfc0a481c520b125660cc817d09a314dc1278a32838f06642f889f126fe503c2b9818d1e920a8c12181c723be073442089591df200641f593150966360c2688f2724a527c60d5819902fa517c0cc89d582fa352c53547818aca1e0210ec55f033205f410e458ba04606320d5c19902fa519a0ccc1ab0332162c5c280b902b62c1a2c5c1ab0332162c7208b908b1706640d582c90d7e2b0a161c6331b1106ae16189d50356173c2f889fb0bde27c4736848b10ba162a4f8c2c3033227544f849fb81723a9c0cc89f19c4e066416487691d6e1b8c7fe458b9cda0b046858bb904f2162a070c101099a03824eac1ab0172151411c4291806e08e20d5c1ab033227c44ca41ab852204040d54291858606644f8829102c242e452d84e38a923a7479a824f14750a460cc89fb14ea00dc2eb85f50ed21dc436a86e924922b320d5c19901723abc148819913e226540cc89f113aa3a043a081aa852306644f880b9132a3abc07a819901720b0c4f889d5006e17c41488c15140206ac6b484e29403185c47582c71ae127560cc89f114010b0e05c8199058604044b0d0b914990b0e05c819911ca0b0c592846f22522a92161c2c30b9e12e427380b9033238144f3856313290b0e05c81991c0a0b0c5524545806e0a92161cb1323921b8c23286c715f21dc42a4922d16590a8618b843c833315140cc88b91c0e26520ccc9610172365c2a282c303320a844ea84b5140a17a45188ed10bd20b0413c8d131af20a9c0e28fbb0dae1dac916815b170d28c654e8b0304f2344c0918b09054e4eb4749922c940b28c458649d58586173c4ea80b91b2e0b0c2e78a051463056c5c54a05961a275601b917285430a947ff85e9054125862a28d9701723ccc7688a9c8a8b365c16185450972173c05c84e7054a35ac50245459b2e15148ec82c90ed23adca3e86e312c115166cb82c305921da475b84b90b9e2754273c03706750b0e5189251132a151451892511b2e066405c8f450bd218cc2ba82c110ba344c31382c309ce2c040ad8b7089cf18cc9dd816113fe2cec20084e7242d15162a28a319b2e28c45638e0f094a12bc3e38b6e958f0b243b48eb7095e1b8c55e4a319b2e06646d989951c161d045748d53158d1d0631f85e9146215d442e8740958f266456392a904d939c60738b429c1739047f54ded84c2144c8f74db385921da475b91d91b2e36cc37187191d6e47bc55e4db385921da475b851304c127562b089d483c306040f04a6f8a163d4a150c63305411d0616087410c4d0a862e79421091506666f68db314de0a8405c85f1051e060c45c8c2f03322b3e319902714662b3c127853714d5382623b84fa94df37b46d98e09054229ba704cdb31bda0b243b48eb71ebe36cca1a8a329bdb157c45c8db39b2e42e44a64d978962157c4ca4d799dee4efa264c4b10abe13224eac6e313a933fe2fe875c96f30c442b54ad387e24f3a500cfa52392)) (q (ReplayFast.packedGroup 6 0xac03680b506c209fc32c80311bbe0f6c09f86fe8063034c0678d31066e3754663802b06c209fc01880e382623632018c65901aa37340698cc70096033c698806d006238ac6e980e3212d00c605a80d501a6033c69883371baa00c4052809f188a0f641ea8dd71bb20c0c877840920ce39dc6b2844f0a624ccc62640318cc21aec32d86670cba37341048cc7009632ec6d1803103b635941ce8131046637646c6815301ba42648e183db1bbd0cde06a8dcd0412034c663804b019e34c4015806d016a31143838dd707b237741ad827f0cb219847748e2b0dfe1aec6e9813f0276377c6c683371b46076c0a98cbb04650cde07180d3013e0cdc80085ef04f62e2c83e433781c6027c22c8451066e0bc4626470788ae034c6638ddd01aa3734104804b019e34c403680b51bbe13c41ed813f013a04c423b92051b19188631885df24ce3f34314461f8e1644322b1c22d0da60a6a092c2c1016502ee6e7849d0176418c092947d1b590e4e93891a88177158c1c982a31b9e52045089251017618140c28f290d861d1c6d690c50a2e0c3428387068ac7452c01b8a108807247c473416f82de2ccc201815b17a1100e20182a702de2ccc57582ab1fc62f72201caeb0dc61af478793ad0236048c9c48bc4834b18fc01b89f482df2bac30f8bc512562a5412986010246158c5d8841902de2f742ed82b10eb61b5c36d86dd0eaa1cbc3c6850720360dec819855482df06940b782430aea100a0d2c5631762187c5e2812312562a545e8869517ba18840d293ac8ac7187c5e2816f17ae0a8c4958a9517fa2f4434a8bdd0c6e1e145c9855f0ac5187e0b7861f07022ec230fc16f17ae224411b8b930abe12b4528456392562a546a38e8b1ebe26f20b7cbd71c4e05bc5c98aeb0ac6187c5e88a2912562a5444885610ff62d145ee47fb89561a543bb8571178905be0b785638c022baa0b7ca290ac6187c5e884ab02de28a44958c6d1529187e5eb931d145215844958a95049a190c3fd8b931c1e38f430f8bc49c7b28a44958a950ff62e4c03f900515d6048c74647fb95d62f5c98e892b152a0934713904b178a1294091825f0ff61b12713caeb0c022f5c98e8a290ac224ac54a824d176212bc7f44e0f89620e5c5d8918f0a37097c92586c50a36383638f8f669c0f158c3ae4c6da58a26f2495caeb1c1a2e4c4958a290ac64014300816f125628a4575824f18d924ae4958d9f850a205a495caeb049e38348028b9312561b8c35e86c51e1e1a146cf811b02462f149c4815717a1367e6cf8e069c1b2bac70682a31c1e2f14320878517621064253861b09e2130439c8bd09c1f3834448823694a329444034e0d95d62f5c514931d0ac238340e291e70236048c2488bc49c1b38345e2848d028138365758e0b894a201a6c7c6411b1d381e09b807f262a28a2636d2cb13790cbe636832e9adb35b44a54e058bba176454c4df3934626b4272896a891f123c9eb48c9896e23226f6d2bb1b6726e40bf8a249b6340a468e478b8bb609943c587589b2f067c96282311e7135c638c8eb72816295e2578dec833b35c40ce46538562230a107c2ab04da482c75f877522b2194c062813f041e295a6c5cf831b1350b41b18357197d32e665c8db106b636da6bbd0471f7535d67948aba9ae34c5414746898d12273a05fc0bf00bd35ae10281b722d10bfe06d82ff1899279e949949b02fe279a593c3752729247e086891f02ae2c9a6a9d285141535460c18eca9a9701d403d83c09a83113c7394c9584860a8c0fd8d0d23be15641d68d8a9723048c79491eb20352e3674b912a910f06147e8459d806e16740ff450d88424e9c1868bcd097a505489c89371f8a26d428691a501e114364438d9d05ce14248af8bd10a1a28825c5c45108b205b25c3c7690ece1cac7218944970b0f241cc878696ef44e480a4b6f875618524bec1cd03f925264a4897c967733546fa83551be52c3678b8e58961300547064b07895e2282502ca0512ed2c067ce904900d52ba603580d30a092b3e0518fce958f38f42244ac397f24f7474d459582ae055457b420b8b2a3f2201cc06522f200e20b3c16704161be2326c64d1aa12a769b2934d1d3527560b689d4951b12dc9124a77895e12942588bad178241ac5c74a71896e0e340964a6b870a3a547634391872221ba528c1831379292e925851c948b12ac4da4a338ac2496a2c0c5811c9928c604280d685770a8c15d4a11895612bc5044a0592e20c4c4b74a0188da117c47046a98bfa1aa24fdc89f062e22821c7c1850306225a185c38f06360c2a4f8c467087d27b62568d4086533edc19484488b5715842d5473788161cda0b2c03702ca124a2d5c18524711456284851528a21d242d591fe93d736fc6e08359198527568528b76938f129445149c38c821e12383c38d1d0a1c1c7e380171d59248e1c3886e902351546ba480f81a60f12402d08d232d189e113901c8b0750dc2ad858326d10f0e18983111601007e009801f06560f0a2e0c6330aea3624689862702a229522c9c5c10b8a164a1f4c03d065500361f4800c8e6f0e3439b47f392464b6239dc6b318991b462758f2128d518b63168c848d6700948f44675831a02e22c9ce6b277d121e1c6833e886f158481543858246325211bc6410546124a0a4c149090e08dc21b8577058b18cc2ba80370672) (ReplayFast.packedGroup 6 0xe60018b34806700cc6ee809b1bb6000c04e835d06c6375466384410886044401c409d9bba026c6ed809d1bae10cc03184571bbe13bc23987251ddd02766ee809b1bb613d46ee809b1bb60d5c019843300c623cc23981110e4e43dc6634033813602746eb8fc5069e37746ed843300c6000c0448d31006637541ba8cc721ee1c9c27a84728067345401983a1102102767e2834f1bb610cc031800306de0d9c6638dd520d200bca2684fb0112196c6ec8d390dde036204dc003013602746ea80bf1bb20bd40728fb326a2377c6eb843300c637741a983d681cb027405f8dd9069e375417a843300c63fcc7d78d3100660e7418c86ed0de23ba433193c51a1e375c1b68cc6817f377404d800307ba105404e906926d213ec2228faf1a62375c1a78dd500c60ddc2c78cc71bc2343c1ec86591dd2441a04ec3710136000c1b28dd71bba011c03192f3159e3be46ec91bf1a6202740338cc68137000c6228397013624dc05f8dd707be454c1db831f008e11046988e770f0a00dc7d380671b46018c663859b1b9a32ec06fc1db0cd1036617a8318817f454c6ee8063076e0ea46988dd9017a044472b40bd998e02761ad82f907a2403c687409b897a18346228fb0813321fc39d4063821a000c3308cc71dfe3592018c39b07e9000e04c8d31000604346b2803f1de1000e04c8d310196331c0668dcd0006377c0188ddb05ca026c6e5806303d632ec05f81030cc5026e025807104061fda031c063014605dc0e840999aca02640508131055d026604c8d8d013604c4698409b8006018c04c91891aca037ca5a409980c6028407440038062376c04c8dd50006026c663944d0cb23ba468a84088137102404c8dd5019634c40188ddb0742345404d86f48007043404c8dd500c600c46ed84571bae0f2c0728fdd1bba09ec05e8dd3000634c204cc0311bb602641e783cb0606378204ccddd01320364663810f0139036603185c30b9209ec0728457264204446b2409d8132018c17280311bb6331c27a827b01ca115c8008dd7008e43dc3938473086603e204ccdd3000634c4098848d1b19000e17280311bb602d406580cd198e3734169813d1bba0264001809c813313d40878f1304fd018e0188ddb00c6026462283cf07960f246f08dd71bb2113c22a90e68133377406c8cc7021e00c46ed84f51fc202646ea80d9198e018c04f8c45005a35946d1845908a20bfa04ec04b1c56187a04ccddd01b2331c04e8d31021e018c22b809885db0f246ec409d81b2331c0158ddd00c60b940188ddb09ea09fc33187150262363417e8dd505da0e5c1cd809c85db0b940188ddb016a02841fa8d6507920bb217ec0d9198e377401582e504fe198c38a80311bb613d403180a1170a0cda119c0dd1ac903666ee806305ca00c46ed80b50142032c69884f5046637541d081311aca363406e80d91bb211dc1e486eb06f908ce1198dd700c6029462282fb06d23502119c0cb1a62377403180311bb608cc6ea83d5072e0e6c6ec82fd091e038a1eac0311bb637740318f310e1a026e38080cb1a623594050809b026211dc157c0d91b1908ce0658d310062376c1d094df1e6102769fc8dd88137028468d83368133032c6638dd705ca02d4017805b0cb200c46ed8ee91a29018e0188ddb1bbe018c2778ddc80c7377c04c8dd700c634c4036804f0062376c17287f7013600c46ed83cd05ca027466380d11b9a080c6e584530e1e3c0c2a993c51bb1027609f80311bb60f3417280b5014a0274387873507ea0e5c1cd83a11bb2375426390fa813b00ac172865d08f5026e6f0804f05ca00c46ed809d0f061c3c38582330e6615a404d423385ca3c0c157409d80da00c46ed82e50fed018e04c8dd71bbe018c6ec80cb198e00c46ed8ddf046602746ea4233970a1c343808d18813b376417c813f019a373402780311bb60f3417280b5013a372c8bd854e813b010c6ec80cd019600c46ed809d1e8e331c65d86231b45027617c80311bb60f34172900e80c700c46ed83cd05ca02d41fd804f0062376c1e682e50e1e1c2c7818233233e018a04ccddf013a0f546ec80991a6208ce06682328133377c04e83d51bb2026466380d10467373410482030466378204cc3d51bb202640188ddb079a0b9405a86670cb2198c399871517fd199e01582e508f50f560188ddb079a0b94333870f0e1a197438083d51b9a03340688d31198e00ac23dc27f1bb90f560188ddb040e08246e98de107aa0df423b847b1e863632333c2e50062376c05a83f5073634c406687531b9902760188ddb1bbe0f3404e8d310196114c66380311bb60b9405a85390cc3043c6ee453980961c3c385865d00c6000c02d445385ca00c46ed80b507f50f560758dd4813b377c09f806d0062376c1e682e5016a114c37f809d0e1611dc1fa839707360f52229c2e50062012c663836f09fe2112172c0311bb60294622834f1bba0d741ab8dd51bae0bec29c82e508a639ca29cc0311bb637741ab840988ae375a19bcd6505db03746ec42e58062376c6ee835d1baa0d8c663803d06ae375c17d809f26a613d40528fed0a7203ac06884ff066e0b946e982ed14710f5627d8dd8866f0284051809f26a62b52181c0eb1bad03760988d8d01ba450a119c5531b9500c6018858f1bc100c66ee83371baa03546e6820901a6331c02580cf1a62))) (q (q (ReplayFast.packedGroup 6 0x1b0c3a38547063e26242848375050e354428b428781ce26341438d0d038a504c4af4375863e15842af8935138225fa1b6c15711390a1e073898d031a0db40be828712963c044b785db04c21af47878e4312be0ac4a09861d038a159464a428786d20a24143889d06e705544b7436d81ce26341b683690c72178c2fd436d929605f41b4836d113a46ec0ab898486db0da478091b712dd0da64c580e7131a0b2435f895e86cb00b46a78d6a866f2db45b093bb169d0c7e55a8337063e2be40aa88f50d42296c5b3831f15f242fc3c68337238213044c3863902b62d6c280854709662d8c3f28b52863f0cdc18f8f290d7a1b24759833716ce296c4c386530a8e2d8a18fc31f16ce0d9452d82b102fa34340e28e511f750d960be8287130e151c0bf89f30486337468690ed1dd90cde5b38f3316c90c7e97e89f2863300dc04e4303a65a2a2a0b0c0bb02c201f215dc28705750bfe0918ee5053d0bf668580370c6615d468984e907723dd42e042f39a2649dc2e0425984b2202a172d10100d64e5440742af85ca152c5718adf055e0b94916854915c10b9656f82f315c60524172810111a90abe3b482af22750b96172815515450b961798ae3156611c456f814905ca190417f89d905460ff457282c90ed21c643c282fc85ff4b0c3278ae50ed221cc2f985d515c10bf603e80bb062627c2179c54715662b7c172896715c21a4417942f5830608c43278f7c85e7142465a807c85db0c442af818322b63d7a172cab315be2b04188855f12ce060c8ae42af8306259a13fc92704f7060c455426d897a28f2119c4b90d2508be1f884fe841f163c27f41418b1e141208fc4b11c0d040e0be819881f317bc14140f3a80e24bc0c2895481cb49fc4dd817f144d01961c7806481c70b045dc8a5481b3067c00140bfa6ea3b8c7bc409d8976487203ecba301b22d1c04e80bf1622151c5d280e300fa26741608183013a178c4318d1315960a9c7948b8d1d6e3ea43728eb50b81038e04e899d168e02fc5888547174a060c05d8ba90bfa1dec5b88acb241a475c0e2811b024605045cc40bf813a3acc03ec99d00fa282404e8a7301ca0a8c071936d1746060c12180bf03ee07fc9f4854b00062d1c876828b196e015c48440e9859a2c02072c09d0a8e2e8c539899d01ca3d8436540e5962229cc4ce8ba5252e2b2a071c547013903761268265229a1b2a05fc0bf1d66027205fc99d14e64db405f8909049a03645a38057228903662a5809c817f29cc9b691a1013a0a2c001409d974e026c85c8a7281372e9c04d8b11159602742b280bf0aea2ea205fc2ab0ee902f62ea820e813b2e9c04d8b11159602745d48ba3017a0714a198ba50baa09b44ce40bd974e026c5888acb013a2ea45d185e910c602f42af8b71058243e42e082a7045a479205ecba7174622e44ce409d97462b2c1559159027e1dd416487710dd20b5442f807d07b6218410480c51d9e1da475b912a81372b2c5d383fd1e662ea203ecacb03a601f44ce824f25961b0c3a3854725362e9203ecba71d7e2e8a033c36106c636bc72e8db480cb22ec0bf88a680c712ec0cc40338baa3812018c9a5196229ea003c4771ca9000e6b280070062000c8aa80db000e37546ee80f3198e0d840194003800e37546ee803109da018c32f872722aa03cc663836108ea001c01880031bae455422b80db232e1ce40cc403380c6026a001c0310006001c8aa4003800603646984003800600c4003807d1cd1000e6ee80630006022469880331bb203cc05e4033800602246988ddd000e37541a9806301e6331c68786591dd24f246ef814f0465001e0198ddb000e375c6ee8373198e0d6c0198ddb06e6331c6828d31008e018c687865f0e4e019421980db01f101966ee803109da018c2394033800e375c6ee806300060d5c032870f0cba00cc6ec80671a62343c37b8cc680cf0ec40444065800e375c3b28ddc806737741ab811e800f011c0018007198e0da40888064800f00c40038ddb0816011c5bd4007800e34c401580db1bba00c4276806300660e5c1cd8dd909f63f841e684cd1bbd00ce0318ddd06c6343c3318715016e00c427683f5079a0f246ef8dd92386038a003cddd00c6000c0448d0507620e5c6ed8dd90792019c66380c306c600cc387870d0cba1c04003805a80cf011c001836900cd00ce6828ddb000602246ee803109da030c1b1839707620bb41fa4031817e00c40018033075a0222019c09d198e00c41bb8032813b34c404e8dd5006600c41b58dd705e60d3c0318d0f0cb23ba42c78fdf1bc1036606d94b4817f376404e8dd5006200cc1a7836b06ee37746eb8cc7005e4f1437e866304fd00c66ed8ddd09ea000c37b8ddb018e03646ef80bf1baa3774019834f00c6331c0728d311a1e198c0a7871501ba37641e4803081cb031c0018089072e0ec46ec83c907ea1c3c386865d0e0209fc003c00706fd03666ed8ddd09de00cc1a780030dee331c3c1813f018e018c38787110a7219743458d0f00be50140af8d31045e368c0f88dcc817f37746ed8063000603646ef84ef079a1bdc663944d0cc61c5405f878681b30c3401980030dee518a05fc003072e0e840448d308073093469d8ea2806702746ea8ddd0072331c1b080330f662dcc8b181010292262c0c188051b45027606d80332975026e68794b51a61) (ReplayFast.packedGroup 6 0xa2c7598087036206cc01080ad0215021e2f090bd05163acc2738105011614e402081f11d6642f4145842d05c20a8c04380a102150b8685e828b0c7a3c7c175408b820a3acc85e828b0bc211442978453070e114c85e82e10c7a0a2c759810b015a090c2c8808b20c60ecc4374387819a00541218086820b3acc85e828b0bc21144297842b0a9e0b840c5855d048608fc2c890630aee008400a842d065211740828f8d26f23a242ac8391070e12fa2bbd3210852481441b455d848606322a7ceb3217a0a2c2f084510a5e114c2f0863d1d6642f41458539085a3c7c17582a3031914e684693208a5f01ac03480a1002a042a28ec1a71c220d32273c5e11d6642f428e852f0046139a297d0bd05163c7c98a451d8516173428e810b015e1ae41a6451d80463f2a28dc01500324d24085445188a203d228ac4ad0306157c18b851a89e709342ee86c904d1139e8b58ff523bd13660ff803b02d5131e84690868037006c9f6448f9c5e38e42928dea88f73394665836106b63792239c4731c6638b41aa8d0288e711cc714835b19ed11ce1a9836119f9116637182ae88ab15f405986290436167a229cc9f193a06f40dd8d5488a3108435a444182aa055c58243f58b223a6c10d8620836f093498082ad223206dc3c543dd94ce2a1c1ee8a5907ea1102222cb2721ae4152220c31108810cbe189832e8883157c1cb8e37084b14743a586c704b616c42d68f5888133ca415743f58306254a1eec1490a962a2a1ecd00b1a79006e010801b088e2c22183c5090b5509261be80bd060e0abc1ec88dd0bfa235c1ea88cf0a9600141368248860f0df42a588d707b223742fe83dd261e0c1c1eec16706f90c1e1ee81d3060e0fd421984a10e6e234a1fac3dd11a2121c25288d287bb233c25888cf000a235c18883d911ba17f41be929102cd0f661ec8e41055d0f66255837d07b2233c2a58547000a236446b877b1b2a401a1eccb4907b90df646b837d11ba236c16487690bfa4b0c4578037029235c446885cf07b212f482d9035055e0f760ad88ca87b306ac467437d91b6235c1ec837c824b342c5dc812486fb3afc45780370bce1e54a3388cf05fa15dc8b9424b8a123d7c0c1889482cf00140b3837d0c7617342a388bd017a06341c785e10fae230458685fd0bb2418c1258d8b0b36102c4598693064e0c4465e8ce11b85092e45e90671556400c7f6834d116e3fdc8aa8305120622d412584191db90df625d84b909663c7445988b5116e0df438e87470102151c45e416782ce12e451e4167817a00140c1816707ba0c9c78e80f50a8e356c16686b31afe32941b1835b1afa3fd46bd43dd817a060c12483dd11c20dfc0938911291a241a1eec1831e521b1438f86c30e8e0c4c2b585190c0a3d9a124c8d10626080e257813a82cf001405e81830b9a0a8c6b48fbf013a3c7409d88fd11fe234209dc18304c20b9c70686c4800b0c7c00288b10ac206142d4864b119a15ac2df84b1094a0c3447788ed0aba23c2002c0e711f6001447c88cd286a02f2002c00511be0a8c07388fb20de127405e88cd0306201c2af88ed0492027411b88ef11e623c409ac72114d500161ec83dd11f216a400288b10a8e158447b8509017a192c02dc13503c500161ec80e711f6074c46687990f2e0aac2c28f29241a475c36186bd038a080c09d80c51e6e390c9bf88f70bb2425475585670ffe3b3c37c81670cb2001402d81c087bb0f6407388fb265e23321ecc18301790f562af84a90ced0f2e3a181831dad0eb6236846700f902f610e80bd093a28f41e5421d915602f430288a7043a22a4870830d075a0f2e58380bc875b02f483489c6843b22ac05e8605114e0874456911d02fa02f40cc8ebd138d087645580bd0c0a229c88e817d033202f4455821d1142142c27989c6843b02f421984ad094202ec44f904b114502f610e80bd114e0eb44fd88a1113e157c2a3851511510eb61d6821d9156229c05e821d113d0ee6827860b1d8102f61e588ab017a1824305860d11323ccc8b988ac817b22641e588ab0772226c4538ebf112e02f445293bb1e2a228205ec8a702923afc44b87910f1e079c3a088a9017a22b21e5c5cd0796229425d84e707aa22b42fe88a7112e019494343d58796380445243cba9420ee61e588ab0c7a0ee445685df07aa225c1518a8d0f0a228c450828711310f5e2a5815887ab226445383cf830a158440343b9914e0f3c44b80650ac20ee21e7c3cb11562a3445182a326c2027445088a50832130c30d88988797229c1e588ad0bfa0b249618769112e35c415189c311410f2e45383c987fa05221dcc80711310eb61d6826d113d0eb645385471152152c0ac8639072e157c04086930e8a12d46a388a2815749c405543a18a5e3a8a055c561110d0036055800c8617109418542379a9208da150c4ad05410e76a448ff886ff1f1c26c400f819e003a1bec4a125ad0dd60cb8f8086e712bc826436d869e3e12143c4190246186c97291e282b30a1c4b7815902b626120acc0e7131a0a1c4b783690f6a1edc2d4836d113a487c4a58d6d06e6260475180390d7a3adc0a981591c861b943ac921905aa0f6c1098ecf0b7e0c7a1b9c0e7050e25bc1b4836d113a487c6b6894b0c76263425c8ea30d7a140472187e686db0dcc143c369236e0db44c283691d66252c75186bd1e1e)) (q (ReplayFast.packedGroup 6 0xa568da881a84b301bc03682590022206c8da86db0d0a12ac09b426f9a3a1eea12cc06f00da221412c87d905762a343fa885709623a3212cc25900de01c48f382ae84b305fc3e04257833205f42d192a90abe3f5211ec5cf22c631c2098c6e3049100fe956838d1e75006e009828f0036026401f92ad06024abc22180370b9e18542c68554803700fc00d80990026455411e80ed20d2095c12c826f1cfe2e2469c92f31d9a0c4469b81311b3109be83480ef033200f601e819084b313ec0888e0284af0c7c0a48b5f02b62bf2044c2fb255900fe009828f0026006c01f809920aa4fb482e8ecd1d2100fe07f9373052a3a4200dc013003602240508f6f0036095c19e90090132004c01f92ad05f6338c0b8403f8026006c12b900901da0954044833d007e01d404c80370842173c8aa9069108e096422e89d50d72009a12cc45b1811095e00981130529006e03a82550132004c210883f04ae0a5482e905501e2006c7d68043108e009c17d92130a99095e41f90090026046411e42558b9e004c10f82c4847b08d40a48eae843f173c0098259020a026401b863709461e14a10839507ca1532082c5cf0026004416240fd806e1e1404c869281e32ddc82a4099806e173c07e90350c16004c07880fd013200dc121810483473d2c0ff410585260bba07ec0370472026475780f101fa026411a40fd80260522078c0f10132004c21080110bc24bec305904f06ce1ad2078d05501e202643b940f19fe6182c04c801301e24bec04c8fc522aa0c54078c243006e3f1482a8013013207fc04480a11edd0266210809920d241548aa883b1f8a004c01b803d0a92152c69a87e908620c2c07880fd047a09148d38f750ce60a3c0c8814d0006066464683030b361b8207ec09920aa3f14834803d006e34d43f4843125d60d0c7f980fd0aa607ec52f8faf034503f604c8ff30c16108441d8037172a0412078c09920aa3f14834803d084200dc69a87e908624bac7f9860b1076090c41188410aa62e5201ec02500790266009818b1f8a0c6c07884b5007a108441d8098807b144401e40f1863600dc2e786151a6a392c2c68812813303f4013403d839e00f2048c047155d01764f58cc306be3e52009c1010132095c00980f10026173c0238045007e017425e859d078901760098099008e01747f9860b04de3b0202ec013008a066401f80ef1a12337411a40138132095c12a85c70bde00dc150801308963564a10929d00ba48ba009c01301320a842e38421043e13ec82a8323281e3e8a009c2a10026012482a40138542004c0219054807b155c048855a80271084150821f0132066416e883f006e25f40ff90550202004c2108323007a0bdc868810904de3dfc67142a18132095412b80370542126c01382dd0202344441f819905ae08d216ec26f07710b5e04c825504ae00dc150849b004e0b7471a82d71d66397a16ec09904aa00dc150849b158d0b5e18d90548543026412a819083874cbc55f40998202070c04c883f21ba143c288879f006e415482e8107240a41fc24d8027008600f416e88372945070e04c90dd0a22415483f809920aa10842f780370b9e126c0e18107064615020e1ceb30f3e153204cc2d70bde4374288850f020e0a841168507006e10842e78099093636742a080471a124e9c18a94a31d5e060c173826122761b0c34e854b0e8e070c0df85170abe1104002836106e90c560cc8234854300dc21085cf1a42367415042d7820e17bc16b42f7800a055c5af42d7806e10842e780990936150401f8cdc854334840d38c4d089a03c214cc97b02b626d2145c02d07c508d65948fd68467114c6f941a381960de2056c509086d027e05080a3013e091c043c4010585020660a861480474fa48d381f68023021c85e828b00463acc0409139015a151c11989a1129e267c75186c30d7a1d1c00889390ac21c8a008d139217a3acc4a7899f134214243dd87b9051602f416881d3006e2a344cd85ff24f213cc17b841f0342068c2a58159062a090c008809d0d760eb411a8d6e846702b485e828b017a008c7598081046600dc546829912aa26a497b809d13610a6618983d68467152c85e818d051602f475985cd02b2119c1898d5f12aa0e844d484b711920b5c072829912d102b675990bd0516008c04080bd015a35fc119846707ad08ce89c899f22be24e401b809d075a0f5a056d0bd0516008c759808122720c342a382a1015a26844a7899f1d4614248af86c312721d1c912851907761f7a056c28b017a02b411942a1a6e61242119c9a912a2457c126893b1b4200dc231809d134d02b620c84e506e6251a040c5e10b9a03d422884211f8a4e9c19282330a624ffa011d0bd051602f4040802308da0f5a011c547217a17841458eb30046152c11940238bc2152c0118327099635fa011c23320aa008c9f68fad015908ce28e845081030a84759823307ba264c75186c30e8e0202119c54b0c7a42f41458eb3046603d459b894f131e267c19384cb0abe306c8ee42e1908644fa150d0bd051602f421980f50a96056419384cb0efd07c68bb85af054102062a3854b136626c40408158804710840119320810f151c04341b58656010c0ff4175862604ea0b5cd77049104160b581fe810f152c04340ad8a36335a011c42d00460054194408b836a05d40d84087a17a) (ReplayFast.packedGroup 6 0x2bbc3c28919125a243c1248f290d7a1ca41c2409380da23a44ac8092812b15848d4816f26fe15cc0e281df2309024e49389050abe087412481831e521b0c3a3923f02de15245bc800480db0df40368093263e2414493855f04f6201a049c093125a15d404b8249049e01b448c8123012a08b4369829c812f0a9c87c82a8812b18cc1688f2b0469024e124806d123201ce15580718246478a036c06d1b2a24b2037c601049e4e942da8e4f0d7a144c794406d86fa22ac155824f1f1222fc036890505a2049c11a406d80da157c493406d8556093c7c488bf00de12b403685cf121d01be2fe90b080db12a40d28920801f024c00780710ed201bc2fa85a3059201b4039888f03c61f2a039c093001e01c43b480730bea175440c85f9262e3afc440846f02021e82049c00f00e21da403985f50baa20642fc82c901261f8498b87d908de04043c94093812a003c03887690bea175440c9317012615240734095801e01c43b480730bea175440c85f90592004c436846510a1024e007807300e21da42fc846b08ca17c4046c013013501ce0388769001e3aa400781490ff101c636a91b5012a3adc03887d100e6497400987e280e71b548da80cd03061eb2038c6d50d5601b40388cf5019901be049808d00e6003c037807101fa052416483fd012d03f6049806f00e2479c40a4093801e03f4097800f00e60b24046888f10e6024a097c183001e01cc164808d07fa1f2a07ec14900e61fe42eb85f5001d025e8f3881e812748b440c4073811a1da403986d5012a0e0406686d50d5601b40388092812b1b5412c867f052901ce3b480950ed21b54395812f02fa3adc0378073026e0ff406680fd0472025c406881f207e0aba09bc00f029249743fc412f8daa02540668641025d03368da8814812b1cac36a806f00e603348da8094825f003c05f80fd8daa1aac03680710546024e67a8092819b1b5412c40bf8f0a066204bc7690daa46d204ad01b1019024e8da87d0811b01bc038808d106a060c3d8408da3ce2002007c0cd001e04bc3d880fd0faa02342a388351032078435891a8811b003c09780fd0faa158441a400f801e03f4046815b0fb1023600780fd019a023404b8093012a1f6c0aa8793243e1f342a387a510323d7c0c1819f0bba142436187471e6e1d3c3f581c10a560d547b9400f80da01c400780bf02b61f0409b86830d5e33d43e141378f5201bc036826f019a18ec037806d0972140426081dd0f7e129409b41dd8f8e3c2c3e540bf82fe08c40368071258e0772007c00f030a05fc3e1400f819a151c07e818d019a01cc03680711032003c6938d2d215a34942a98d2f0a4a34ac2a59066801f03f40c6820f025e01cc038865104ce003c6d590ad02aa369c3c880bf1981003e07e8651001e08ba133c54b019908be036807105be419c02e8cf3063d083e35080cc81fb033407e8105041e0a84097822f04ce01f40ab879a84cf0aec438882d02ba1e72117c0cd01fa18c42c4820f054204bc117807d02b620a2117c06f00da347415d868123b61fc2107c20f05420b14252880c841f03f49ce806f00e6083c33e87291e1e08bc80d8259a36a2022117c2a1236a2032107c2a100de01b4117820f1a3a216a117c12f00de01b468e8828841f083c14a81550f35083e07e80cd00de01cc11784810982083c933422f819a487c3968e8b052a1eec3f68f5f10c903f6150806f00e601b4117887d01fa096443640fd819a0b7411788890c7603f2117c2dd045e0a84177807d10e21294097883100de01cc03882af05560a7c17f86d70b4a16cc366801304ce1fd2177c871057701bc03982ba845f0a84097806f00e208bc4168875101a0a7c36b8e8b22561efa117c0cd0c760a848d985cd00de01cc03682ef045e00dc30a84b904b22192117c4a500de01cc036855f0eee1df4394870909020e94260822e85df0bdc3988687006e01bc0368d1d05dd0bde0378073203600dc177c0cd0c76173430a809d0972215207ec4b901f90b7609782dd02b620f216ec15b054204bc0378073105a40fc39886dd05b90a86162812f1002056c15087c7058a0aba150c2c5103e04bc1508037019a01bc0368639284220a44008db123690a860ad812f00de01b41508801236a1b6c3428d1d1052121c41284b1026d0a8615086f3055d0a860378071053e1b6c34286d71d1601bc0368d1d019a0a8444088650a96049c7f742a1a2561f04066854b024e3fbc3dd40cd825e20e4066815b11090336150886b0b9e04bc06688791ad20a940668879111601bc038812710362164258881c819b18fc037806d094a03348328730819b129403780732036120443584c10ed902fe06680be82ef05dc9bc42dda36a200216bc151293d04be008812e852b01bc14a41e180da01c40f0412f825e1f740368071103646d436c86af19ea222a097c12f17fa0a844354259a0361cc43438d1c825f01cc0378259002221e4097886b0577406c3988687052b01b468e412f857609640088879093e0b5c44986370b9e01bc0398071052a120c2408417098213c42f3821f0c5604bc6cd8d92852b004414a42d784b20aec008887900de01cc81f82958e621b7414a42c5a08e46d215dc0111109096600888850956096444985fd00de01b415d88330fba158444542bb85420e0443542a180de01b468e867d1e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x6fe8768cdc834f48648e083db055a093437486c70caa0b5492e8e83018a04fc17f416d8bfe3f4a02ac9711626060c1648b1500aa291c0a48b1702da497435e86c912e2177451a8e9e82db0b2458a825712e101560d38b170c7201540b6862e834f021c3b48eb71e522a7a02ac97100aa2c5c0d38a4716260c8c3a08314834f015458b8b13059219c458a4055834e2c4c4b882c9064609fc90f8b15148e067c0c185dd03a61424413825703c63d8458c80550d3a1b2c3a681bf1d3e0d0410482b50ace0b7213fc3230a9609fc470897115e6015c58982c9162a14240c1832506360ca41a982e6865332fc2638ca68637419c19486b305f60c6a194cff5269e13fa192ccc5098e32a218dcff706350c8e58989e3030a0b2458a839312e10c6e1e18cbc862b2c64a1a8a9e85932c4c18a8a9f0a8e2c5c04387691d6e0b247944315962605242a38b168593060c4b842578a1217747b086cb0e9a3a7c9778340834f152c579416d82ae01f2092c0bb00fa058c15740bf88d601f2043c0bf010e17d416481250baa2f642d089ef04ad049605f80870bf20b242a490cb024a040478c41258b9e108441f8d0914de04040d340bf9c82021e04383fd017d021e04380bf817e004c2fc85f50baa0b24092846b02da15245158ebf17b105b618f8ebf13f104965e78ebf144502fe2fc85f50baa0b242f892db0a922a22043c5f90bea17541608bb9017e021c03e846501ce15245e588831d7e04942008a1f048a0b0a043cbb91a160b042fc85f50baa0b24230846b1eae1524434816d1eea021a0b6c5f127ca3afc50640bf802617d42e8842102da18cc15280be82db173c0b6930d1d321122007c00f0cd508560078214814f003c053430b801e1a62180c00f1eb50bfe007910885ef003c79742ef801e192216fc00f1d9d0b760078ef4858b079c2a642bb8576060c0ac42bba0b6520c08680e71e324b02154cd75265e274a153cea113bd0a867dc82ae80474684011426f8966133481d420b97b62f3434a8ae6839709bc0c68547256a072c4d5826f039624ec2b090710e961b1c794896483970a8430b801104de02a477193750206072c10586310bbe11540688d8a83970a84137801126ea185c08181cb069e18c41cf834d004a006454e91bd1b520dd466241cb85420044137861702060d3c31885df0a8e16442cd818d01524dd4771845501a236241a690670395019e0339400854309bc95a82a1054e158435142a7854e185c13782a912764ad40c68103069e399414488b700ae0cbc6628445140d0aa630b81031cca0a2445b846d1c82284a153c61704de24ec95a818d0542142408185471586272c7b085dd03c6067c3a6852b06b636a2150c547002209bc30b8103163e285c0c2818d13560bd411880511b6e019c65c427d84fa46e2137c5df10ba09bc2ba8d1302a2499a14fc29f02ae055458d429f91c6056c489426f84de0a5668585df1eea17047ba86310bbe1734051857f08aa3a6c110803722da07ea137ce4104dd09fe586861301d105360a68c1e84df0954137427b9c8209be01b84bf20c509660088cf8843b119c19741e19d82004414641ab89e61af2081c1a50206039c2a58bc104b2152c13381ab017621742a4816f0aea18cc7e08d0b067213a410e82c3105e0782133c85d013e14fa12cc0e70a962f04650854b177621742a489ad0306096459081e10bd20b0456d8fc11e520f5475b8b810dca0bca0f0c22503c109662a589ad030621742a4816f20460ff450c8849041d087643d8f75143202b44d6420d8e8e48fc4d641e182de26b414780d91505040e08181e101ce0f245db93bb17363f1443b858b0331078607381ab881e135427f410383c2039c0d58ad702063ca43638771035609e49168bbe835706ac581855f118e2a8410692b70a923cf42ea8b1e835708740d58abe843b093c0a485e9058221746898d79054e20bc0e285630585083610685f50ed23adc0818f2883c3039c7e2821d15ae152456c85d503c206b210ec24f045e08744cd8549030614dc5ce422f973608769dd8900841f49747b541ad8bea1da475b8f29035a2b220f0c18312c9077e9dd899a83bb1dc491641a5834a2f240ee854b16b106960d28a1b1d7e2f0a0d2c1a5178506b69dd826101f63c220d2c1ad034a517c5d08013150907760ee89af03be2f242fc87691d6e2f0c0c18f2915b9077e2a389af03c2015c0ef891a83c32f0c4d78bc703c22a140f1c19f1ec2060c33c41e1978626bc0c181e114362f0c4d78bc704c21b0c3a387eb0626004c5d041e1978626bc5e391a90e961b1c9ae8adc83bb07745e4846508d62e845de9155061a2f0c0a4915f0026286a0eec1dd03bf26bc0808a85178606945d082ed04da2e0a0eec9af069e246c994805708e211b45d08bc9177a00445e191bb164626bc146801305ea286a0e0c553077d069621981a51daa07020d2c433034907064d7854b02ea2d620d2cba11daa2f249dd80fb132a17d430181379ae21da2097c2770a85049e0d18a4081fb39941398d84819b0f8481e409797b61f1c5e64093975a119c18f406d924e09fc049892100da241425482490abe201a036c27f06fa01b445f821d1e521b0c3638747012e0e34a07816f2352249a04bc601117e024c4908919093e181c2b0892680db024c490806d11d219043d182a30926) (ReplayFast.packedGroup 6 0x183c30485cd0b9e03dc1a38457292614048b18bf481ef030c00785b9018f164490840c380ba029c13b80c30aba30ba061c05d04ee030c08680a70b9a031c121823d1bda256433a40c78a92003a061c05d032e029c11685cd0202030c03680bd0d3e021a061c24300c90176053800f0b721a3411f8247031614fc2a485910b36030c02e92110696031c059405d814e0b6c002818d001e17342e78f3f075e14f400b8025065601746738ded01e60394158814913b605fc4b440c3801e1524002868d031a17342e78c2f1bda05246a9846518e102a66468149191d029e053868d1042173414785cf031a30bc6f689e701e60bcc98c80e5055a319a053c8210b6e16f42e680a70436086414140a78d1a02a49ba94bd020206342e680c2801f003c06880a70d1a183c2e6859b1cc216442a6818d06de1bdc60a81151df60a5c1e2867502de37b46b040e79bda303a063c6110b9a03fc08482930bd5003e073800f0b9a1a340c680c3a43652a414b8065021e31c2007c5b9048e003ca44853e801f1734073868d031a173c0078ded24d9003e34680a70b9a06341168675072e003c5f18c2b28ca30bc02585910a9a030c16d8c41069e30c41098134801f1a3405380e701ee039494c868d01ce01940538469001e1a34032846904c6029c0848c4f0d1a019423485d30cea0b440dc80c7265617dc0a2821123161a5c36f8713056d031e0dc802d042645a434d8eeb0dfa196430785cd0b3615346a5834f1d12427481c83451905003e3468675072e17345f28be9009a0b6c2cd85910a9a2fac5f98bf7069e031c3818211001d04d609e800e81ef17340c685cf05262fa461780031bda03cc03281b902922da44cf40e78b9a153434680e7031a04040c582470a7e029c116860f0b9a3cb407b8ded1856519461e84f5060503de0a48a970bea1da475b923481cf0404053868d045a166c0734047808e3c8a073c5cd0b9e063414794ad000631bc6178ded01e600b40dc89e7231a0bcc33d911901c9029e10c81b3035e005c01082770b9e305408080f6800b04d400882bb01ce001457d80a705562ada053c00515f6056409a80a706862972053c00515f6069c5a580e7109a056427681350be2176c75181550d7a1b1475b81531c861c7c37286f31d56187416a8b55098a3b1c053872508e9069e00281a7094a12c45aa8b3f20ba108c01fd069126e00fa0d3c159000a16a418f8ab7217e2cac4f78b3e81cf001415d80e716d5064e261819282b304d42a38005054e2bec0ad8b5c813b1cfc3038789034d00160ac800501ce2aec1538aff063e0ce408e855f168600dc09a809d0ec100160ac8005054e2a6c09a831f0672001419b8183054e3ca435e86c90ca6290c18c81350c720aa457b4337863e001419b85a9054e191c5784005826a0c7c19c83370b9a16a40ac8183000a19dc01b855f013a35a4556948d167100161688135063e18e419c8337006e00142c48039068100162ca8004832710640c94343a43e0d0a154c13502ae0aa21a0c1350b5219dc2af8a53013a38fa19cc0e7066e0c7c1a085a902b202b44fc81350c7200e44e28339068705540024039833e00e217bcedb05ed0d0615383370b52277c18f80ad02b10ce62c48134866f181418f86a702b10aee2a381348553162400242a7802204d618f8135029204d419c82a90576021c3b585a9066e1d74153831f0abe1dc41a1840b068242fc57a4343a17e2ab21a0c1350c7e15340f3857326fe4e3c0cc42a7863e0a9c09a80870ed216a41a08d71002601f21a0c15b026a0d0454d4337826a0c7ca3e83688577039c09a833913f216a418f80870ed235c40098f56855304d419c80870ed60c7c07385a90c820aec15482a306fa1d741a1855f066e1e14738437d893a02ec2e78e78868704d418f91f702b10aa609a80e7063e0ce404387691d6e0aa215dc0870ed23adc15d8005050a205c154cd5105510d06a1a836886733afc18f4171895e31f209ac171068627dc19c80e716da0d045af8ab916ae04d40098b4c86830d041f6434395720ce45ab831f0ac206147054339867227dc2d4831f068616fc5a6930f095612c45af89d116810d0e19c89f7063e06142d4930f23f612ac25886ad15722d7c5a08f2908161b0c3a3809502b10ce619c8b41068312c455c85a9063e42fc595433981ce213c0b2d04b02c90ca672082f3175a0ce402a832914ea267c4338547029a2eac6cb8a0b052a3a9a19cc2f300222eb2194c2f3175a18c42c4807d02ae242a179ce4104ce0ce472082f306520d049dd8a87216e2f2a1a0ce41067a4eec157433d8d7e021a179ce410292021c3b48eb708b2052404387710dd21da475b82670bce4eec02a833d0c0244ac51787bd05e6263a19ed3bb0292169c04343299c82099c194833980fa0cbe0ad8054865339042a480e7017e02ec8e442f385820bca192c17d08110c8e2c38922817f119405f42bd8ede180c125426784ce0af217fd2a7081106d694681b4857b3d34191832523720af42f282ff10950c961918f4d031615ec2f286370a760c52191c8731e990c6e7958198862b18dc31483d327310bfe26f85e70aea48520e8c1d1004229c216ec0871f5506a62cb81a885932dbc2cf41c18b1e070215ac29902de0c0c0cf815b149d09fe8f98086841311ac22f8b9e83c732b465186191955)) (q (ReplayFast.packedGroup 6 0x6440078efb034500be017802d003e045400f800f0c2217342e78f9d01ea07fc0734035a8ba007a017c02d003e183c30485cf005e001401a81171846050405f4035803e183c16682e5033100be01784c10b9e0bcc0168565003e183c30480351846011499583770a0a1fca022c02d022a007a017c02f003e16dc2dd836f08b900d600f85cf022e03d2017c02f000a163c2e780bf191647140b0402f8c1e1824280402d803e173c0168c1501b64f9a016c01f0c1e18443048111010100ae00f85cf287900a61ae8004803f183c00f8f2d005e00ac0a8801f001e16e430480290b3e0f8420890830aad00a6017802b02a200a406f800f0c1e0fbc061862504523e442a982cf26b6098c168802d17d231540018e4718a500b6139802b8056037c2de85cd005a03e405c402d801e00ac62b80df188e08145f580c1026a007c1a785cf05a208ec35b865d1f32017c618810d098e305a015c02d066a163c015402d8b6e037c2de85cd005a0a0c00786110c120baa016c611001e182417580e48057003c1614029805e4f0c014801f0056011c1bc4029803e00ac014803501be03dc05a802f00ee011c1a7800f0822101c066858f040200b480981d32236029a016c0df01ee011c00f834f001e0174097866d18b630d40968c048053007c7c980b501be0d3c00786111e9206342b781d3005201140838ebb182100ae00f8f9306e2183c2e7810f001e182400f83710b3e159405a80df01ee011c1a7802f098200ac62d8c49186a0814016911b03a60162015c00f003e0dc4161802f02963e4c304859f1006088c05a8c5f0c1e16e42dd802b023214143688a3103a100ae06f80f7003e0d3c097866d005600b45fd412f81be03dc00f834f001e31746258c37180e0814016812d83b6446a08cc00f003e0dc4161802f02963e4c304859f1006037c07b80b5069e183c2e78043065a1414178884708ee0464644828b186d04661e881f4816b00bc0a58077008e007c1a785b90b9e2fbc5f883d105f2155411380b508222fcca60839707360e645ef8bed00860cb40908be0821f1acc7a483c12991041e0078c1281bf007c06f8411005e0f842dc814f278e0e72072c5cd0151037e00f802f0982003c30886090b3e15247c785651eba42b40fb805904ee30ba02cc5cd0b9e37b417980588187189411482d681730a3c6334059a6560392023c457005d007e01784570172007c002804706b60d8c02c840b190502e600f8005008e0d6c01785cf0b9a458c22b8c1d022631aa023c01f008e041c0874047803e001400786090b3e2fcc1ab835d17de03ac5f6401f97ea00bc22b80050b9e007c0234059800a173c023c327008d007e0028047190a173c584860f003e00141ac802f0c1e16ec645840b075201640968e2280b3163c01783e10b6e0c54071918c805f16dc2dd802f08b9011e316836106b631ea017c60f0c12140406180b9025e046409e858f008e037c1ef802f0b9a0d22017c0050b9a173c1a6851f0a7a00bc1b0916302263062017c0c10096173463f8c4f192600bc10a8c7704e60a4c147810d05a2016209ec119001e18442e782fb1e9e4a340da8c0f016e308a061c119000a04bc05c83f1001e18442e78c6106b6030c62d832705f61de4a32840b036a02da06fcc91001e318c08c8005025e02e42e7836106b632046438327076e0f7c3bc93cb072e102c6058c3f01ee037a08cc5b70b7611741b580b8808f02e4023836b02a5011e002812f0c1e18242e685cf18e214041b0835b047a31a463580470231037e1d680de825f02e40838bf5021f003c5f386110b9a173c5f080db25f2421c5ef81ff17c6076c614836d081e0012083c13d17d102e608380b917e9041e05c800f0c12167c2db85bb18be043c6458107001e1734002815306ce31846488c7118fe0f34149812f005e09cc627814518ed054e2db85bb08b905160a2820703760c0209ac00f188e06ec62b410f801e040405c918d01922c3a083c35f18fe03ac22e40c98226308a063c5350a9902e600780b9018e317c0648be68173308406d85cf020e4cec05c4107822631ba05cc00f0c1e18442e685cf210e4be46378c39078a07fc14b80b91bd9031e2e780c718062f8407a800f02262c3a063c10f020e13bc09a870f0e22197434580c7021a04fc0af40c786c6001400785b70b9e16ec22e815318aa3054a2780db210e00bc0638c2e82a7003c30486110b9a0a5c149827305d5041e00783630c12167c2db85cd0b9e16ec631815318e61174149812f04c6041c6128c51210e0d9461f415398e6044c612410f801e1734168810f18c631cc147827305a631e2087c2d10c12183c27e85cd0b9e13bc03e81350e1e19746018363000a152408783630b9e01f405d85cd00be5014a26826102761b1c5e681dd27c904f60898be0826b13bc1e685cf07f60fe41a7836306ba0e5ca1c410f821a11a411a40f781ee043c5f181bb1855043e0de8d5681ef003c5f38c2d0372310a063c1bd2779030e0078be706c2316205bc0050b9e02fca2240a798ca003c62c8c5b185a35cc621405d801e030405b8c00806b01745f6803517c50176017802d1865003e061800f0b72031c07b80a700ba030c0848101001e183c30485cd0b9e0d2c1a38457000a090c280818d0b363a248b18c3d0f8a1e9c6838375189d03de02e8101001e) (ReplayFast.packedGroup 6 0x25840238059273a42e451d8047000a016485c8255150e093c23580f32401016e2ba90a280b342e402c8a93008e001401a89cd001e28ec322846b150e12e42a2833a80b3011c00290b9152628ec35f859905222a1a023c00521723db453a403f818a0b7a01ac04700b2108c01a84b7007e413a02cc047000a016413780be80b33ae40a493db14e9011e01a89ef000a00ac0a48267008e11ac1578bcf27a201c2023c14904ce3ae454992cd147500d633a8149000a00d4023819902fa0164235945f150d01660cc817d04ce052402c912d152501660cc817d02923ac43b48eb70f9e49745438a6914ea0fcc1c0873d0055011e1338149008e42e45494047800a016401a804700b60e04015405b88d63ac43b38e430e7a2b4ca0f4059806a052485c8a86808f058400780bf04ce052472482a3277629d40238d8f0055011e75887671c86133a01ac00f0c860a8c30a806302fa2ff40a48005006a517c53a403588ca1f3a017c46d000900ae02c802b1c820692015c059006a00ac5e08047243e151c4d4805f005d00ae02c802b008e00d402d89ad243e072c4a881c723ba40341368efc80b700ac01a818300b601ac0b79271247d01ae03b806b0a920012035c05b006a21ec01580590102063c7f2806b0ced020601a8fdb02ea2e7a03bc05b030600d4541802b00b201dc3829317034901de01a805900d727bc73d405b830600bc015804700b2487c0e58547034a17f402d8a81013a4c047b18ab080b70164023921f0056092c08e8a36805f00ac023803500b200bc590921f1492151c58e8b1f049625ca015c05900b627bc015405f94fe00e45df405b805e016c58e800f005e01642af805f1605016e007803500b2016c5e0855f1702017e01b824080b7016402f8047243e016c0358547177e2a042af81b71ec62dfa02dc05900be016c035c00f00b226a42af89910502090202dc04700b2487c02d8039146d017e1bf81a480b70164023921f217e0aac2ec878d1d56130439c803914fe157c5324047808e2454023803500b201b405e802f11c6072c0d285fd0a96151c0b38917261e142402d40458626001201ac035008a021c35f8ad7010e1da417981a50bfa01da01ac03500be052404387690c9e016414889d680bf01140438771217e2b5a023c047000a017c0358fc5033205f413f804480d70204035805e8103017c0a480470206021c3b48eb7000a358c13091f702fa06647e2899a80bf011c002854b005e0202023c05900be0a44023808d178200bc5908a19135a015c17a408d88e2016427680fb005e36440aa8aa080bf011c017805f01030554590405f80b213b407d847105e606942fe8eb11b221da402f80779ae22b2202fc47100bd01ae6b18b9a80bf4f6c5cd404780b2011c31d810d00be13e40f0405f80b220fc023c10d01ea016431d834f005e011c02b801508ce01760aa8054808f266c4d48467008d0056654910100d201ac5749147002a0284a0e4059805e0a7c02e805902b62eda02cc0590c72162402f86bd0d9201640e581a500ba414402e815b14f9017e751820f0306254202ec059005e2c742a38b1f00ba292402f897304963d7c15e855f0d86105c5818747274e0c343f5405f805e01540178059163a51dc2a5800502ea25ca02ec02f00b2151c58f8b1d039606942fe9477163625cc05689e515422c7431c80130a96162402a800514023d5202cc02f00b22c6c59093bb00aa2c740228ebf0026279202cc15b177603ec2fa815b0d7e0aba01ac33d008900be02e8011006a099c0d28059005e06640be946703850166008803504ce017c0d2402f805e3d8c03b402f80b200bc0088035010e099c0d285fd0ed22edc6b8808c80ef004401a8267034a2cf48ac405980b20176008803504ce069402e92c300bf3ccc56b405d802200d413381a51e66275a02cc02f002200d413381a50ba6004c0d680590306077a02cc011006a2b5c127822e808f3d544b24035935a00d40238bfd001e00d45e08adb008e0a8c1278b9f0a2a09045c040479776011c0ab806c808f00d46cf802e806b2b6c5e0803502de28642b081851e5208343614035943200bc56d80471782061479486c30e8e1abc5e085ed1432350c4d68035205d011e56d92b9079e2f02017c011005e01145418bc11fb62e7c12680471776017450c8059000a040c2fe84c91ae22e043a684070a92477c4d6878102dd01762b0818504be1b1c02c926f0205016610483131b41011e0088b9f150609347ed8047143215840c2825f14961b0c1898747000a41c42a4816e808f00445418ea30d861b143a3871f03e227045c0402f805e01160a490b914fd00be0088a83178200bc1518bc10c8226b47af86c717fa4ae43c28fc116562e02017c011150628640c2802f135a497436187470d5e01146508004808b06141768b81006b102c04a402f8022286454192b90ac226b4125816f005e185c2f2810305da0b645c0402f9fca050a016c18126ed00ae5be83090ac227f200fc0c5027e0b7a007c01f005a011c015801f005e303401a8c0f0c22007c016800f0c1243b401a81ff008a17346f6831b016d00ae00f802b18de034c462801e80570014022835706ba31ac0158c68808f003c3048e7c808b007c01780d306ee007c03580c918e100be016800f0c12167a016c01f0c2200b4017818d0076))) (q (q (ReplayFast.packedGroup 6 0x4a8a0a4c00f155105160078a6c8287003c501413d801e2c2a09bc00f14f104d600789b48263003c4df412f801e283a096c00f144104ae00789e8824f003c516411f801e2a2a08ec00f172d03f60078a9881df003c5da40e7801e2b12070c00f13b902760078a3e8137003c4e74087801e25aa033c00f132d01760078942806b268c007c00f006a021c3b48eb700ba026c0cc405d810e1da475b805d002600dc00786e3159a4eec05f82ae80bf43b4731812680bb017404e817f00ce0bcc02f91f305b90276033818d0332003c50589831eda18fc202800480cf06340cc8fc50be2153402fc067010e1da475b904100be142c04e802b1a3e17b40358417010e0bcc3b38e430ed21cac75b800f1c92251422c405f81c2079c070850b1a3e02742f6806b082e039c4f7805e81cf142c01582f3010e003c2768b871c910386070850b013a00ac68f82f30bda01ac20b80870ece390c3b4872b1d6e003c7248199128a0c92070c50b013a17b403585830332424ca07863f24824da204dc17d04c101d626080618cde00aa02ec05d001e0cf44b4405d801e42e44aa400f829201d40a480e1010e1da4030817d1d6e003ca33805c80c3003c0cc405d9e522af2007c0ef006e03bc0a48061010e1da40be9469061a01742f8809b03d607942a681c1281e06a4007409b80ba17c4a624075802603ba030c0ef0292004c030805d01de17c4162805d000a052404387690e3217c42a6940f071a00ac1f5809a80c3017407785f10546337407b83b31cbd01760a4827f01de01847e282f30292021c0c1805d03e602fc08e80e701f90176268814901de01740308075010a101c08f8fc505e604ac07ec0fd0055047e096918480c301740778149080e047c6a48243230a0184096c2b9044d047e08f84bb096e00ac095cfc5029217c4073809b80aa056c04d40e78bfe039a08fc4071f8a0bcc0a480870ed20f1418683cb0d5235c408ec6bf12c501767e282f30292021c3b38e430ed23adc077840713de017411b8243230a00ac2b2913b08b2060ca0f8f9e80bb052404387691d6e1b8c15781312776017207ec4b726f60592077cebf0292021c3b48eb701de1b8ca0c40ef84fe0522073c149026e021a02fc05f010d038604387690e323adc52b84af132900d685c84e30069019e2a48034805b18c472083ad0022151c016806717962874592891d1b2e16245434067805a390403e80bb02e900b6008845f00aa0ca42a38e4101c20eb405d818d0c62039c2c4802d141a095c4e4402d8ac208c43d7869d0dca00b4747806681cf004419485470bbe33e445a890d01fa46a42b0802b0e8a05b2070d2a708be060c1944097a336095401b8d35052a09ea049d4af054101fe03f8bad095e024c096407f81c22cbc04b802b070201fc512409795ce024c127813d17b617f4860407f83a606346d989b900fe2b9c03686e31d16047425c8093027a2f6c2fe875d023e29dc5c78005012e015c1728c9a80ff2b9c097802b0246039c512811d01c22cbc68b812b27e612e479689ef082600145c78d8700fe348c09a830d06c22a9c64b80ef1f0e153209ad3f307e24062097c0e7144a04740708b2f27e60fc409e8bdb0bfa41a419f830d07520e9c5c740e7823a03845978ae7049e04f45ed888d054640841428a910562478c12e81230d7a15c4015409381c22cbc08e809317fa04744f78132812704740498ae7027a2f6c073802b0246478c15881011521039e08e80e1165e039c151813307123c1439b411d823a04d4036411d82022a4409e820b005610a45738bdb0562176c08e8143096a04ba0a1c005027a2b9c5ed8bad16e605a409784b7061d0476080813d15ce2f6c54885db0562082c015811d02de26e40cf80dc823b2b9c09e8bdb15220ac4127842910a649a2070cae7027a0384168811d17b5050601b84bf00e104f609e939d0c6a1f1c015814115cd04f609e8e7e82832eb42f38286827b04f42f38d951692032209ec88d0aea2bbc98a82bf0a9a037c13c40e185a23b7c57382d123c6046c9c48e7e812f01b47e280051372435c02b82911b660634088847715ce3c940918cae812b44e400d4093924e024c04a8ae70056181437181230d8a055434282e3165d025604984ed012e2b9c37186bd0ae203845484093924e2eb404984b315ce1b8c35e86c51e1e1a149c4815502362cbc80f8d1d012a07645124093924e00ac5738bad0dc6048c0aa84a70d7a2cbc0498f0f0c8610146138132826b055c5e6412fa3c61b8c08d86bd0cae1252096d0c315cd04760158073165d046601b8070822f0dcc20c81118de600aa087c10f0222045c0ea8dbf06b6370a08bcdf106b62cea088c10f06c20d5459d81d51b8d043e088810f03aa33541a98cd2822332f40ea8cd0821f32fc1a98cc4820f045c86b4103832a0de400240ab830a02aa007c00f059103ee00786b881f3003c72240f7801e40d2073c00f1b050396007854081bf003c6a240db801e35a2066c00f22e50326007848a818b003c21740c3801e3132060c00f0cc902fe00782408173003c19d40b7801e4cf205ac00f1b3502b600793fa814f003c7de409d801e436a04ac00f21b1023600783048103003c7d84077801e39ca038c00f0c2901ae00785ca80c7459c8ee80f280bf1da475b82fe80b349cc6a94047896e00aa01ac149006a) (ReplayFast.packedGroup 6 0x1c031854d003253143cf857302ee4612041c007010315140ba80bf0105004e0598099002612f42a2808081670264003801300fe454c18683a900060064a078167007a14242b082e700b90266003806301ee000c044807f00ce03a40168067219e33fc087406b8936073c3f481fd0762156a01ec00702ae019c05b807e8027000c01e800700260a3c04c403d800e00f40358164807b00f425e8ec31b71025e00381648107018c38d403d8112001c031806701063fcc04b85ff007a001c07b403d80fe00f401680b2807b00f432540b382ca3702041c0830113001c07b813281070c3400380670166020c07b80f08107022404140b3800e019c186807f098202cc2ff87ef28a216bc0b383a31b0102ce0318097209e4abc059408980c60224075904f012e382480840f180fe059ca2880030bfa30ec0c281268167108404b809f084e02ca04cc2c7015237fa031c549000e000c0b380131f8a0264099807f00ce03f42fe8062816f059473740078a9604c4095904f012e415441f8547000603fc0038e5b016e483a003c131077204ac07f904f000e025c89c905527da32cc08a80a501e20242003c131209e025c89c905527da04ac2a380ff1966000c41f8e5d000e483c1f08140825704ac098c0130bc204c412c4141816e025c7c8413182260f1a095c01100260a341dc4091a28e449c062864c8027004c048860b093a12e404b84bd0bfe04ac00885890262050c0a0815d254e27fc325414193c2279c0a04143871e240c32541418bfe192a098c0910c1604ac2c4801109723aba095c01302ca024425e80130266025c2ff849d22cd02468278ff30202024207ec0fd049604c208bc09f015a527a087c127023a00b48af410580ce430a037c50900de0c1a07bc06b003503a60a18a330239038e6d280d11a6502d602380af01690016199800481bf0d4400240db86ae001206cc3550009035e1ac800481a30d6c002405380a60012066c3610009015e02b80048193119c00240c786a60012062c3630009030622f8004816f11dc275402b892a00aa05ac497005502ce24c802a815f0e3401540ad89ba00aa04fc4e10055025e25a802a812712cc01540858bba3a7a038c329175d01be30292a480cf019c036c6f3094a00aa033c07f029602ec0a7860502b2057c0c18c750ad5017e0ad812a80b718e41bb80d329d61f4a006c9a5022e256a001c00d000500b61888004801b00b416085e9001a18cc2ba885d07fa344c02d886f054a05441bd83e7019a02cc24e93eb090a00ac06485c10f0a038c068805f0a960e2c081405f8bfe059c03f81650a1248e42b080e1172204ba016c6330232017c42e82fd000639043198d950059017e2f48002805b004c0a040038006177c12c80030a960014038805f1b2a00ac2ef800d0c661f4c5618067029a0fdc0368097010a062c08a802d064e02dc19580431fe215142cf83b5010100b60c6802d1c8202ec2ef800d08f63fec1ec8e9b08e602d40878939128224fc498893d08321484291845f00dd021602f859280e3365400185df020a09b4064406d81f64d3a033c05f07ea000a02fc011000500b60168d3280070034319800327ba2fe428140039c82003402f8019051e065c001405f8bce21742ba805f001a016c68981510a9a101c161821b210a0c8c18a405f801a059c02f8067028a01b406c828f0032050c96286c30e8e46a403f406d801a089202fc07f00be05940c180191c82065202fc07f0abe00340b3927b00fe01b47af805e80db01fc2af800d02ce142428b87471c8204d404384a92361017e794809c801b1d5c762805f043609f40368245006e34d400680b280db3b1402f821b0bca46e49bf80ad089e160202fcec504fa15ec319859f07fe1034841937e807b06140a140198032256498a82430c82017c2cf803d1931017e00c82a31a92090c2098a5f0442298200cc03d048619040498019007a2b3c979806b0c820a8c03884bf00da090c2a680df281e3be41c1828517a5006601e805f0546090c3208019010a01c41d58e5e803301ac01e82a3048619040da801910823414049cc990b3d017e151805f037d02162cf80c7020501b6035803d000a01fc151864100da458c074807101ea32a402b8035043a0c4c0be8d7f19ba0eec193406b80260a8c11c8381007a090c320931500d6167c2a68535233a020a035c03d0546190498a821f00d5020e210921280d73c347698785082900f698a803d00d6073404180af1a923f9a041cd490c4d01ae01e82a301ee352412181fb03ee297c02083b3211a15b201ec09f010a01ac12182a303f6020c40b931503ee03dc6a488230d6600f48468ed30a220304244856c80d7028c050809f00d60b3c0ce406b84860a8c07b8d490c82036c2088549010a073c2cf8551215a024c06b82a301060e0c175827504d601ac0628fd9097d036e06584d88127090c15180f700fe036c25c82e901ea024c80484d88127035c0f584530302019c18b8034810b090c32084110b3e41e404281c106422102007c00f012501fe007807e832f003c15a406d801e01b20cac00f0531063e0078b888303003c1194175801e08d20b7c00f17a905b6007868882cf003c0b74165801e37b20b0c00f0a19057e0078a4482b3003c37d4157801e20aa099c00f0265054e0078ad0829f003c95c414b801e)) (q (ReplayFast.packedGroup 6 0x4994000c617000200ac0e9824d04c602bc04a825b0d7a1b240598084811f06c4071402b84c6185c04482ad000209347c481d30bb2147c0c68969011e3a0c29085251ca2028c01581c51b76026401980fb205900ae156824d1f1225a413185fd0eb63534051811b0dca07540eb875f2232394c20b847909821274015408f8d961b3475b86d50dce353492e40018002098c0cf85d90c2e002605980dc8003025412685690bb20ab405280010012023c9f08f010d9a0624373868f28220b52052c2ad0ace15a42ec801fa0a21954366878d0dce3aac00f82d4807f142412682ad0bb209943c5813f0d961b3c3668eb70e9e1b9c7af852b05aa013c01f40a392aa025471d8968809301248e6402382e6008a050c2770045027608a80228137044c011407f813a008a038c271004501a61398022808f01fc011403b800e015201ac007064d009601094950051003e7c5803b001e0642010c0250042031406d8cea804b33b470c80d11c3d008667780d71c35003e0128021002e029400780d30196000c04b805f069a011c7698023020e001c1f48034808f026c038809d00d1004e0238012806b00a405480e11afe030405c84d7006900a60148e1b1c3e037c70b4029805238640638e14805300a406d8e12806b451c8a480db0c99007607780f1006a337a007c007002e0094052805f069a524408180d5019e003c2b780370319003e02f80a5004a0d3400780070136025c03894910206035420680cf0142163c13b85c5002e009400e9353014a028c0bd942515da05e2050c017004a00749a9809b0042039201ac0d91bf9003e05080210252025c052802500be0d340108007001e524401a40f1818e033466d40ef99b237e40688dfa806b0284081810b019e044c01a407d80fa0492076cdc901a23712075c0070a6503a60908f4e81cf000c00640e181520114059407d819201f2008c011080502c600880b08187004450240bf8022252205cc011147102de0088eae816b004469440b38022323a057c01113cd02a60088a34813f00449ba400f8fa6003a04ec289001d026e2f1800e8133178400740978c72003a04ac01112ed0156008805481270044165408980220b1a043c01111c9020e0088b2c81030044526407f80220a3203ac01112e901ce008897880e317ec007406d802224ca035c0111661016e008895c80730044552402f819200bc03e403181ae371a006c039001e00344db89bb006202f431c854b0b12030402d406380220b1c4a48e16801b00344cc8063137500360078033137600c405e800d081639a42a38ff721da419c081400d801e487c18680070019019e1d0811080c700e42af831702e100c6007854b000e269402280c9006100e600389a4806305a44b6401b803601b405d401b803600c40318011001e01c402a8a750a8e00e45d54063801e004431c80550b1205544854031933e006e031807d0062003c90f8011022217fc02a89ef003619dc2af815511f9006e007898f0a96151c00d89a0806300c4031807d0022003c02a80670abe27bc531898f0a8e00e45ba40678bfa1b0433b894e8063003c001854714f626945d9803103563d7a031c011065d01860088f5080b3001c02c40118022003a02fc547001d0176022813a80b7256c0228ee0807b016c007403589b6452406c91268067152c007402d805a00cc67580cd1c3500ce06380d919dd00b670b8ce901a2384a011c7b3001d006e2af801a801f001c007401b805a514200cc2510615004e05783c0801f003c082800302ae019c007875d1d1601fc1308183010d003e00781330026003c03f855f0032063c04980370171004e00c800f0026006c0734013801e000c009801b0239004e00780130037157c03f401380e604f2007c9ef0036000c009807f049e003c07792db008a3682007c01b049e27bc03f8605004600cc0b3937f281e07141bd80af001e0a6c26186db0dba1cbc3c6922908f9008e00d8013049e008c00c89ef00fe18140a982ab008a4b4c94040338bb2006c0198035276e3aaa01ac11b0982048c05a40338bb2006c12789ef053a1b5c36e8e8b0f1a116423f80751d55008e4f7801b002601fc2b08605025e1d8c02281628037006c05f803700fe1584070401b80fe158407080190292056c1574013800600f400c8037017e05bc01e8037017e004c0018019058e02a42a481670066101c011801b008e018404f8d4b00ba02b47ba8579039a08aa00dc1670036052404380390139006e0b3824f00fe142401a801b023e064c09b4035826a064c01a405d815e01845a88116807b000c009807f0a92059c01985090ac20384093816d0136017400dc253033e230c3c586cb09823404030401380fe158400d8003080e152400c8167024e059428485d900fe158402e80e1025e098417386bd061a4e9420c8012803701fc2b0803d0a8a02fc00d403d806e02fc08081748037017c0964013808e02bc1de4007800e00f400c80070102001c01e80370026018c210806b003602548a9831d01da34d474380c280d7001c00c803d831a004e003807f00c61084001806700d6004c186802d274e03a2009c06b012e001c03f8067002602242124013802601ac2a2800700fe000c05f8161013200f2035c0070106004c00d8037093602548a9806b088d02662b0805e8107020c009c01307e2) (q (ReplayFast.packedGroup 6 0x3a005c0010015004600380010012006c008806700150046060805f13de2f2a004c00500be27bc00380030176006c004807f001b0174000800d1c4a255a004c001002100160038055000a0024019804504050026000805f00e50016000805f0105000600380150026002402a8005095e3a8c36186c50e9e1c7c0038055000601ac0008033033e177400c4015800e025c004805500260014040807f010e03d400b803300ae005405b40198a5214b42d78439018e10f2004c013000a000c00c801d00fe2a4c2ee819f0011007600c8003000a05544944019800e006c257800500323adc38c8ea304ba1b8c2d98439147601fc00e40198002176400287890c3a0aac00c807f11d5007600b8248803305541244013800a039c00c895500fe004c05e4019812a00049dc9218800b012c00280330a1201141734005804202f400b80050c0a00cc022913f0e921c7c00e85b30875001601080bd0006003400f8033000217642848045019210fc38e87170e8e1d3c72185190a4e14a40c380052502006430e40218006003400085d90bfa01fc6b887890169007e0198045003e453400085dd0a121d343c4852706620dcc04c841720a6117200fc0450a12000c006818301450076022843b014a4a0200bc0330191004e0aa8094801f056c5e5400b80be2a3a000c033000e000400f800f002e011c08680510c2e17f42b28013129e1eac4aa804513da25348c0801d004603a41958043001624bc07983070042102c05d400b821a074c334800a8047253c2fe89ed129a011430b81030816254c0608062803b147c2b28fb5031a423401181d31026009c2928669008234fa009c01f001e005c28f80510c2e004c7da8023020606ec2cd801c8027159428f801f0002003c00b808b00a2185c071859b0206008419380f30026091405980890049008e02891a1011200b40708de501a2379a010c0ed018a00c2009c5652302007c007801700a2185c044802302060084186832b1f6a02a402181830fd6004c07687490942106406290b48047007c30b80890a3e003c00b805107e2166c20580bb004600b430c80e1015202e41e580c109ed008e02894911f6a023a00bc51f0066159400f800f00a2419c04b81f90aaa15642cf85c7009207a4023809b091a0242007c0330aca147c00f800f008e419c04b861703f215542ac859f0a1e085c9a7809b013a28540f1400f8aca185c000801f001e00cc00b80230112147c2b280f3017e204c67581b10075008e04b803d0b3e398404480bf0051005e019800f003e025c2b28017007a167c7308617011200a40c180b2802f003c00f80010a3e185c2b28017010203cc40981b1011223ac01f40178306003e00b8033003e003c30b818d0a3e46842b2881320fe02240168cf1000e038200bc01f008e00cc04c809d0a3e33140158cbf0362008c0638017197a001c053401f8a3e159403f801f005e00cc01c818d0716013405e8065006e063406680c501a236fc076859b199a42b42ac83a90069013628f801f006600bc1c5818d00fe032402c804d019a03446ae80eb1b7d013600f802f0066032402c85650a3e0e2c0c68039006f0284015402f8066007c03f851f005e01940c680370716371a01bc525014236a2017c01f0aca00e40c6802f006e015c662817f2831012604b809903f202342cf809f069900de017801f0bfa24c40378968805f007c0c685650072147c1c5802f055602bc6e38cc501b2015c03680ab012900be28f838b0aca00e401b8057005d00de67d8cef0a4a01c4667402f8a3e0e2c0c685650072014c034851f0042386c6de859b0a4a37dc6f18f07215a37ba00fc51f0aca00cc00f8039006e01240fc800720ce15542e285c70a1e01dc9a780691f4200bc0cd8e1d00ae01341558e211c3e051c03e404d80aa030c0b440498aca00e400f80330092015c0268cfb0a4a0284667404b800e006a024c565000200dc01c801f0066074c05080490192012c0278ed91aed013e03f804f019a03446b380eb1bc9013e0348cc88097185c00380608093159401b85690ace02840248525009e00e400f803303a6333c02980d7091e166c6e882df056601a46f14049806e15942b48567000200e400f803303a6147c30b8cfb0096014c02d8de9009202c470d8619055638c426980ad049e001c03a87c900c1016e03894711c3637f415982de809300e40e980970c2e3b646fa8079039a01242cd8dfd05be04e415980931c350126081859f00923dd46e3813905ee45a201cc03300fe025c78b94930b3d00de2b2801f006e055401c40378aca007c0198097000e046424e8037008a006a01bc037019210fc38e87470fd6055402d40378a120b9c4b1401f80fe092403f8813003e155c2ac80330b8e171407c807b013200dc22e882302120f9c7ba401f838a02f400f82ab02d5007e00f8086809b001c064801a807f33ac01dc525199100ae65b8525197d007e28481831e521b0c3a380850a3100062b385690bb20004015803b055a00fc026819f003d00ee2fe800100760af40f686bd0dc6016a01dc03b00560004065852509e61ff2065c509049a1764065852b0ea2195413440cb8a12067c0d08033008a013420d841d049a028c0c382ef0d4a072412e86bd1e1e504c02d40a58c0a10d4170825c814707bc92e4085800e00cc02280548057) (ReplayFast.packedGroup 2 0x33000a0004004800b001e000c03f804b00be0034003948e801f001c0058009064e03d400d84af008a017405e8007003603246bf400b8016000400881550009002e03f8003001600140008ea30d7a1b2402f905117b1002600080050012003c03f81550023017c492400f80120004002801100be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30424 : (runProg 6 (evenMask 217) (s30424,get4 s30424 0) p30424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h16 h26 h28 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h114 h116 h117 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4371 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,(R Z5262 u114 114),Z1129,Z1129⟩,⟨(R u120 Z2062 120),Z6058,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7737 u28 28) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z270,(R Z4651 u114 114),Z270,Z270⟩,⟨(R u75 Z1386 75),Z5483,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2319,Z6618,Z2319,Z2319⟩,Z3454⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4852,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u65 Z1695 65),Z5598,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6878 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3663⟩,⟨⟨Z877,(R Z5128 u84 84),Z877,Z877⟩,⟨(R Z1895 u53 53),Z5730,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2862 117),(R Z7153 u10 10),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4420 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6150 u10 10),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3235 u64 64),Z7788,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4758 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1472 u30 30),(R Z5513 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2354 62),(R (R Z6738 u10 10) u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3517⟩,⟨⟨(R u14 Z606 14),Z4887,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1751,Z5630,Z1751,Z1751⟩,⟨Z2626,(R Z6922 u28 28),Z2626,Z2626⟩,Z3715⟩,⟨⟨Z932,(R Z5152 u84 84),Z932,Z932⟩,⟨Z1937,Z5767,Z1937,Z1937⟩,⟨(R u57 Z2938 57),(R Z7366 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4027 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4472,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1222,(R Z5430 u93 93),Z1222,Z1222⟩,⟨Z2171,Z6398,Z2171,Z2171⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z340 7),Z4783,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1597,(R Z5535 u93 93),Z1597,Z1597⟩,⟨Z2401,Z6800,Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u7 Z719 7),(R Z5068 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1792,Z5661,Z1792,Z1792⟩,⟨Z2656,(R Z7054 u10 10),Z2656,Z2656⟩,Z3775⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5208 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1974 u118 118),(R Z5826 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2956 121),Z7541,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨Z185,Z4563,Z185,Z185⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z5453,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2254,(R Z6518 u108 108),Z2254,Z2254⟩,Z3357⟩,⟨⟨(R u65 Z422 65),Z4828,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1643,(R Z5567 u93 93),Z1643,Z1643⟩,⟨(R u107 Z2440 107),(R Z6840 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3613⟩,⟨⟨Z811,(R (R Z5104 u84 84) u93 93),Z811,Z811⟩,⟨Z1833,Z5692,Z1833,Z1833⟩,⟨(R u62 Z2790 62),(R Z7094 u10 10),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3837⟩,⟨⟨(R Z1101 u30 30),Z5236,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),(R Z5958 u10 10),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4383 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1139 7),Z5270,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,Z6082,Z2069,Z2069⟩,⟨(R u126 Z3200 126),(R (R Z7744 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4671,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1430,Z5489,Z1430,Z1430⟩,⟨Z2326,Z6654,Z2326,Z2326⟩,Z3471⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4861,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u65 Z1703 65),Z5603,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R Z6888 u10 10),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3677⟩,⟨⟨Z887,(R Z5133 u84 84),Z887,Z887⟩,⟨Z1902,Z5736,Z1902,Z1902⟩,⟨Z2868,(R Z7310 u28 28),Z2868,Z2868⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4431,Z35,Z35⟩,⟨(R u71 Z1175 71),Z5305,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6274,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3259 u125 125),Z7802,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4763 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1554,(R Z5519 u93 93),Z1554,Z1554⟩,⟨(R u62 Z2362 62),(R (R Z6744 u10 10) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3525⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4893 u114 114),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1761 u114 114),Z5636,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2635 u52 52),(R Z6949 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3733⟩,⟨⟨Z942,(R (R Z5166 u84 84) u114 114),Z942,Z942⟩,⟨Z1951,Z5773,Z1951,Z1951⟩,⟨(R u57 Z2942 57),(R Z7497 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1229 u84 84),Z5435,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2186 u108 108),Z6422,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3321⟩,⟨⟨(R u7 Z344 7),Z4812,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1602 u93 93),(R Z5543 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2426 u43 43),Z6809,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),(R Z5089 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),(R Z5666 u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7059 u10 10),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3782⟩,⟨⟨(R Z1046 u53 53),Z5212,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),Z5837,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z7557 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4572,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5458 u114 114),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2258,(R Z6538 u28 28),Z2258,Z2258⟩,Z3375⟩,⟨⟨(R u65 Z430 65),Z4836,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1655 u80 80),(R (R Z5576 u93 93) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2446 107),Z6848,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3619⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5109 u84 84) u93 93) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5700,Z1848,Z1848⟩,⟨Z2843,(R (R Z7108 u10 10) u28 28),Z2843,Z2843⟩,Z3859⟩,⟨⟨Z1105,Z5245,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5990 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),(R Z7614 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4395 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),Z5276,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2075 120),(R Z6118 u10 10),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3206 126),(R (R Z7759 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4704,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1443 u90 90),(R Z5497 u114 114),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2339,(R Z6690 u108 108),Z2339,Z2339⟩,Z3498⟩,⟨⟨(R u75 Z574 75),Z4867,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1724,Z5610,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6892 u10 10),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3692⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5140 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1911 117),(R Z5742 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7333 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4443,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R Z5419 u93 93),Z1193,Z1193⟩,⟨(R u121 Z2128 121),Z6366,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),(R Z7827 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4772,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1566,(R Z5524 u93 93),Z1566,Z1566⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6769 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3534⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5059 u84 84) u93 93),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1765,(R Z5642 u114 114),Z1765,Z1765⟩,⟨(R u116 Z2642 116),(R Z6961 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3741⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5172 u84 84) u114 114),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z7515,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨Z141,Z4511,Z141,Z141⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5442,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6438,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3328⟩,⟨⟨(R u71 Z366 71),(R Z4816 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1606,(R Z5549 u93 93),Z1606,Z1606⟩,⟨Z2431,Z6821,Z2431,Z2431⟩,Z3579⟩,⟨⟨(R u71 Z751 71),(R Z5094 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z5680,Z1819,Z1819⟩,⟨(R u117 Z2758 117),(R Z7063 u10 10),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3792⟩,⟨⟨(R Z1070 u93 93),Z5221,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z5845,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z7584 u108 108),Z3018,Z3018⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4623,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,Z5465,Z1372,Z1372⟩,⟨Z2262,(R (R Z6554 u28 28) u108 108),Z2262,Z2262⟩,Z3386⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4841,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1659,Z5587,Z1659,Z1659⟩,⟨(R u16 Z2461 16),Z6856,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3641⟩,⟨⟨(R u65 Z849 65),(R Z5117 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1856 116),Z5710,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2851 u53 53),(R (R Z7128 u10 10) u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3864⟩,⟨⟨Z1114,Z5251,Z1114,Z1114⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨Z3071,Z7660,Z3071,Z3071⟩,Z4339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4403 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),Z5290,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z6138 u10 10),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z7777,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4754 u84 84) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1461,Z5508,Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R Z6732 u10 10),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3505⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4881,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1734,Z5616,Z1734,Z1734⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6896 u10 10),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3708⟩,⟨⟨Z919,(R Z5147 u84 84),Z919,Z919⟩,⟨Z1925,Z5761,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7354 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z4003⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1206 u56 56),(R Z5424 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2159 u10 10) u58 58),Z6382,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7845 u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4777,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1585,(R Z5530 u93 93),Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6795,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548⟩,⟨⟨Z705,(R Z5063 u84 84),Z705,Z705⟩,⟨Z1788,Z5655,Z1788,Z1788⟩,⟨(R u116 Z2647 116),(R Z6995 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3756⟩,⟨⟨Z973,(R (R Z5181 u84 84) u114 114),Z973,Z973⟩,⟨Z1965,Z5818,Z1965,Z1965⟩,⟨(R u121 Z2951 121),(R Z7526 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4149 u84 84)⟩⟩,⟨⟨⟨Z162,Z4547,Z162,Z162⟩,⟨(R (R Z1282 u90 90) u93 93),Z5447,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6502,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,Z3351⟩,⟨⟨Z387,(R Z4821 u93 93),Z387,Z387⟩,⟨Z1634,(R Z5561 u93 93),Z1634,Z1634⟩,⟨Z2435,Z6831,Z2435,Z2435⟩,Z3594⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z5100 u84 84),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1825,Z5686,Z1825,Z1825⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7085 u10 10) u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3825⟩,⟨⟨Z1086,(R Z5228 u93 93),Z1086,Z1086⟩,⟨(R u7 Z1996 7),(R Z5856 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),(R Z7591 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4643,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1378,Z5471,Z1378,Z1378⟩,⟨Z2308,Z6590,Z2308,Z2308⟩,Z3446⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4847,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1672 1),(R Z5592 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z6864,Z2482,Z2482⟩,Z3647⟩,⟨⟨(R u65 Z856 65),(R Z5122 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u108 108),Z5716,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z7141 u10 10) u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3874⟩,⟨⟨(R Z1125 u118 118),Z5257,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2054 u56 56),(R Z6030 u10 10),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7705,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4347 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4372 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),(R Z6062 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 Z3181 62),(R Z7741 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z285,Z4656,Z285,Z285⟩,⟨Z1389,Z5486,Z1389,Z1389⟩,⟨Z2320,Z6634,Z2320,Z2320⟩,Z3455⟩,⟨⟨(R u75 Z531 75),(R Z4853 u114 114),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u65 Z1698 65),Z5600,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6880 u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3665⟩,⟨⟨(R u26 Z879 26),(R Z5130 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1897 u53 53),Z5731,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2863 117),(R (R Z7154 u10 10) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z5297,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R (R Z6154 u10 10) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3255,(R Z7791 u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z321 71),(R Z4760 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1541 126),(R Z5514 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2356 62),(R Z6739 u10 10),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3519⟩,⟨⟨(R u14 Z609 14),Z4888,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1753,Z5631,Z1753,Z1753⟩,⟨Z2631,(R Z6928 u108 108),Z2631,Z2631⟩,Z3725⟩,⟨⟨Z935,(R Z5155 u84 84),Z935,Z935⟩,⟨Z1943,(R Z5768 u114 114),Z1943,Z1943⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4484,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1223 120),Z5431,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,Z6406,Z2180,Z2180⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z341 7),(R Z4799 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1598,(R (R Z5536 u93 93) u114 114),Z1598,Z1598⟩,⟨Z2404,Z6801,Z2404,Z2404⟩,Z3568⟩,⟨⟨(R u7 Z720 7),(R Z5071 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1793 107),Z5662,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2658,(R Z7055 u10 10),Z2658,Z2658⟩,Z3776⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5209,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1975 u118 118),(R Z5827 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2957 121),(R Z7542 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4564,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1341,Z5454,Z1341,Z1341⟩,⟨Z2255,Z6522,Z2255,Z2255⟩,Z3359⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4830,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1650,(R Z5570 u93 93),Z1650,Z1650⟩,⟨Z2441,(R Z6841 u28 28),Z2441,Z2441⟩,Z3614⟩,⟨⟨(R u1 Z814 1),(R (R Z5105 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R Z5693 u114 114),Z1836,Z1836⟩,⟨(R u62 Z2792 62),(R Z7096 u10 10),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3840⟩,⟨⟨(R Z1102 u30 30),Z5237,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),Z5974,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),(R Z7601 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4384 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1141 7),(R Z5271 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2070 120),Z6090,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3202 126),(R Z7749 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4687 u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1439,Z5492,Z1439,Z1439⟩,⟨Z2332,(R Z6674 u108 108),Z2332,Z2332⟩,Z3472⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4862 u114 114),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1706,Z5606,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6889 u10 10),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5136 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1903 117),Z5737,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2869,(R Z7316 u108 108),Z2869,Z2869⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1177,Z5306,Z1177,Z1177⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6350,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3260 u125 125),(R Z7808 u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4766 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1557,(R Z5520 u93 93),Z1557,Z1557⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6745 u10 10),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3528⟩,⟨⟨(R Z647 u78 78),Z4896,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1762 u114 114),Z5637,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2637 u52 52),Z6952,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3735⟩,⟨⟨Z943,(R Z5167 u84 84),Z943,Z943⟩,⟨Z1952,(R Z5774 u114 114),Z1952,Z1952⟩,⟨(R u57 Z2943 57),Z7506,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4492 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,Z5436,Z1235,Z1235⟩,⟨Z2187,Z6426,Z2187,Z2187⟩,Z3322⟩,⟨⟨(R u71 Z361 71),(R Z4813 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1603 u93 93),(R Z5544 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2427 u43 43),Z6810,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3574⟩,⟨⟨(R u71 Z746 71),(R Z5090 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),Z5667,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7060 u10 10),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3783⟩,⟨⟨(R Z1049 u53 53),Z5214,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),(R Z5838 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7568 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4583,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨Z2259,(R Z6542 u28 28),Z2259,Z2259⟩,Z3382⟩,⟨⟨(R u65 Z431 65),Z4837,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1656 u80 80),(R Z5579 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2451,Z6849,Z2451,Z2451⟩,Z3620⟩,⟨⟨(R u65 Z843 65),(R (R Z5113 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1850 116),Z5701,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7114 u10 10) u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3860⟩,⟨⟨Z1108,Z5247,Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z5994,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7623 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4396 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2076 120),(R Z6126 u10 10),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3209 126),Z7769,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4731,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5498 u114 114),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),(R Z6698 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3500⟩,⟨⟨(R u75 Z575 75),Z4876,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1726,(R Z5611 u114 114),Z1726,Z1726⟩,⟨Z2579,(R Z6893 u10 10),Z2579,Z2579⟩,Z3694⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5141 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u117 Z1914 117),Z5745,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2912 120),(R Z7339 u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4444,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,(R Z5420 u93 93),Z1203,Z1203⟩,⟨Z2136,Z6370,Z2136,Z2136⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7829 u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4773,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1569,(R Z5525 u93 93),Z1569,Z1569⟩,⟨(R u126 Z2377 126),Z6770,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5060 u84 84),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1768,Z5645,Z1768,Z1768⟩,⟨(R u116 Z2643 116),(R Z6972 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3750⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5173 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1959,Z5782,Z1959,Z1959⟩,⟨(R u57 Z2947 57),Z7516,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨Z159,Z4512,Z159,Z159⟩,⟨(R u57 Z1248 57),Z5443,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6454 u28 28),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3333⟩,⟨⟨(R u71 Z367 71),(R Z4818 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u16 Z1614 16),(R Z5550 u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2432 107),Z6822,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3589⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5095 u84 84),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1820,(R Z5681 u114 114),Z1820,Z1820⟩,⟨(R u117 Z2761 117),(R (R Z7064 u10 10) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3821⟩,⟨⟨Z1076,(R Z5223 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5846,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R Z7588 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4624,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u75 Z1373 75),Z5466,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2264 u43 43),(R Z6558 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3388⟩,⟨⟨(R Z488 u78 78),Z4842,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u1 Z1663 1),Z5588,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u16 Z2463 16),Z6858,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3642⟩,⟨⟨(R u65 Z851 65),(R Z5119 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,(R Z5711 u114 114),Z1857,Z1857⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z7129 u10 10) u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3866⟩,⟨⟨Z1116,(R Z5252 u114 114),Z1116,Z1116⟩,⟨Z2041,Z6010,Z2041,Z2041⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7663 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4415 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),Z5291,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),(R Z6139 u10 10),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3232 u64 64),(R Z7778 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4755 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1469 u30 30),(R Z5509 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),(R Z6734 u10 10),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3506⟩,⟨⟨Z599,Z4882,Z599,Z599⟩,⟨Z1740,Z5625,Z1740,Z1740⟩,⟨(R Z2585 u58 58),(R (R Z6897 u10 10) u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3710⟩,⟨⟨Z922,(R Z5149 u84 84),Z922,Z922⟩,⟨Z1928,(R Z5762 u114 114),Z1928,Z1928⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7355 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4011⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1207 u56 56),(R (R Z5425 u93 93) u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2160 u10 10) u58 58),Z6383,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z337 7),(R Z4778 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1586,(R Z5531 u93 93),Z1586,Z1586⟩,⟨(R u126 Z2388 126),(R Z6796 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5065 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1789 u43 43),Z5656,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2648 116),(R Z6996 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3759⟩,⟨⟨Z976,(R (R Z5182 u84 84) u114 114),Z976,Z976⟩,⟨Z1968,Z5821,Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z7532,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z163,Z4559,Z163,Z163⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5448 u114 114),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6506,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3352⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4824 u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1637,(R Z5564 u93 93),Z1637,Z1637⟩,⟨Z2437,Z6832,Z2437,Z2437⟩,Z3595⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5101 u84 84),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1827,(R Z5687 u114 114),Z1827,Z1827⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7087 u10 10),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3830⟩,⟨⟨Z1088,(R (R Z5229 u93 93) u114 114),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z5862 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R Z7592 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u75 Z1379 75),Z5472,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2310,Z6602,Z2310,Z2310⟩,Z3447⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4848,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1689 65),Z5593,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2488,(R Z6865 u108 108),Z2488,Z2488⟩,Z3649⟩,⟨⟨Z859,(R Z5125 u84 84),Z859,Z859⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨(R u120 Z2856 120),(R Z7145 u10 10),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3875⟩,⟨⟨(R Z1126 u118 118),Z5258,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2055 u56 56),Z6046,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3120 u108 108),(R Z7708 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4348 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4376 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),Z5267,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,Z6074,Z2067,Z2067⟩,⟨(R u62 Z3191 62),(R Z7742 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z289,Z4667,Z289,Z289⟩,⟨Z1426,Z5487,Z1426,Z1426⟩,⟨Z2323,(R Z6638 u108 108),Z2323,Z2323⟩,Z3456⟩,⟨⟨(R u107 (R u75 Z532 75) 107),Z4857,(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R u65 Z1700 65),Z5601,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6885 u10 10),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3670⟩,⟨⟨(R u26 Z882 26),(R Z5131 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1899,(R Z5732 u114 114),Z1899,Z1899⟩,⟨(R u117 Z2864 117),(R Z7158 u10 10),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4427,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),(R Z5301 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z6158 u10 10),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,Z7798,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z322 71),(R Z4761 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R Z5515 u93 93) u114 114),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6740 u10 10),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3521⟩,⟨⟨Z625,(R Z4889 u114 114),Z625,Z625⟩,⟨Z1756,(R Z5632 u114 114),Z1756,Z1756⟩,⟨Z2632,Z6946,Z2632,Z2632⟩,Z3727⟩,⟨⟨Z938,(R Z5156 u84 84),Z938,Z938⟩,⟨Z1948,Z5769,Z1948,Z1948⟩,⟨(R u57 Z2940 57),Z7494,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4485,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1224 120),Z5432,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2183 u108 108),(R Z6410 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3318⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4800,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1600 u93 93),(R Z5540 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2415,(R Z6802 u108 108),Z2415,Z2415⟩,Z3569⟩,⟨⟨(R u7 Z725 7),(R Z5072 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1796 107),Z5664,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2665,(R Z7057 u10 10),Z2665,Z2665⟩,Z3778⟩,⟨⟨Z1023,Z5210,Z1023,Z1023⟩,⟨(R Z1976 u118 118),Z5830,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2961 121),Z7547,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4567 u114 114),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1363 u28 28),Z5456,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z6530,Z2256,Z2256⟩,Z3372⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4832 u114 114),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1653 u80 80),(R Z5571 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2443,(R Z6843 u28 28),Z2443,Z2443⟩,Z3615⟩,⟨⟨(R u1 Z817 1),(R (R Z5107 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,(R Z5696 u114 114),Z1845,Z1845⟩,⟨Z2825,(R (R Z7097 u10 10) u28 28),Z2825,Z2825⟩,Z3854⟩,⟨⟨Z1103,Z5239,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5978,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),Z7605,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4391 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1143 7),Z5272,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2072 120),Z6098,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3203 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4688 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5493,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2334,Z6678,Z2334,Z2334⟩,Z3489⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨Z1712,Z5607,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z6890 u10 10),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5137 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1905 117),(R Z5738 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7322 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4439,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6358,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3261 u125 125),(R Z7814 u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4767 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1560,(R Z5521 u93 93),Z1560,Z1560⟩,⟨(R u62 Z2365 62),(R Z6747 u10 10),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3530⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4903,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1763 u114 114),(R Z5638 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2638 u52 52),Z6953,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3737⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5170 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1954,(R Z5777 u114 114),Z1954,Z1954⟩,⟨(R u57 Z2944 57),(R Z7512 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4493,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5437 u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2188 u108 108),Z6430,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3325⟩,⟨⟨(R u71 Z363 71),(R Z4814 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1604,(R (R Z5545 u93 93) u114 114),Z1604,Z1604⟩,⟨(R u107 Z2428 107),Z6811,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3575⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5091 u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1814 u67 67),Z5670,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z7061 u10 10),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3786⟩,⟨⟨(R u117 Z1053 117),(R Z5216 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1986 7),(R Z5841 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4587,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1369,Z5462,Z1369,Z1369⟩,⟨Z2260,(R Z6546 u28 28),Z2260,Z2260⟩,Z3384⟩,⟨⟨Z470,Z4838,Z470,Z470⟩,⟨(R Z1657 u80 80),(R Z5580 u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2454,Z6851,Z2454,Z2454⟩,Z3632⟩,⟨⟨(R u65 Z845 65),(R (R Z5114 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,Z5707,Z1851,Z1851⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z7118 u10 10) u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3861⟩,⟨⟨Z1110,Z5248,Z1110,Z1110⟩,⟨(R u71 Z2022 71),Z5998,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R (R Z7648 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4399 u93 93) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R Z5286 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2078,(R (R Z6130 u10 10) u28 28),Z2078,Z2078⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7771,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4732,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1445 u84 84),Z5501,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2344 u125 125),(R Z6713 u10 10),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3501⟩,⟨⟨(R u75 Z580 75),(R Z4877 u114 114),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1728,Z5612,Z1728,Z1728⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6894 u10 10),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3696⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5142 u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨(R u120 Z2914 120),(R Z7349 u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4447 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1204 u56 56),(R Z5421 u93 93),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2141,Z6374,Z2141,Z2141⟩,⟨(R u126 Z3293 126),(R Z7837 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z334,Z4774,Z334,Z334⟩,⟨Z1572,(R (R Z5526 u93 93) u114 114),Z1572,Z1572⟩,⟨(R u126 Z2380 126),(R Z6775 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z5061 u84 84),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1771,Z5652,Z1771,Z1771⟩,⟨(R u116 Z2645 116),(R Z6992 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3753⟩,⟨⟨(R Z969 u67 67),(R Z5176 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1961,Z5788,Z1961,Z1961⟩,⟨(R (R u57 Z2948 57) u58 58),Z7517,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4141 u84 84)⟩⟩,⟨⟨⟨Z160,Z4515,Z160,Z160⟩,⟨(R u121 Z1276 121),Z5444,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2232 107),(R Z6494 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3339⟩,⟨⟨(R u71 Z370 71),(R Z4819 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5559 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R Z6825 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3591⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z5096 u84 84) u114 114),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1822,Z5682,Z1822,Z1822⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7082 u10 10),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3823⟩,⟨⟨Z1077,(R Z5224 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R Z7589 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4627 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1374,(R Z5467 u114 114),Z1374,Z1374⟩,⟨(R Z2267 u43 43),Z6582,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3390⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4843 u114 114),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u1 Z1666 1),Z5590,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u16 Z2472 16),(R Z6859 u108 108),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3644⟩,⟨⟨(R u65 Z853 65),(R Z5120 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z5712,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z7131 u10 10) u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3868⟩,⟨⟨Z1119,Z5253,Z1119,Z1119⟩,⟨Z2052,(R Z6014 u108 108),Z2052,Z2052⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7669 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4416 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),(R Z5292 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R Z6142 u10 10),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3233 u64 64),(R Z7783 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4756 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1470 u30 30),(R Z5510 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,(R Z6735 u10 10),Z2348,Z2348⟩,Z3509⟩,⟨⟨(R u14 Z602 14),(R Z4883 u114 114),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1743,(R Z5626 u114 114),Z1743,Z1743⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6898 u10 10),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3712⟩,⟨⟨Z924,(R Z5150 u84 84),Z924,Z924⟩,⟨Z1931,Z5763,Z1931,Z1931⟩,⟨(R u120 Z2924 120),(R Z7356 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4019⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4467,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1212 120),(R Z5426 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2161 u10 10) u58 58),(R Z6386 u108 108),(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z338 7),Z4779,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1588,(R Z5532 u93 93),Z1588,Z1588⟩,⟨(R u126 Z2391 126),Z6798,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3563⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5066 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1790 u43 43),(R Z5657 u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2649 116),(R (R Z6997 u28 28) u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3760⟩,⟨⟨Z982,(R Z5185 u84 84),Z982,Z982⟩,⟨(R Z1971 u118 118),Z5822,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2953 121),(R Z7535 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨Z164,Z4560,Z164,Z164⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5449,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6510,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R Z4825 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1639,(R Z5565 u93 93),Z1639,Z1639⟩,⟨(R u107 Z2438 107),Z6833,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3596⟩,⟨⟨(R u16 Z777 16),(R (R Z5102 u84 84) u93 93),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1829,Z5688,Z1829,Z1829⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7088 u10 10),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3833⟩,⟨⟨(R Z1097 u30 30),(R Z5233 u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2007 71),Z5868,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R (R Z7593 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4247⟩⟩,⟨⟨⟨Z247,Z4647,Z247,Z247⟩,⟨(R u75 Z1381 75),Z5481,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2316,Z6610,Z2316,Z2316⟩,Z3451⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4849,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u65 Z1692 65),Z5596,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u108 108),Z6868,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3651⟩,⟨⟨Z864,(R Z5126 u84 84),Z864,Z864⟩,⟨Z1893,(R Z5726 u114 114),Z1893,Z1893⟩,⟨(R u120 Z2859 120),(R Z7147 u10 10),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3876⟩,⟨⟨(R Z1127 u118 118),Z5260,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2057,Z6047,Z2057,Z2057⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7714 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4380 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),Z5269,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2068 120),Z6078,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7743 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4668,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1427,(R Z5488 u114 114),Z1427,Z1427⟩,⟨Z2325,Z6642,Z2325,Z2325⟩,Z3458⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4860,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u65 Z1701 65),(R Z5602 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z6887 u10 10),Z2507,Z2507⟩,Z3675⟩,⟨⟨(R u26 Z884 26),(R (R Z5132 u84 84) u114 114),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u117 Z1900 117),Z5733,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2865 117),(R (R Z7159 u10 10) u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3881⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4429,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1174 71),(R Z5302 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z6166 u10 10),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3258 u125 125),(R Z7799 u108 108),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4762 u84 84) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,(R Z5516 u93 93),Z1553,Z1553⟩,⟨(R u62 Z2360 62),(R Z6741 u10 10),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3524⟩,⟨⟨Z638,(R Z4892 u114 114),Z638,Z638⟩,⟨(R Z1759 u114 114),Z5633,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2634 u52 52),Z6947,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3729⟩,⟨⟨Z940,(R Z5165 u84 84),Z940,Z940⟩,⟨Z1950,Z5772,Z1950,Z1950⟩,⟨(R u57 Z2941 57),Z7495,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4487,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1228 120),Z5433,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2185 u108 108),Z6414,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3319⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4811,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1601 u93 93),(R Z5541 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2423 u43 43),(R Z6808 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3570⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5088 u84 84) u93 93),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u107 Z1799 107),Z5665,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7058 u10 10) u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3780⟩,⟨⟨Z1044,Z5211,Z1044,Z1044⟩,⟨Z1977,Z5831,Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z7548 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4568 u114 114),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5457,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2257,(R Z6534 u28 28),Z2257,Z2257⟩,Z3373⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4833,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1654,(R (R Z5575 u93 93) u114 114),Z1654,Z1654⟩,⟨(R u107 Z2444 107),(R (R Z6844 u28 28) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3616⟩,⟨⟨(R u1 Z823 1),(R (R Z5108 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1847 116),(R Z5697 u114 114),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2842,(R Z7100 u10 10),Z2842,Z2842⟩,Z3858⟩,⟨⟨Z1104,(R Z5241 u114 114),Z1104,Z1104⟩,⟨(R u71 Z2018 71),Z5986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7608 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4393 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2073 120),(R Z6114 u10 10),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3205 126),(R Z7754 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4691 u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5494 u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,Z6686,Z2336,Z2336⟩,Z3491⟩,⟨⟨(R u16 Z564 16),Z4866,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1723,Z5609,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6891 u10 10) u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3691⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5138 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u117 Z1909 117),(R Z5741 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7328 u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z3977 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4440,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1187,(R Z5418 u93 93),Z1187,Z1187⟩,⟨(R u121 Z2126 121),(R Z6362 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3263 u125 125),(R Z7823 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4770 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1563,(R Z5522 u93 93),Z1563,Z1563⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6765,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3531⟩,⟨⟨(R Z651 u93 93),(R Z5058 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1764 u114 114),(R Z5641 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u116 Z2640 116),Z6958,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3739⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5171 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1955,(R Z5778 u114 114),Z1955,Z1955⟩,⟨(R u57 Z2945 57),Z7514,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4508,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5441,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2226 107),(R Z6434 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3326⟩,⟨⟨(R u71 Z364 71),(R Z4815 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1605 u93 93),(R Z5546 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2430,(R Z6814 u108 108),Z2430,Z2430⟩,Z3577⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5092 u84 84),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1818,Z5671,Z1818,Z1818⟩,⟨(R u117 Z2757 117),(R Z7062 u10 10),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3789⟩,⟨⟨(R u117 Z1056 117),Z5220,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),(R Z5842 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7581,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4588,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u75 Z1370 75),Z5463,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2261,(R Z6550 u28 28),Z2261,Z2261⟩,Z3385⟩,⟨⟨Z481,Z4839,Z481,Z481⟩,⟨(R Z1658 u80 80),(R Z5586 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2459,(R Z6852 u108 108),Z2459,Z2459⟩,Z3633⟩,⟨⟨(R u65 Z847 65),(R Z5115 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1854 116),Z5709,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2850 u56 56),(R (R Z7124 u10 10) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3862⟩,⟨⟨Z1113,Z5250,Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6002,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7656 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4400 u93 93) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1158 71),Z5287,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z6134 u10 10),Z2083,Z2083⟩,⟨Z3211,(R Z7772 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z310 7),(R Z4751 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5502,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6715,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3503⟩,⟨⟨Z586,Z4878,Z586,Z586⟩,⟨Z1729,Z5615,Z1729,Z1729⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6895 u10 10),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3707⟩,⟨⟨Z917,(R Z5146 u84 84),Z917,Z917⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7353 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z4001⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1205 u56 56),(R Z5423 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2157 u58 58),Z6378,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3294 126),(R Z7839 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4776,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1574,(R Z5527 u93 93),Z1574,Z1574⟩,⟨(R u126 Z2382 126),Z6793,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),(R Z5062 u84 84),(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨(R Z1787 u43 43),Z5653,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2646 116),(R Z6993 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3754⟩,⟨⟨Z971,(R Z5177 u84 84),Z971,Z971⟩,⟨Z1963,(R Z5817 u114 114),Z1963,Z1963⟩,⟨(R u121 Z2949 121),(R Z7518 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨Z161,Z4527,Z161,Z161⟩,⟨(R u121 Z1277 121),Z5446,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6498,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3341⟩,⟨⟨(R Z386 u80 80),(R (R Z4820 u93 93) u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1633,(R (R Z5560 u93 93) u114 114),Z1633,Z1633⟩,⟨(R u107 Z2434 107),(R Z6829 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3593⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5097 u84 84),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1823,Z5685,Z1823,Z1823⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7084 u10 10),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3824⟩,⟨⟨Z1083,(R Z5227 u93 93),Z1083,Z1083⟩,⟨(R u7 Z1995 7),(R Z5855 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z7590 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4628 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u75 Z1375 75),Z5468,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2295,(R Z6586 u108 108),Z2295,Z2295⟩,Z3443⟩,⟨⟨(R Z490 u90 90),Z4844,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1668 1),Z5591,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2475 u64 64),Z6862,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3645⟩,⟨⟨(R u65 Z854 65),(R (R Z5121 u84 84) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1863 116),Z5715,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R (R Z7133 u10 10) u28 28) u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3873⟩,⟨⟨(R Z1124 u118 118),Z5256,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2053 u56 56),Z6026,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7701 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4419 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),Z5293,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2102 57),(R Z6146 u10 10),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3234 u64 64),(R Z7787 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4757 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1471 u30 30),(R Z5511 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2351 62),(R Z6737 u10 10),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3512⟩,⟨⟨(R u14 Z605 14),Z4884,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1749,Z5627,Z1749,Z1749⟩,⟨Z2613,(R Z6900 u10 10),Z2613,Z2613⟩,Z3713⟩,⟨⟨Z926,(R (R Z5151 u84 84) u114 114),Z926,Z926⟩,⟨Z1934,Z5766,Z1934,Z1934⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z7358 u28 28) u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4468,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1217 120),(R Z5429 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2162 u10 10) u58 58),Z6390,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4782,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1589,(R Z5534 u93 93),Z1589,Z1589⟩,⟨(R Z2396 u78 78),Z6799,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3564⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5067 u84 84) u114 114),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1791 u43 43),Z5658,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2651,Z7009,Z2651,Z2651⟩,Z3763⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5192 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1973 u118 118),(R Z5823 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2955 121),Z7539,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨Z166,Z4561,Z166,Z166⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z5452,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2253,Z6514,Z2253,Z2253⟩,Z3355⟩,⟨⟨(R u65 Z421 65),Z4826,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1641,(R (R Z5566 u93 93) u114 114),Z1641,Z1641⟩,⟨(R u107 Z2439 107),(R Z6835 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3610⟩,⟨⟨(R u16 Z783 16),(R (R Z5103 u84 84) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1831,Z5691,Z1831,Z1831⟩,⟨(R u62 Z2789 62),(R (R Z7091 u10 10) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3835⟩,⟨⟨(R Z1098 u30 30),Z5235,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2010 71),Z5954,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3045 121),(R Z7594 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4648,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u75 Z1384 75),(R Z5482 u114 114),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2318,(R Z6614 u108 108),Z2318,Z2318⟩,Z3452⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4851,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u65 Z1694 65),Z5597,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6874 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3661⟩,⟨⟨(R u26 Z875 26),(R Z5127 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1894 u53 53),Z5727,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2860 120),(R (R Z7148 u10 10) u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3877⟩,⟨⟨(R Z1128 u118 118),Z5261,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2059 120),Z6050,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7736 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30424 ok30424)
