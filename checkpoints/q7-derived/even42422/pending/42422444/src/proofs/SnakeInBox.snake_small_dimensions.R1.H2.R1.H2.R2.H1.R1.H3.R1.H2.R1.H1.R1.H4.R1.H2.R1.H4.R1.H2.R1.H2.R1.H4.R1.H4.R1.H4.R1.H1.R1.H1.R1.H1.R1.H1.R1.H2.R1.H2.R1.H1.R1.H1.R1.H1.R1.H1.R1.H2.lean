import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38830 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 8560081958509419560968) (lf 57349)) (node (lf 53330676293661) (lf 837764092583575576) (lf 8560172045895129923620) (lf 53330676293661)) (node (lf 918844288368394372) (lf 94564040491052) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726941351) (lf 134706147459084) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9740205143287027277830) (lf 1105931) (lf 7010510422517748121612) (lf 9740205143287027277830)) (node (lf 102266058326154) (lf 1117015860944044056) (lf 999917876880851032) (lf 102266058326154)) (node (lf 113813212455107) (lf 918834385582129206) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 134704670638112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 1138774) (lf 7010555462912068419604) (lf 3288604689)) (node (lf 105015777091763) (lf 1116978477548650524) (lf 105015777091763) (lf 105015777091763)) (node (lf 65426780905495) (lf 105560230543424) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249067257) (lf 134703463465030) (lf 17249067257) (lf 17249067257))) (node (node (lf 48930482233365) (lf 1008916276754251848) (lf 130854232965142) (lf 48930482233365)) (node (lf 96111964126363120197550110) (lf 13690896460) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621381278) (lf 1144039658134208598) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309861) (lf 7010429355525432049672) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335429) (lf 3211615) (lf 7453376393276635529224) (lf 1335429)) (node (lf 11476967587) (lf 136347495333912) (lf 7231979452087373643814) (lf 11476967587)) (node (lf 127007083520195) (lf 102260219002932) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 1103489670777962516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 5637341195) (lf 7231979437793722482700) (lf 1155085)) (node (lf 97318390243469) (lf 10469851164) (lf 8560262136579375169606) (lf 97318390243469)) (node (lf 130305886822541) (lf 1026920777310224438) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783975) (lf 1130512369127571492) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 94561490010123) (lf 8560172037099036901396) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 139649520484396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 109957203279944) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 138004682752062) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 9060434006) (lf 855768595756744730) (lf 85232590957989897410068490)) (node (lf 1144019321196298398) (lf 15301640278) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6913040483) (lf 1103458883646619656) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7305586267904576503816) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 6493920523659648335884) (lf 2483101701)) (node (lf 125355869642914) (lf 1026926274868150296) (lf 855785096081817648) (lf 125355869642914)) (node (lf 48933166964745) (lf 125351037141044) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 134702523662358) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 837755296490422283) (lf 7305586274501646270484) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1144000075715215388) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 918836584202731578) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812360888) (lf 1103490771497566246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 83418980732527781374738436) (lf 837769595577647158) (lf 765694402843901974) (lf 83418980732527781374738436)) (node (lf 1414164371814629418) (lf 12214501430) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376087579) (lf 1026932871938129996) (lf 6376087579) (lf 6376087579)) (node (lf 3326221) (lf 1103509465611436106) (lf 3326221) (lf 3326221))) (node (node (lf 2214830101) (lf 1117018060974129252) (lf 107764488110112) (lf 2214830101)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1130507969201946632) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440955) (lf 101164196823048) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 828747003226963980) (lf 13221666949)) (node (lf 1035927981061849222) (lf 126450682986520) (lf 8191327243009885143088) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 7379535399074901999670) (lf 128106595147913) (lf 128106595147913)) (node (lf 679987) (lf 1130507970409906202) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 11543863340) (lf 855765297221861396) (lf 1302673)) (node (lf 3557187603) (lf 8412634117704157593628) (lf 3557187603) (lf 3557187603)) (node (lf 14161559698) (lf 900825484228100160) (lf 14161559698) (lf 14161559698)) (node (lf 2089087) (lf 1103509463463952426) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546404981246148614) (lf 1008908577555300359) (lf 6494019608349008805910) (lf 84023517546404981246148614)) (node (lf 12685107373) (lf 12885606464) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1026943867054456916) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 6272523563778688778248) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 11543085080) (lf 6494019616045590200356) (lf 4228112411)) (node (lf 55530236715075) (lf 837764094731173932) (lf 55530236715075) (lf 55530236715075)) (node (lf 56631493189671) (lf 1130488178260787212) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227973) (lf 7231871349203642138632) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548869) (lf 3473749) (lf 909828288926007304) (lf 548869)) (node (lf 87046200935750735069642768) (lf 94563771711512) (lf 7453250308979743342630) (lf 87046200935750735069642768)) (node (lf 1026932878649892996) (lf 1026915279752085548) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8781695141208057757862) (lf 1130488178797658132) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 109960357789828) (lf 85763786211339) (lf 7969759128750899150860) (lf 109960357789828)) (node (lf 24741897609229) (lf 10469408796) (lf 130857454469224) (lf 24741897609229)) (node (lf 112163810721930) (lf 1008906378532257846) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523817079) (lf 16846274592) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 15301927012) (lf 1071953478269927444) (lf 11879456909)) (node (lf 105015777091735) (lf 102266124582956) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 9371981922920320254016) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 134705074077790) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330573011789929414664) (lf 112156226453511) (lf 7969849206241004863510) (lf 10330573011789929414664)) (node (lf 140200686117051) (lf 126457528238156) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510338137) (lf 123152416637018) (lf 6510338137) (lf 6510338137)) (node (lf 3260711) (lf 7969660047360073564168) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3342687) (lf 1071965572092706824) (lf 1335431)) (node (lf 12013854883) (lf 100061598367768) (lf 8191327237512327004198) (lf 12013854883)) (node (lf 1035937878814244998) (lf 1008911876090232884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915977) (lf 1130514567077117972) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 80999653353768227677749252) (lf 123154362794008) (lf 7305793435686459179020) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 7527046286976412385308) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 1144014369366687798) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 1103509463061299236) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 94563637493771) (lf 8560181044298291658772) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 13690830900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 1008916274136957000) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 1130525565414785092) (lf 3383707) (lf 3383707))) (node (node (lf 6862900449933387776138) (lf 139647037456470) (lf 999883785980084250) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 15033172058) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181459491) (lf 1130485978969063432) (lf 7181459491) (lf 7181459491)) (node (lf 3309873) (lf 8559964864919107715080) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 7305577262904345001996) (lf 4630618117)) (node (lf 125355869642884) (lf 109956934729752) (lf 1044936280431722544) (lf 125355869642884)) (node (lf 4899512329) (lf 139646433132596) (lf 4899512329) (lf 4899512329)) (node (lf 139654017630414) (lf 1130514567211335702) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 385041) (lf 85770967351324) (lf 693635708623208468) (lf 385041)) (node (lf 4362477613) (lf 7527109337371195686940) (lf 4362477613) (lf 4362477613)) (node (lf 647241) (lf 1008908577555513402) (lf 647241) (lf 647241)) (node (lf 2089211) (lf 1130525563401519142) (lf 2089211) (lf 2089211))) (node (node (lf 10470203538) (lf 100061329932299) (lf 882787994900365334) (lf 10470203538)) (node (lf 105016045559963) (lf 126456051843126) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 6040502356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 1130531064315183192) (lf 3260687) (lf 3260687))) (node (node (lf 103914386137229) (lf 10469212184) (lf 1044939574134423584) (lf 103914386137229)) (node (lf 5033746499) (lf 837764092583641132) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1130512367248523272) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 972852292208558088) (lf 3244351) (lf 3244351)))) (node (node (node (lf 73735) (lf 3539321) (lf 7969687071156861091852) (lf 73735)) (node (lf 58827026571307) (lf 6040502296) (lf 891817192172601406) (lf 58827026571307)) (node (lf 128107668906121) (lf 8264979114614571089974) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007251) (lf 1130525562596212762) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 12214919222) (lf 972858889278324756) (lf 1302663)) (node (lf 12282388627) (lf 1008892084881096732) (lf 12282388627) (lf 12282388627)) (node (lf 5973385285) (lf 8265060184905422045248) (lf 5973385285) (lf 5973385285)) (node (lf 210015244501054) (lf 1130507971886301232) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 819742003734659206) (lf 900825483422728203) (lf 7010555464011580047382) (lf 819742003734659206)) (node (lf 12684992669) (lf 126456722931776) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451415) (lf 1144039658134208596) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 7305541231908302716936) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 13422362648) (lf 828759099465662500) (lf 6375858207)) (node (lf 55531042086981) (lf 900814489111822380) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 1130496974353940492) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162439) (lf 8191102041038283653128) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 130854232850440) (lf 548875)) (node (lf 1335331) (lf 100059182432280) (lf 855785095410728998) (lf 1335331)) (node (lf 56630687899719) (lf 1144008871808548908) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 1130493676355878932) (lf 1908841) (lf 1908841))) (node (node (lf 106507) (lf 94560952975371) (lf 7305703363693911605260) (lf 106507)) (node (lf 1351104630041640972) (lf 109961632350236) (lf 7969885257028256448574) (lf 1351104630041640972)) (node (lf 630859) (lf 1116992771199762486) (lf 630859) (lf 630859)) (node (lf 8523800679) (lf 1103478676735262756) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 1106026) (lf 1044936278552674324) (lf 1543675923)) (node (lf 135802102669463) (lf 11543412780) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603545) (lf 918844281186779208) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 16846274744) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 112157300195339) (lf 7969885235038023893014) (lf 50029725442067)) (node (lf 105015911309471) (lf 15033172052) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510288929) (lf 1144039658134208602) (lf 6510288929) (lf 6510288929)) (node (lf 3244331) (lf 5682272789415183171592) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3424613) (lf 1071978766232436744) (lf 1597579)) (node (lf 1351717) (lf 918836583665713176) (lf 7231979454286396899370) (lf 1351717)) (node (lf 4899528773) (lf 1008916274136809524) (lf 4899528773) (lf 4899528773)) (node (lf 136355080093896) (lf 134706147524628) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293082253) (lf 136348502523928) (lf 1071965572361142284) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 819740897712701468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 647239) (lf 1116992771199942710) (lf 647239) (lf 647239)) (node (lf 206716307046488) (lf 1130496976098770982) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 8560262109091584475156) (lf 1220629)) (node (lf 136352328261814) (lf 15033172020) (lf 136352328261814) (lf 136352328261814)) (node (lf 103972048137830297449857048) (lf 112156226519116) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260681) (lf 1130514570432561222) (lf 3260681) (lf 3260681))) (node (node (lf 837756402512576650) (lf 9329000538) (lf 7969903251635556663322) (lf 837756402512576650)) (node (lf 141300197744825) (lf 16643981402) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 1130493675550572552) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 6493947543058389352456) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 8559955859918876213260) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1117002666804314136) (lf 7969849220534656024624) (lf 10846928735012479320070)) (node (lf 5973286921) (lf 123151745499188) (lf 5973286921) (lf 5973286921)) (node (lf 139654017630414) (lf 1130531059885998102) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 253959) (lf 85767946993675) (lf 7231817312605183361044) (lf 253959)) (node (lf 105564995944592) (lf 864776895999770652) (lf 105564995944592) (lf 105564995944592)) (node (lf 794697) (lf 1008908577555529786) (lf 794697) (lf 794697)) (node (lf 2056381) (lf 1103478677137915946) (lf 2056381) (lf 2056381))) (node (node (lf 1237015) (lf 100064887128118) (lf 1044917583901622294) (lf 1237015)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (node (lf 745501) (lf 136347495612500) (lf 745501) (lf 745501)) (node (lf 3227925) (lf 134706148212840) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 900805692213133336) (lf 1044943972181000224) (lf 846763051944411276)) (node (lf 14161584323) (lf 1116987273641361452) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 1130522262853320712) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 6493992579054663139336) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122439) (lf 3359103) (lf 882782497342226444) (lf 1122439)) (node (lf 58827831861283) (lf 7114244120) (lf 130854635896894) (lf 58827831861283)) (node (lf 1044953874296258696) (lf 864791189650931766) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2023635) (lf 137999715434528) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 12483387450) (lf 7010501419716539875348) (lf 1187857)) (node (lf 169328347856932) (lf 1116978477548601372) (lf 169328347856932) (lf 169328347856932)) (node (lf 12544182333624451366932) (lf 105560230494272) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141304358887647) (lf 1130514568956166192) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 819742003734659206) (lf 1116998270033264704) (lf 8191147084731138834454) (lf 819742003734659206)) (node (lf 35738356244527) (lf 112163608428616) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424664121374) (lf 123151745499222) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326235) (lf 5534689829625983565832) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 737304) (lf 855785095276511268) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 8265060173910305767468) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777095) (lf 138001058463756) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 7305676339897124077576) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 8560145008904202862600) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 5771788312) (lf 972878685722574886) (lf 3422871587)) (node (lf 98531217821732469624815622) (lf 100061195714612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032807) (lf 1103478675661520916) (lf 8121032807) (lf 8121032807))) (node (node (lf 1155211) (lf 105557411430411) (lf 882806691430170636) (lf 1155211)) (node (lf 97318390292621) (lf 10469720092) (lf 8560262132181328658494) (lf 97318390292621)) (node (lf 5167947789) (lf 1026920777310191670) (lf 5167947789) (lf 5167947789)) (node (lf 7986667575) (lf 1130507971080994852) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 16643981323) (lf 7969849205141493235732) (lf 3422740499)) (node (lf 105015642742935) (lf 125355869110316) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 1008916274136907848) (lf 48934106505241) (lf 48934106505241)) (node (lf 3252619) (lf 1130514569895690302) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707987) (lf 125351037141003) (lf 8560262110191096102934) (lf 50031738707987)) (node (lf 864796144299327646) (lf 16643981396) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 140752589668568) (lf 9371972933313251541088) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391789) (lf 6493929528659879837704) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 666609712812425228) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 1144016568389681176) (lf 7969876238833885413418) (lf 10773348923200854310916)) (node (lf 5973286983) (lf 1144026463994478644) (lf 5973286983) (lf 5973286983)) (node (lf 199018786078762) (lf 1103472078725873686) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 112711552835717) (lf 774704900767711243) (lf 6272568606372032331796) (lf 112711552835717)) (node (lf 3288719399) (lf 1008892084880834588) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 864793388808405050) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185273) (lf 138001058676774) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29139004497941) (lf 9328820276) (lf 828747003898052630) (lf 29139004497941)) (node (lf 1531963) (lf 16643981364) (lf 1531963) (lf 1531963)) (node (lf 16644833497) (lf 1117004865827668044) (lf 16644833497) (lf 16644833497)) (node (lf 3195149) (lf 1130531063107223622) (lf 3195149) (lf 3195149))) (node (node (lf 2214830107) (lf 123154362876000) (lf 101166881308704) (lf 2214830107)) (node (lf 1153027620231151800) (lf 139653010145376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731139018789) (lf 1103478674856214536) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 7453178234893030866952) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3473779) (lf 828744804203675660) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 5772050456) (lf 8560172052492199690288) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 139646433181748) (lf 128106595147973) (lf 128106595147973)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 1116978478823964700) (lf 747678904554356756) (lf 647215)) (node (lf 12886352016) (lf 900805693018800156) (lf 12886352016) (lf 12886352016)) (node (lf 6107603027) (lf 1144016568389943354) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 1130511270018580522) (lf 2007277) (lf 2007277))) (node (node (lf 47832447000599) (lf 102260219002891) (lf 8560027923010472411158) (lf 47832447000599)) (node (lf 9224227824150619963546) (lf 12483117114) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 696397) (lf 126450683035732) (lf 696397) (lf 696397)) (node (lf 3211543) (lf 5682227753418909384712) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 1026906483658555416) (lf 130856379940896) (lf 2214846487)) (node (lf 15235342531) (lf 8264961094718503436332) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 134706147426312) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 8560027915313891016712) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3473791) (lf 828752500785184780) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 125351037190168) (lf 130855038550084) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 864791191127326774) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 16443179040) (lf 2056371) (lf 2056371))) (node (node (lf 139277) (lf 1106004) (lf 7010510426915794632724) (lf 139277)) (node (lf 1499191) (lf 1144000075715493916) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1008911876090413120) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773386943) (lf 134706147754032) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143619768329) (lf 109956800512011) (lf 891813891356016662) (lf 18143619768329)) (node (lf 69823216705583) (lf 125357748158536) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862815) (lf 139646433181782) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 6124985639985762959368) (lf 3277089) (lf 3277089))) (node (node (lf 35736342749209) (lf 868376) (lf 7305766427282834440228) (lf 35736342749209)) (node (lf 112713432342661) (lf 1035922479140995116) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 1130512367516958732) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 828759097586614280) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 855785093397463048) (lf 90117)) (node (lf 35736342700049) (lf 900814488306286616) (lf 8560181053094384680996) (lf 35736342700049)) (node (lf 8412634141899923931268) (lf 1008900880974135340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 138004682342412) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 110510650499205) (lf 9060401163) (lf 828755799320117260) (lf 110510650499205)) (node (lf 1417261) (lf 1144037459110920216) (lf 1044953873154637912) (lf 1417261)) (node (lf 927853687049044106) (lf 9371864823832450269238) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 138003608223776) (lf 2040053) (lf 2040053))) (node (node (lf 270353) (lf 1138778) (lf 7305703368091958116372) (lf 270353)) (node (lf 101717107957927) (lf 1144000075715657756) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 1116998268757950528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249067233) (lf 138001998348358) (lf 17249067233) (lf 17249067233))) (node (node (lf 48929945329673) (lf 112155823800331) (lf 7231979443291280621590) (lf 48929945329673)) (node (lf 96114251527134608588390430) (lf 13690945612) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144037465621381278) (lf 1144040757645852758) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162407) (lf 7231790284410349322248) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597573) (lf 3244383) (lf 7969885227341442498568) (lf 1597573)) (node (lf 12013838499) (lf 139646432870424) (lf 7305766428382346068006) (lf 12013838499)) (node (lf 127007486189767) (lf 1116994970222805044) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032777) (lf 1130511268542185492) (lf 8121032777) (lf 8121032777))) (node (node (lf 42333143965709) (lf 9328820248) (lf 7453340366678639755276) (lf 42333143965709)) (node (lf 130304007577765) (lf 136349911810076) (lf 1071984267951407174) (lf 130304007577765)) (node (lf 129756131049668) (lf 1035927976699183158) (lf 129756131049668) (lf 129756131049668)) (node (lf 17114783927) (lf 1130514568150859812) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 837764092583575563) (lf 7453376399873705295892) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 12214255668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1008916274136924232) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 1103490773510832196) (lf 3449251) (lf 3449251))) (node (node (lf 87421711769747) (lf 123151745466379) (lf 882790193923620890) (lf 87421711769747)) (node (lf 1581121) (lf 15435874390) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1130480481410842632) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 7453160220494521352200) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 828743704692031500) (lf 4630585349)) (node (lf 1026915284114751620) (lf 1116998268757737496) (lf 882806693846089776) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 126450682986548) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 1130507970141470742) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 900805696709787676) (lf 7453160227091591118868) (lf 7527046286980976582794)) (node (lf 1450033) (lf 7084369465202851627036) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 918836584605384762) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812229816) (lf 1130512369261789222) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 83418980840614172431630340) (lf 900819990092513334) (lf 792716001010778134) (lf 83418980840614172431630340)) (node (lf 1414164371814629402) (lf 12214550582) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107586635) (lf 1117004865827717196) (lf 6107586635) (lf 6107586635)) (node (lf 3162383) (lf 134706147967050) (lf 3162383) (lf 3162383))) (node (node (lf 2214830093) (lf 1117019160754192486) (lf 108863999754272) (lf 2214830093)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727093284) (lf 1103489669972656136) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473723) (lf 882780298318970888) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 7010456379322219577356) (lf 13221798021)) (node (lf 126456052375686) (lf 7114227736) (lf 1071975470381858864) (lf 126456052375686)) (node (lf 128107668906181) (lf 7527109351664846848054) (lf 128107668906181) (lf 128107668906181)) (node (lf 1666396739890462770) (lf 1130511268944838682) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 1105972) (lf 882786895388737556) (lf 1695889)) (node (lf 3959873587) (lf 918820093004709916) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 900825484630753344) (lf 48933972369429) (lf 48933972369429)) (node (lf 210015244697694) (lf 138004682588202) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 84023517546408279848181766) (lf 1026922976333217803) (lf 7453250300183650320406) (lf 84023517546408279848181766)) (node (lf 12685107357) (lf 12885639232) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034775) (lf 123152416637012) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408153) (lf 6493884492663606050824) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 426008) (lf 828755800930730020) (lf 6375596059)) (node (lf 46734412161093) (lf 837764095804915756) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 137998104789004) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260741) (lf 7305658325498614562824) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3490133) (lf 972878683709308936) (lf 155655)) (node (lf 87046201075363972919820304) (lf 1008900880973791256) (lf 1071950180942954534) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 1035922479141044268) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 134700106776596) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 109960827576454) (lf 85771235328024) (lf 8560054939110678544396) (lf 109960827576454)) (node (lf 26941055082509) (lf 100066027552796) (lf 7305793463174249873470) (lf 26941055082509)) (node (lf 113263322349706) (lf 1026920777310175286) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147495) (lf 1103473179177041956) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 15301959780) (lf 855785094202769428) (lf 11879456905)) (node (lf 135802505339063) (lf 105564659515436) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 1116998268758081600) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 138003608961118) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573015638421454856) (lf 112156226453515) (lf 8560145016600784257046) (lf 10330573015638421454856)) (node (lf 106115691372703) (lf 136353133035596) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 1117015860944044122) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 8191020976244990836744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3514795) (lf 8191264170624869285896) (lf 1597575)) (node (lf 15235080355) (lf 1008906378532012056) (lf 828759099868315690) (lf 15235080355)) (node (lf 1035941177416278150) (lf 109956800512052) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835899593) (lf 1103500665894404116) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000833945388945089052676) (lf 125351036649483) (lf 8560172032700990390284) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 774704903452196892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756131000460) (lf 9371954895824997842998) (lf 129756131000460) (lf 129756131000460)) (node (lf 1693419988264484952) (lf 134706147655716) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013756563) (lf 94567328809004) (lf 1071965572898013204) (lf 12013756563)) (node (lf 136902151184567) (lf 688180) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769369) (lf 109958277054536) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 1103509465208782916) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 123154362794074) (lf 828753601236353050) (lf 711654513434574986)) (node (lf 175926222913568) (lf 15301640282) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 1130488177992351752) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 693629111553441800) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 7453151215494289850380) (lf 2483200005)) (node (lf 1368103) (lf 1008916274136809496) (lf 130854233178160) (lf 1368103)) (node (lf 48933166948361) (lf 6040502324) (lf 48933166948361) (lf 48933166948361)) (node (lf 17047609574) (lf 1103500666028621846) (lf 17047609574) (lf 17047609574))) (node (node (lf 647185) (lf 85767544340491) (lf 6272586620770541846548) (lf 647185)) (node (lf 4362477585) (lf 837755298235498524) (lf 4362477585) (lf 4362477585)) (node (lf 794703) (lf 1116994970223018042) (lf 794703) (lf 794703)) (node (lf 2056379) (lf 1103509463195516966) (lf 2056379) (lf 2056379))) (node (node (lf 10000416900) (lf 100064886997046) (lf 891795194289324054) (lf 10000416900)) (node (lf 103916399583387) (lf 12214681654) (lf 103916399583387) (lf 103916399583387)) (node (lf 794715) (lf 123151745466452) (lf 794715) (lf 794715)) (node (lf 3293455) (lf 134706148081752) (lf 3293455) (lf 3293455))) (node (node (lf 86321998758028) (lf 774704900767711256) (lf 891820483057057824) (lf 86321998758028)) (node (lf 6644359235) (lf 94563637559340) (lf 6644359235) (lf 6644359235)) (node (lf 130307766132933) (lf 1103492968507588616) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277119) (lf 1044909887320227848) (lf 3277119) (lf 3277119)))) (node (node (node (lf 188423) (lf 3187075) (lf 765688905285763084) (lf 188423)) (node (lf 58827831877675) (lf 123151745466392) (lf 972881985465417790) (lf 58827831877675)) (node (lf 1044953874296258756) (lf 8486340043499488362550) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2007219) (lf 1130531060154433562) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 12214255627) (lf 1044916484389994516) (lf 1695879)) (node (lf 12550824099) (lf 1026906483659014172) (lf 12550824099) (lf 12550824099)) (node (lf 5973385237) (lf 9371864829330008408128) (lf 5973385237) (lf 5973385237)) (node (lf 141304358953199) (lf 1103489672657010736) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 86871553228934) (lf 918839882200645639) (lf 7305703369191469744150) (lf 86871553228934)) (node (lf 864795044787617948) (lf 12885770304) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69825364451407) (lf 136347495776340) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 7453115184498247565320) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 13690830872) (lf 7010555471708161441828) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 900814489246040108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 1103478675124649996) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211591) (lf 1071947979906400264) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 7305766411889671651336) (lf 286739)) (node (lf 2617548835) (lf 102258474123288) (lf 882806693175001126) (lf 2617548835)) (node (lf 56630687948871) (lf 9150593961442522431532) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274597) (lf 1103473178103300116) (lf 7047274597) (lf 7047274597))) (node (node (lf 221195) (lf 9060122648) (lf 7969786150348663422988) (lf 221195)) (node (lf 1351106279510409228) (lf 112160655638556) (lf 8560181067388035842110) (lf 1351106279510409228)) (node (lf 5167996941) (lf 1144014369366638646) (lf 5167996941) (lf 5167996941)) (node (lf 8523800663) (lf 1130500274499485732) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 868363) (lf 130854232948756) (lf 1812111379)) (node (lf 105015642841255) (lf 11543429164) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 8265060189303468556360) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 1103489673596534846) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 9328836692) (lf 8560181045397803286550) (lf 50031738724379)) (node (lf 140200551866551) (lf 15301640276) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345490649) (lf 136347495776346) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260715) (lf 6051207670890045292552) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1071984263790657544) (lf 1335443)) (node (lf 55528894275619) (lf 102260219002904) (lf 7305766430581369323562) (lf 55528894275619)) (node (lf 48933166964805) (lf 112155823800372) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080077512) (lf 138004682407956) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112710479126669) (lf 10469212167) (lf 8191327223218675843084) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 837755296490618908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 778319) (lf 1144014369366818870) (lf 778319) (lf 778319)) (node (lf 136905775456473) (lf 1103478676869480486) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29138736029715) (lf 109960223064116) (lf 8560289130689348747284) (lf 29138736029715)) (node (lf 16644513974) (lf 15301640244) (lf 16644513974) (lf 16644513974)) (node (lf 136904298930377) (lf 1008918473160163404) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293449) (lf 1103500669249847366) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 136347495645195) (lf 8191327230915257237530) (lf 1286173)) (node (lf 106115557171377) (lf 17046683738) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 1103473177297993736) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 828747002958528520) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 1071938084570038284) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 112155823800344) (lf 8191210149419573297200) (lf 10847144907794593103878)) (node (lf 7047028745) (lf 125351037190196) (lf 7047028745) (lf 7047028745)) (node (lf 139654017630414) (lf 138004682424342) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 385031) (lf 85771235835932) (lf 7305604288900155785236) (lf 385031)) (node (lf 12886352044) (lf 864776896133988380) (lf 12886352044) (lf 12886352044)) (node (lf 598033) (lf 1144016568389910586) (lf 598033) (lf 598033)) (node (lf 2105589) (lf 1130500274902138922) (lf 2105589) (lf 2105589))) (node (node (lf 30238247673875) (lf 1116992772475125814) (lf 7010501420816051503126) (lf 30238247673875)) (node (lf 102816351084699) (lf 112162668904506) (lf 102816351084699) (lf 102816351084699)) (node (lf 794709) (lf 139646433149012) (lf 794709) (lf 794709)) (node (lf 3277077) (lf 138004683096168) (lf 3277077) (lf 3277077))) (node (node (lf 103364630315148) (lf 918820090991050776) (lf 130855171833888) (lf 103364630315148)) (node (lf 15235326147) (lf 1144008871808237612) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229124) (lf 1130525561388253192) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 828752500516749320) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 3383707) (lf 891789696731185164) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 136347495612440) (lf 891820490707484740) (lf 90067113590792198824411146)) (node (lf 1044953874296242312) (lf 864791190053584950) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023603) (lf 137999849668640) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 12886040640) (lf 7305649324896429572116) (lf 1140957193)) (node (lf 169328347856916) (lf 1144000075715477532) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775721031) (lf 1116998268757901376) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358887615) (lf 1103500667773452336) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143619768341) (lf 918844280247222279) (lf 8560081966206000955414) (lf 18143619768341)) (node (lf 69823350956091) (lf 13422461000) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424395685918) (lf 125351037190230) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178785) (lf 5682263782215928414216) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 15033171992) (lf 891813892295540772) (lf 14966579351)) (node (lf 125907571876035) (lf 94563772039212) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 1103486371706159116) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342663) (lf 7453250292487068925960) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1071961174046130184) (lf 1106053)) (node (lf 6644097059) (lf 123151745187864) (lf 999900283486847014) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 100061598367796) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274569) (lf 134702523645972) (lf 7047274569) (lf 7047274569))) (node (node (lf 1269899) (lf 109960223064088) (lf 891813890684928012) (lf 1269899)) (node (lf 130304007577771) (lf 123155772080156) (lf 8560289153779092930622) (lf 130304007577771)) (node (lf 630797) (lf 1116992771199778870) (lf 630797) (lf 630797)) (node (lf 17114800375) (lf 1103489671851704356) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570224147) (lf 16644137080) (lf 8560145015501272629268) (lf 5570224147)) (node (lf 135802505322647) (lf 126455380754476) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 109958277005384) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260675) (lf 1130525565012131902) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 126452897726548) (lf 8560289131788860375062) (lf 85231410240267290920763402)) (node (lf 1144019871287689398) (lf 17046683732) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 17181712606) (lf 9372063005305799114848) (lf 17181712606) (lf 17181712606)) (node (lf 3440941) (lf 828744803935240200) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1089541) (lf 3424615) (lf 6051198665889813790732) (lf 1089541)) (node (lf 125905692565667) (lf 105558753935384) (lf 7969885246033140170794) (lf 125905692565667)) (node (lf 7047028807) (lf 5772050484) (lf 7047028807) (lf 7047028807)) (node (lf 199018785882154) (lf 1130494776001740822) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 112711552966797) (lf 85770967089180) (lf 6493929535256949604372) (lf 112711552966797)) (node (lf 4228259887) (lf 1026906483658752028) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 864793389076840506) (lf 13893198023) (lf 13893198023)) (node (lf 141303956054201) (lf 1130507971215212582) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46731190542357) (lf 9060401204) (lf 7010456384819777716246) (lf 46731190542357)) (node (lf 34638576115755) (lf 17046683700) (lf 34638576115755) (lf 34638576115755)) (node (lf 16644776136) (lf 1144026463994544204) (lf 16644776136) (lf 16644776136)) (node (lf 3244301) (lf 134706147934278) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 123154631311456) (lf 855780690384781344) (lf 15944730714125)) (node (lf 1153027620231151792) (lf 126459138850916) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1603338648727339076) (lf 1130500272620437512) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424567) (lf 1071941382836535304) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 7010438364923710062604) (lf 11074117765)) (node (lf 127005875298467) (lf 6040485912) (lf 7969885249331675054128) (lf 127005875298467)) (node (lf 110514274869385) (lf 1117015860944044084) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 1130496975293464602) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 11543085063) (lf 765693303332274196) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 918820091528314908) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 9371981919621785370682) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 1130512369530224682) (lf 2007229) (lf 2007229))) (node (node (lf 47832446984211) (lf 102263910203450) (lf 828753600967917590) (lf 47832446984211)) (node (lf 9224218816401005428890) (lf 139650460008506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 696349) (lf 7114276948) (lf 696349) (lf 696349)) (node (lf 3227927) (lf 630578716770140168) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 1035913683047514136) (lf 130857453813792) (lf 4228128799)) (node (lf 14161633475) (lf 9371765739143089799212) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041038983332) (lf 138004682309640) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 6272640657369000624136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 7010501415318493364236) (lf 9739988966106397196292)) (node (lf 94569476931722) (lf 7114276888) (lf 1044943977549987910) (lf 94569476931722)) (node (lf 58829979607107) (lf 900819986669961270) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 138001460477984) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 688139) (lf 7305658332095684329492) (lf 2214731785)) (node (lf 34638307581975) (lf 1008892084881145884) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1116998268757917760) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881521099734106334) (lf 138004682637360) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48930482233367) (lf 109960491597896) (lf 909828289865531414) (lf 48930482233367)) (node (lf 69823216705567) (lf 126457259802696) (lf 69823216705567) (lf 69823216705567)) (node (lf 139653010940110) (lf 1026943867054456918) (lf 139653010940110) (lf 139653010940110)) (node (lf 3326241) (lf 6272559592575707807752) (lf 3326241) (lf 3326241))) (node (node (lf 18143888220177) (lf 16643981336) (lf 7969849213937586257956) (lf 18143888220177)) (node (lf 125907571875973) (lf 94565114216492) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 1130514566540247052) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 7010555456314998652936) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 882806691161735176) (lf 155653)) (node (lf 53330676293657) (lf 918828887084204056) (lf 8191327236412815376420) (lf 53330676293657)) (node (lf 1026930679425286276) (lf 1116987273641639980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 1103464382010146836) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 79174032212100) (lf 136348770959367) (lf 7010528436916257636364) (lf 79174032212100)) (node (lf 26941055131685) (lf 1144039658134208536) (lf 1044957171689521246) (lf 26941055131685)) (node (lf 927853687049044106) (lf 100061330178102) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 134705744511008) (lf 2007269) (lf 2007269))) (node (node (lf 401425) (lf 15033171975) (lf 7969786154746709934100) (lf 401425)) (node (lf 101717107957911) (lf 11543150636) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1144019866924826688) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249067201) (lf 138002266783818) (lf 17249067201) (lf 17249067201))) (node (node (lf 48930482233353) (lf 112159514853452) (lf 7305766419586253045782) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 123158993305676) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 139652943691934) (lf 1144050653250650198) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211559) (lf 7305577260705321746440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3277151) (lf 8191246156226359771144) (lf 1138823)) (node (lf 15235063971) (lf 100061195714584) (lf 7969849215037097885734) (lf 15235063971)) (node (lf 927851487757353094) (lf 105558753935412) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835916005) (lf 1103490770289606676) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42333143932933) (lf 9060401176) (lf 7969849200743446724620) (lf 42333143932933)) (node (lf 130304007577741) (lf 139648446742556) (lf 8560262138778398425162) (lf 130304007577741)) (node (lf 112713499443340) (lf 100062672404534) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577781943) (lf 1103500666968145956) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 918828887084204043) (lf 7969885233938512265236) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 12482723892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 109958277021768) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 1130512371275055172) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 125353386082390) (lf 891797393312579610) (lf 102815008792731)) (node (lf 35738356162593) (lf 868438) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1103463281693196296) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7969669054559328321544) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 7010429357724455305228) (lf 1409392645)) (node (lf 125355399856260) (lf 918844280247222296) (lf 891813893100847152) (lf 125355399856260)) (node (lf 5973286981) (lf 7114227764) (lf 5973286981) (lf 5973286981)) (node (lf 130307430383788) (lf 1103490770423824406) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046286980775231620) (lf 918820090991050763) (lf 7969669061156398088212) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 819740899725983772) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 9371864826031473524794) (lf 16040845519) (lf 16040845519)) (node (lf 9187586568371679461560) (lf 1103492970520854566) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85771907383428) (lf 918834388870463542) (lf 101165136347158) (lf 85771907383428)) (node (lf 1414162721943142426) (lf 123157516910646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6107521051) (lf 1144026463994593356) (lf 6107521051) (lf 6107521051)) (node (lf 3211535) (lf 138004682850378) (lf 3211535) (lf 3211535))) (node (node (lf 1946329101) (lf 1144040758518464614) (lf 127555697704992) (lf 1946329101)) (node (lf 5033730115) (lf 16643981418) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 1130511267736879112) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522875) (lf 891787497707929608) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 7231817308207136849932) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 136347495596056) (lf 1071984266475012144) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 837769591886659638) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023669) (lf 1130512368456482842) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 425995) (lf 891794094777696276) (lf 1302667)) (node (lf 12550856883) (lf 85767679016988) (lf 12550856883) (lf 12550856883)) (node (lf 5704933445) (lf 918839882737614912) (lf 5704933445) (lf 5704933445)) (node (lf 210015244697662) (lf 134702523875376) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 84023517546408279781031942) (lf 102263910383674) (lf 8560054944608236683286) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 123158187999296) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 1117015860944044116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490073) (lf 828739306377019400) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 12482723864) (lf 7010528450110397169700) (lf 4228112407)) (node (lf 55530505183301) (lf 864785692092792876) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238713586335814) (lf 1130493675819008012) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3293509) (lf 7453232278088559411208) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 999900281473581064) (lf 155659)) (node (lf 87046201075363972919787536) (lf 94565113888792) (lf 828759099599880230) (lf 87046201075363972919787536)) (node (lf 47833655337027) (lf 94565114265644) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266164902) (lf 137998641659924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 109960827576452) (lf 1105944) (lf 828759097855049740) (lf 109960827576452)) (node (lf 1351106279510458404) (lf 102265050841116) (lf 7969876249829001691198) (lf 1351106279510458404)) (node (lf 1679437) (lf 1035927976699134006) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 1130494776941264932) (lf 8121147479) (lf 8121147479))) (node (node (lf 96766755176584) (lf 15436144742) (lf 882806691967041556) (lf 96766755176584)) (node (lf 101717107859607) (lf 109962706092076) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 1144019866924957760) (lf 48934106603593) (lf 48934106603593)) (node (lf 1157564758855778496) (lf 134705745166440) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1269787) (lf 112159514902604) (lf 7305793441184017317910) (lf 1269787)) (node (lf 140200686117047) (lf 704596) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510338081) (lf 1144037459110920282) (lf 6510338081) (lf 6510338081)) (node (lf 3326247) (lf 8559955857719852957704) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3375461) (lf 8191327221019652587528) (lf 1204363)) (node (lf 12013887651) (lf 1026920777309929496) (lf 8560081977201117233194) (lf 12013887651)) (node (lf 1035941177349128326) (lf 109956934729780) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 1103509461987557396) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000834017446539126980612) (lf 126452897726488) (lf 7453376395475658784780) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 774704903854850076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 9371972910223507357750) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 138004682539044) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161240211) (lf 94567060389932) (lf 7969903248337021779988) (lf 14161240211)) (node (lf 12886417590) (lf 704564) (lf 12886417590) (lf 12886417590)) (node (lf 66526426767385) (lf 1144024264971337800) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211529) (lf 134706147917892) (lf 3211529) (lf 3211529))) (node (node (lf 837756402579759242) (lf 123154631229530) (lf 1044936278955327514) (lf 837756402579759242)) (node (lf 106115691421881) (lf 15435874394) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 137997836353544) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 6125012661583527231496) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 7969660049559096819724) (lf 4630683653)) (node (lf 56628540137507) (lf 1026930672914726936) (lf 7231979457584931782704) (lf 56628540137507)) (node (lf 57729259970569) (lf 123151745466420) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040902862) (lf 1130525562327777302) (lf 16040902862) (lf 16040902862))) (node (node (lf 253963) (lf 85771235786780) (lf 828747003763834900) (lf 253963)) (node (lf 11215908654132681342992) (lf 837755298638151708) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 630857) (lf 1144016568389894202) (lf 630857) (lf 630857)) (node (lf 2105595) (lf 134706147672102) (lf 2105595) (lf 2105595))) (node (node (lf 85771907383428) (lf 1008906381149601846) (lf 972859988789952534) (lf 85771907383428)) (node (lf 105015911276715) (lf 139650191573046) (lf 105015911276715) (lf 105015911276715)) (node (lf 745557) (lf 125351037157460) (lf 745557) (lf 745557)) (node (lf 3326223) (lf 138004682965080) (lf 3326223) (lf 3326223))) (node (node (lf 103364630364308) (lf 819740897712504856) (lf 1044942872669356064) (lf 103364630364308)) (node (lf 13356277955) (lf 94564040212524) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 1130514566271811592) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309887) (lf 6125057697579801018376) (lf 3309887) (lf 3309887)))) (node (node (node (lf 319495) (lf 3219847) (lf 101164465258508) (lf 319495)) (node (lf 32438747488291) (lf 125351037157400) (lf 999903583229689918) (lf 32438747488291)) (node (lf 972888033719779464) (lf 837769593363054646) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056439) (lf 138004682457114) (lf 2056439) (lf 2056439))) (node (node (lf 1695903) (lf 12214951990) (lf 130851816079380) (lf 1695903)) (node (lf 12550824083) (lf 1035913683047972892) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 105558888316992) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358953183) (lf 1103490772168654896) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 100065692762246) (lf 105562176667712) (lf 7453277321781414592534) (lf 100065692762246)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 139646433312852) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 8559919828922833928200) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 688152) (lf 7969786163542802956324) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 900814489514475564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 1130500272888872972) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 6494019600652427411464) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 7453340364479616499720) (lf 548883)) (node (lf 2885984291) (lf 112155286732824) (lf 891813892429758502) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 9371954890327439704108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1130494775867523092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 352267) (lf 9328558104) (lf 8560081960708442816524) (lf 352267)) (node (lf 97318390292645) (lf 10469670940) (lf 7969903271426765963326) (lf 97318390292645)) (node (lf 42336231399437) (lf 100061598629942) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 134702523777060) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570207763) (lf 1138794) (lf 7231979442191768993812) (lf 5570207763)) (node (lf 105015642841239) (lf 11543461932) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348761) (lf 109956934828104) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 1130511271360757822) (lf 3219847) (lf 3219847))) (node (node (lf 50029859659795) (lf 6040485899) (lf 8560199059796312801302) (lf 50029859659795)) (node (lf 140200551866527) (lf 15435874388) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752589668568) (lf 139646433312858) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309867) (lf 6124994647185017716744) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3506533) (lf 5534689831825006821388) (lf 1597587)) (node (lf 55528894341157) (lf 102260353220632) (lf 7453340383171314171946) (lf 55528894341157)) (node (lf 57729259987013) (lf 112156226453556) (lf 57729259987013) (lf 57729259987013)) (node (lf 58830516477995) (lf 1130488178931875862) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552868493) (lf 10470088732) (lf 5682272796012252938260) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 864776894657495068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 7527136375461634375738) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 1130500274633703462) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46730922074131) (lf 9060384820) (lf 693636808134836246) (lf 46730922074131)) (node (lf 136352328261814) (lf 15435874356) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007624) (lf 1026932871938080844) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326217) (lf 1130525565549002822) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 136348770959450) (lf 1044925280483049504) (lf 18143888236565)) (node (lf 141300197695665) (lf 125359358771296) (lf 141300197695665) (lf 141300197695665)) (node (lf 1035953273856082082) (lf 1130494775062216712) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 7010456377123196321800) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 675616912067182604) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 1008918473160097816) (lf 8560145030894435418160) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 7114276916) (lf 57730333745161) (lf 57730333745161)) (node (lf 860209) (lf 137999044313114) (lf 860209) (lf 860209))) (node (node (lf 385055) (lf 1026906483658555403) (lf 7969687075554907602964) (lf 385055)) (node (lf 11879678096) (lf 864776896402423836) (lf 11879678096) (lf 11879678096)) (node (lf 12396644405983100600336) (lf 1008908577555562554) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2105581) (lf 138001058709546) (lf 2105581) (lf 2105581))) (node (node (lf 30238650343447) (lf 918836583665713163) (lf 7305649325995941199894) (lf 30238650343447)) (node (lf 9224227824150620029098) (lf 12482936890) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794701) (lf 123151745499220) (lf 794701) (lf 794701)) (node (lf 3326229) (lf 5460866824533992112136) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 85767544340504) (lf 999917870841004064) (lf 1302559)) (node (lf 13624729795) (lf 819749695819005996) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1103509461182251016) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 7010501413119470108680) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 3408255) (lf 909804095509102604) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 139646433148952) (lf 909834889216999492) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 138000118136864) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 13422362635) (lf 8560027921910960783380) (lf 2214731789)) (node (lf 1387137825643986964) (lf 85767947468828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 1144019866924777536) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388959) (lf 1130525564072607792) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 13745439023113) (lf 918844280247222283) (lf 855785094336987158) (lf 13745439023113)) (node (lf 69823350956087) (lf 13422477384) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658223678075989245982) (lf 7114276950) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211553) (lf 666607513789169672) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 15301640216) (lf 1044936279626416164) (lf 14966841503)) (node (lf 125907840311491) (lf 94564040474668) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 1130507969470382092) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162443) (lf 8191120055436793167880) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 7305793433487435923464) (lf 1138821)) (node (lf 3422904355) (lf 125351036878872) (lf 1044936279760633894) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 1008906378532012084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032805) (lf 138001058529300) (lf 8121032805) (lf 8121032805))) (node (node (lf 1400971) (lf 112155286503435) (lf 909828289194442764) (lf 1400971)) (node (lf 95119232770189) (lf 125354795368476) (lf 8560181070686570725444) (lf 95119232770189)) (node (lf 5167947789) (lf 1144014369366655030) (lf 5167947789) (lf 5167947789)) (node (lf 16712130791) (lf 1130511269615927332) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 17046757502) (lf 7305793440084505690132) (lf 10134659219)) (node (lf 135801968320663) (lf 11543593004) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 1117002666804412488) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 1103509464806129726) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 7114227723) (lf 765696601867157530) (lf 85232590831888008332066826)) (node (lf 1144019871287689374) (lf 737366) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 17181712600) (lf 9372063008604333998182) (lf 17181712600) (lf 17181712600)) (node (lf 3457325) (lf 7010438362724686807048) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3457383) (lf 6124985642184786214924) (lf 872488965)) (node (lf 125905692565637) (lf 105558888153112) (lf 1071965574374408234) (lf 125905692565637)) (node (lf 4899528713) (lf 6040485940) (lf 4899528713) (lf 4899528713)) (node (lf 1630361895557480490) (lf 1130496975025029142) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 85771235524636) (lf 828744804740546580) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1035913683047710748) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 8486367067296275890234) (lf 14966972619) (lf 14966972619)) (node (lf 136904835801273) (lf 1103489671985922086) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801155093) (lf 6040223755) (lf 7453178242589612261398) (lf 46732801155093)) (node (lf 34638576050203) (lf 102266795671606) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007624) (lf 112156226535500) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260685) (lf 138004682817606) (lf 3260685) (lf 3260685))) (node (node (lf 1946378253) (lf 1117015860944044039) (lf 891809487940616224) (lf 1946378253)) (node (lf 1153027620231119024) (lf 136354743648356) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1603338648727339044) (lf 134702523547656) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359035) (lf 747672307484590088) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 8559964867118130970636) (lf 13221601413)) (node (lf 100066766635142) (lf 123151745450008) (lf 8560181059691454447664) (lf 100066766635142)) (node (lf 128107668906183) (lf 1144037459110920244) (lf 128107668906183) (lf 128107668906183)) (node (lf 811091) (lf 1130500273828397082) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 11543830572) (lf 792714901499150356) (lf 1187979)) (node (lf 3691421747) (lf 918820091930968092) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 1144016568390074426) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 1130514568553513002) (lf 1941693) (lf 1941693))) (node (node (lf 84022336846697872777953286) (lf 102260621656075) (lf 7010510428015306260502) (lf 84022336846697872777953286)) (node (lf 9224227823600260169882) (lf 112163071557696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 630813) (lf 136347495645268) (lf 630813) (lf 630813)) (node (lf 3277079) (lf 6051162634893771505672) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 1116978477548142616) (lf 828753601907441700) (lf 6375612447)) (node (lf 15235375299) (lf 7084387488397454164012) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103463281961631756) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 828753600028393480) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 8560027917512914272268) (lf 79791760533807327459983364)) (node (lf 102266125508746) (lf 136347495645208) (lf 130855172767814) (lf 102266125508746)) (node (lf 99739700883462732043010058) (lf 900819987072614454) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 138001997414432) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1138772) (lf 7305676346494193844244) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 1026906483659063324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65427317907527) (lf 1008911876090445888) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445881521099734106302) (lf 138001461477438) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48929945346057) (lf 109960223178824) (lf 999900282413105174) (lf 48929945346057)) (node (lf 69823216672815) (lf 13422641224) (lf 69823216672815) (lf 69823216672815)) (node (lf 123160269275294) (lf 1117015860944044118) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178789) (lf 6493920521460625080328) (lf 3178789) (lf 3178789))) (node (node (lf 35736342732825) (lf 17046683672) (lf 8560145024297365651492) (lf 35736342732825)) (node (lf 125907840311429) (lf 1116987273641623596) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 1130525561656688652) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 7305703361494888349704) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3277139) (lf 891813890416492552) (lf 286725)) (node (lf 87045020344130017658339344) (lf 94563637493784) (lf 828755801064947750) (lf 87045020344130017658339344)) (node (lf 1026932878448541828) (lf 1008900880974168108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 1130485979774369812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 900799099506311300) (lf 85770966892568) (lf 7453250294686092181516) (lf 900799099506311300)) (node (lf 26941055131661) (lf 94568469331996) (lf 130856783380574) (lf 26941055131661)) (node (lf 113263389532298) (lf 100061598613558) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023543) (lf 138004279394336) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 15033491552) (lf 8560081965106489327636) (lf 9731940489)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 9371954901322555981888) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249018081) (lf 134704671424600) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330573015638421454868) (lf 112159246434380) (lf 7453340372176197894166) (lf 10330573015638421454868)) (node (lf 106115691405495) (lf 125358016593996) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 1026943867054456922) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7453151213295266594824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3318163) (lf 8560181037701221892104) (lf 1204359)) (node (lf 11476983971) (lf 100061329932312) (lf 8560145025396877279270) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 105559156588596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 1130512368053829652) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 42334217805837) (lf 9060433944) (lf 8560145011103226118156) (lf 42334217805837)) (node (lf 103915460010125) (lf 774704901304713244) (lf 8560289168072744091736) (lf 103915460010125)) (node (lf 129756131049612) (lf 1116992771199811638) (lf 129756131049612) (lf 129756131049612)) (node (lf 1144050661371723958) (lf 1130525563267301412) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12013723795) (lf 94563637493767) (lf 8191246162823429537812) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 12885426228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865689) (lf 1117002666804428872) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 1103500669115629636) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558611) (lf 136348502523990) (lf 972862187813208090) (lf 102814874558611)) (node (lf 175926223028272) (lf 16643981398) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459523) (lf 1130484879457419272) (lf 7181459523) (lf 7181459523)) (node (lf 3260721) (lf 8191029983444245594120) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483134469) (lf 3539307) (lf 7231790286609372577804) (lf 2483134469)) (node (lf 1026915284114751620) (lf 109956800512024) (lf 972878686393663536) (lf 1026915284114751620)) (node (lf 7047028805) (lf 136347495596084) (lf 7047028805) (lf 7047028805)) (node (lf 140203773452495) (lf 1130512368188047382) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253969) (lf 918820095219302428) (lf 8559964871516177481748) (lf 253969)) (node (lf 4362477615) (lf 8412535038512355262492) (lf 4362477615) (lf 4362477615)) (node (lf 1071978770998051014) (lf 102260353433658) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9445854496202495295672) (lf 1130514568285077542) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85771907383428) (lf 100064886947894) (lf 855766396733489174) (lf 85771907383428)) (node (lf 105016045559979) (lf 125356540198966) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909905995) (lf 9150611993433217990732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 1103509466550960216) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 136348770959466) (lf 15973416992) (lf 86322065875085)) (node (lf 5570601027) (lf 17046683754) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425509) (lf 1103490769484300296) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211583) (lf 909801896485847048) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1105927) (lf 3506553) (lf 7305604284502109274124) (lf 1105927)) (node (lf 1400875) (lf 139646433132568) (lf 882809992917844030) (lf 1400875)) (node (lf 128106595131529) (lf 837769592289312822) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007267) (lf 1130514567479771162) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 1138740) (lf 909808493555613716) (lf 1695883)) (node (lf 12282388643) (lf 85767947452444) (lf 12282388643) (lf 12282388643)) (node (lf 5704933397) (lf 918839883140268096) (lf 5704933397) (lf 5704933397)) (node (lf 1720444884563509310) (lf 138001058758704) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615985488019) (lf 1116994971498381370) (lf 828759098526138390) (lf 100615985488019)) (node (lf 12953559197) (lf 125357211287616) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 1144037459110920276) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 7010393326728413020168) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 12885426200) (lf 8560054952304818077732) (lf 6375596055)) (node (lf 55531042054213) (lf 864785692495446060) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 1130494775330652172) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3342661) (lf 7969741112153366380552) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 1044936277747367944) (lf 286731)) (node (lf 87046201075363972785569808) (lf 1116987273641295896) (lf 7010555472807673069606) (lf 87046201075363972785569808)) (node (lf 47834058006599) (lf 1116987273641672748) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 1103472078591655956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 1138712) (lf 7010555458514021908492) (lf 1138699)) (node (lf 1351106279510458380) (lf 105563585773596) (lf 8560172060188781084734) (lf 1351106279510458380)) (node (lf 5167996997) (lf 100062672355382) (lf 5167996997) (lf 5167996997)) (node (lf 8121147447) (lf 1130496975964553252) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 15436177510) (lf 891813891221798932) (lf 1204243)) (node (lf 135802102669479) (lf 112161729380396) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 918844280784126024) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 138004280049768) (lf 3162371) (lf 3162371))) (node (node (lf 32437673631771) (lf 1026932871938015243) (lf 8560172038198548529174) (lf 32437673631771)) (node (lf 140200686117023) (lf 737364) (lf 140200686117023) (lf 140200686117023)) (node (lf 794657) (lf 125351439925338) (lf 794657) (lf 794657)) (node (lf 3195179) (lf 1071938084301602824) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3391845) (lf 8560262102494514708488) (lf 1335435)) (node (lf 15235113123) (lf 1116992771199516696) (lf 1044936280029069354) (lf 15235113123)) (node (lf 1646665) (lf 109957203165236) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 1130531059751780372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017453136398098442) (lf 7113736203) (lf 8560181039900245147660) (lf 81000834017453136398098442)) (node (lf 8707655931444491223180) (lf 9150359765465805717532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 647243) (lf 9371981917422762115126) (lf 647243) (lf 647243)) (node (lf 206716307161176) (lf 1103475378334548006) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7748434236364146507923) (lf 1026915282369413164) (lf 8191327227616722354196) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 737332) (lf 136352328261814) (lf 136352328261814)) (node (lf 103971162662587912732344344) (lf 9150593976835685220424) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227913) (lf 138004682801220) (lf 3227913) (lf 3227913))) (node (node (lf 837755303000948874) (lf 125351037190155) (lf 8560181047596826542106) (lf 837755303000948874)) (node (lf 106115691389105) (lf 868442) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1103472077786349576) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 6272586614173472079880) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 8191020978444014092300) (lf 4630814725)) (node (lf 56628540203047) (lf 109958276907032) (lf 7305766433879904206896) (lf 56628540203047)) (node (lf 7047159881) (lf 139646433148980) (lf 7047159881) (lf 7047159881)) (node (lf 17047609550) (lf 1103509462121775126) (lf 17047609550) (lf 17047609550))) (node (node (lf 385035) (lf 85770967367708) (lf 7010456383720266088468) (lf 385035)) (node (lf 106114751766673) (lf 837755299711893532) (lf 106114751766673) (lf 106114751766673)) (node (lf 794701) (lf 102260621885498) (lf 794701) (lf 794701)) (node (lf 2056429) (lf 138004682555430) (lf 2056429) (lf 2056429))) (node (node (lf 10470203524) (lf 1035927979182309430) (lf 999881586956828694) (lf 10470203524)) (node (lf 105015911276699) (lf 105565599039546) (lf 105015911276699) (lf 105015911276699)) (node (lf 745549) (lf 7114244180) (lf 745549) (lf 745549)) (node (lf 3195157) (lf 138004683014238) (lf 3195157) (lf 3195157))) (node (node (lf 103364630364300) (lf 837755296490422296) (lf 909835981346619424) (lf 103364630364300)) (node (lf 13624713411) (lf 1008900880973856812) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1103500665089097736) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 6272631650169745866760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3416479) (lf 855760899175350284) (lf 581639)) (node (lf 58827831894059) (lf 126450683002904) (lf 1044939579503476798) (lf 58827831894059)) (node (lf 1044945627757707400) (lf 7527136373262611120182) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023651) (lf 134701180551200) (lf 2023651) (lf 2023651))) (node (node (lf 927828394321723526) (lf 12483354682) (lf 828752501322055700) (lf 927828394321723526)) (node (lf 837769598262853778) (lf 85769021194268) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704818709) (lf 105559156752448) (lf 5704818709) (lf 5704818709)) (node (lf 141304358953151) (lf 1130512369932877872) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 100066162565254) (lf 1035933476740448320) (lf 7969786155846221561878) (lf 100066162565254)) (node (lf 35738356244535) (lf 139650862661696) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 1144050653250650196) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 1071933686255026184) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 704536) (lf 8560081973902582349860) (lf 14966579355)) (node (lf 97926681115943859833552900) (lf 918828887621337132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805726957799) (lf 134702523580428) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260743) (lf 7010528434717234380808) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3211609) (lf 7969849198544423469064) (lf 548899)) (node (lf 2886000675) (lf 5637570584) (lf 909828290939273254) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1116987273641803820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1130496974890811412) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 614411) (lf 102258473893899) (lf 855785093665898508) (lf 614411)) (node (lf 103915728511147) (lf 10469687324) (lf 8191327250706466537534) (lf 103915728511147)) (node (lf 630853) (lf 1008906378532274230) (lf 630853) (lf 630853)) (node (lf 7986798679) (lf 138001058660388) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 16644104312) (lf 7305766418486741418004) (lf 1812127763)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 109957203263560) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 1130512370872401982) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 123154362794068) (lf 8191327228716233981974) (lf 50031738740763)) (node (lf 140200551833759) (lf 868436) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101313240) (lf 1144050653250650202) (lf 15101313240) (lf 15101313240)) (node (lf 3375405) (lf 6272568599774962565128) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3539301) (lf 5682263784414951669772) (lf 1597603)) (node (lf 10773132750418740527108) (lf 1008908577555300376) (lf 1071961176327831594) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 1117004865827602484) (lf 40136939708425) (lf 40136939708425)) (node (lf 199018786078794) (lf 137998775877654) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 112710479093893) (lf 10470121500) (lf 675621310113693716) (lf 112710479093893)) (node (lf 3288719403) (lf 918820090991247388) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 864793388674187322) (lf 6375989323) (lf 6375989323)) (node (lf 141303956185305) (lf 134702523793446) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 29139004465171) (lf 5637570571) (lf 6493947550754970746902) (lf 29139004465171)) (node (lf 16644571321) (lf 868404) (lf 16644571321) (lf 16644571321)) (node (lf 15034163400) (lf 112157300260940) (lf 15034163400) (lf 15034163400)) (node (lf 3178765) (lf 1103509465343000646) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 1035951068658057312) (lf 101166210138144) (lf 18143888236557)) (node (lf 869299194305118384) (lf 126458870415456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1130496974085505032) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 7305604282303086018568) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 6493929530858903093260) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 1117004865827602456) (lf 7305793455477668479024) (lf 10847144912193109417990)) (node (lf 119310502125765) (lf 136347495645236) (lf 119310502125765) (lf 119310502125765)) (node (lf 24696913968) (lf 1130493676758532122) (lf 24696913968) (lf 24696913968))) (node (node (lf 647199) (lf 1035913685531148316) (lf 1071941383641841684) (lf 647199)) (node (lf 105564995944592) (lf 864776897476165660) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839167571) (lf 1026922976333479994) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 1130507971483648042) (lf 2105533) (lf 2105533))) (node (node (lf 47830836387863) (lf 918836587893719098) (lf 7969732112650693017622) (lf 47830836387863)) (node (lf 9224227824150620029082) (lf 12482986042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794653) (lf 125351037190228) (lf 794653) (lf 794653)) (node (lf 3162391) (lf 5534653800828964536328) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 1008892084880637976) (lf 1044953867785797664) (lf 2214846491)) (node (lf 14161600707) (lf 819749696221659180) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1130531058946473992) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473729) (lf 7305649318299359805448) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 3441023) (lf 972854491231813644) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 123151745499160) (lf 1044942878038360132) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 8486367065097252634678) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 138000520839200) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 13691314252) (lf 828753600833699860) (lf 3288473613)) (node (lf 169328347742228) (lf 1008892084881113116) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106488855) (lf 105559156768832) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388927) (lf 1103509463866605616) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48929945346069) (lf 109960223162440) (lf 882806692101259286) (lf 48929945346069)) (node (lf 69823216705591) (lf 13422510152) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 136347495645270) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 6051198663690790535176) (lf 3244321) (lf 3244321))) (node (node (lf 999903581552459926) (lf 15435874328) (lf 7231979450987862016036) (lf 999903581552459926)) (node (lf 125907840344261) (lf 1008900880974118956) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1103490769752735756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 8560054936911655288840) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 8560172030501967134728) (lf 1204357)) (node (lf 11208532131) (lf 126450682724376) (lf 130854233096230) (lf 11208532131)) (node (lf 113812943986883) (lf 1144014369366392884) (lf 113812943986883) (lf 113812943986883)) (node (lf 7047258185) (lf 1130507970007253012) (lf 7047258185) (lf 7047258185))) (node (node (lf 1663115) (lf 9060384792) (lf 1044936278015803404) (lf 1663115)) (node (lf 103915728511141) (lf 126454307012636) (lf 7969903275824812474438) (lf 103915728511141)) (node (lf 112713566560397) (lf 1008906378532306998) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 1103490771363348516) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 17046790270) (lf 7453367392674450538516) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 136350985551916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 1144024264971288648) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326211) (lf 1130531062570352702) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897477251082) (lf 136347495596043) (lf 101165404782618) (lf 85232590957989897477251082)) (node (lf 1144019871287656606) (lf 15033172054) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1859683) (lf 1144050653250650218) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 7231799291609604079624) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 6272559594774731063308) (lf 1409359877)) (node (lf 94569074278532) (lf 1008911876090232856) (lf 7969903260431649685546) (lf 94569074278532)) (node (lf 57730333745223) (lf 123151745450036) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676941) (lf 1130500273559961622) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 819740903416971292) (lf 7010438369321756573716) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1116978477548339228) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 9371810782835944980538) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812360920) (lf 1130511269750145062) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46732801187861) (lf 126452897726516) (lf 8559982887014198624278) (lf 46732801187861)) (node (lf 32439015923739) (lf 105565330604086) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087627) (lf 1008918473160212556) (lf 6376087627) (lf 6376087627)) (node (lf 3293453) (lf 1130525565817438282) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1117015861950873696) (lf 104465953177632) (lf 18143888187405)) (node (lf 1153027620096901296) (lf 139653278580836) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13134550210374361710628) (lf 138001058430984) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391803) (lf 792708304429383688) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 6272586616372495335436) (lf 11074183301)) (node (lf 126455045701766) (lf 125351037141016) (lf 7969903263730184568880) (lf 126455045701766)) (node (lf 119310502125705) (lf 136347495776308) (lf 119310502125705) (lf 119310502125705)) (node (lf 811059) (lf 138001058578458) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 11543085067) (lf 101165002129428) (lf 1187975)) (node (lf 3959857203) (lf 8265060165114212745244) (lf 3959857203) (lf 3959857203)) (node (lf 102157552558725185994768402) (lf 7527172407557188288576) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058959936815292) (lf 1130525563669954602) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 84023517438318590189256710) (lf 102263910252602) (lf 7305658333195195957270) (lf 84023517438318590189256710)) (node (lf 12953559227) (lf 12885590080) (lf 12953559227) (lf 12953559227)) (node (lf 12839366270349736509468) (lf 139646433181780) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3293463) (lf 6124949611188743929864) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 1144000075715018776) (lf 7010510435711887654948) (lf 2080595991)) (node (lf 1613893) (lf 837764094328520748) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1130484879725854732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 7010510420318724866056) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 9059893259) (lf 828753600296828940) (lf 9740205138888510980100)) (node (lf 837764100167843978) (lf 139646433181720) (lf 1044946176573243466) (lf 837764100167843978)) (node (lf 99740291233317385788735498) (lf 918834385179476022) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 138002265882656) (lf 1728691) (lf 1728691))) (node (node (lf 139273) (lf 1106006) (lf 828759098391920660) (lf 139273)) (node (lf 11437512780695877238806) (lf 85769021243420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 1026926274868363328) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099733975230) (lf 134703329247300) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143619751945) (lf 109960223211592) (lf 1044936278686892054) (lf 18143619751945)) (node (lf 69823216672799) (lf 136352864600136) (lf 69823216672799) (lf 69823216672799)) (node (lf 139653010940062) (lf 1144037459110920278) (lf 139653010940062) (lf 139653010940062)) (node (lf 3195173) (lf 828743704423596040) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777241) (lf 94561490010136) (lf 7305793448880598712356) (lf 53328528777241)) (node (lf 1026932878649893058) (lf 1144008871808499756) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805726941383) (lf 1103509461450686476) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 7969786148149640167432) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p38830 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132414186cb0d920a741508ee31df6025415b931103aa07d40f88f4f1ca63a249a2806b0202036c3a387190f0e4c94767934f26aa0e8c17c839aa6231c5426482a10da21b3436586c926220e841ce8307077d4c46744871509920a8477d93891bb60a747718ecf00da0adc04a82830d961b249ac931107360e8c9a55375a6ea1e0a9c4c71500b64e64966532580ea087c992825ca6ff077c0ae53118e2a13241508efb053a3b8c10b82b705f24dfc9884b03859a4bb4128475990d61e0a38ac71501ca4e9a38ace0309924e8474480f501221b4436793a31dc60acc9c893a701d207d40f881ed1e9e394c73681cf036e1c540bc817327511c5608b806b268a4d64364938901b60af4767825d05f205743ab87590e221c543b98769041206740cd856504de2c0a9d3c4c927421b2c36493a6a75338cc6ed805f25e94e4626493a10d961b249c893a7a6da0e729c8ce0309923a2401993831cda06dc9d18ee30da21b3c159821f1d9e0af4036803701ea4d6404880ed03ea07c42458f4f1ca63d149a281170a924e429d2c86d0ed14e8e70184c927423a2407a935901220a0c36586c9052a0a047568033006e011c9c18e6d036e02a439b87110ece4e8c1ce80ed03ea07c42458f4f1ca63d1408b854903394e8e264936d27431b44367939f8d960ac415a939b813a4e6a9ccc4c90da21b3c36586c901ba03841ce82cf27320ac49cec2b527370884140539989921b2c07086c9073a0b3c77d83a32676038c06e82830da21b3405a8107090e3a241df8ddb1e8a4d641838069012e3b3c15c934aa72f12f42c2539590d61fa29c9c4b100de078c06d87430e8e1c4438c87fd0fda13542b18414a723067406d938f8ed24e36436874489931324788538b8ee608229c4c11700d64e229c3c6cb0d920e7407783a3095a081c06d937da69a1dca9a4c6cb035b026c0d65341a69206dc04c8e0291b719e4336807300ea0c949a044c9a6d63b8c36586c911b60094013807101be03a49958ddb073a39b41d78e892692132477d48db8d961b2446d8efb075e0e7407082d091b74dac77188db050a3ab41438e0300b6026415b86cb1d124d649c38ddb099206cc05e80e1267606b417c8309060e39b47298ecf022e085c9be44c980d204049ac82b7012a13240fa81f103da3d3c7298e6d268a05e408b80db27131d0c3a287470e221c5438c87730ed21d6c104819d0ac6057a264c2b7012a1b2c36483a1073a0c2418383a31ca63b3c0bc84c8a70f016c9c2c10701094e0e0f6932aa70304740b444c982024d6403682070ee61ddc38887190e861cbc06d84c901014dfe03682510f061c4439580fd26b24df40bc800500f54df6036817902ba09449bdc75d10921e229bcc15d00f64dde3ab937590d61caa9b9c77526e321b43a7536f90e6214a9b6c3af1e214dae3659369813a09f296cc09f25b14cf638e878a91b71b245908b1511b607d499e8f4e91b71b2c36488db07394d9e0288084a6cb21bc42048db9e220e8c58e86cb161223849ae8ee304de236c46f8249075e4d2c77d5363861205a29b0c10905a94d7e3c580db0e3a1d2a9a8c6cb26a14d76365827c84934d64744424184820084124535b88ca02229acc1d50d96075c0ec8e6d1ca64d5e04d935081a303540689355842e09429a9c5851e9d4c469888e52a6a304940d8534f859a036c3d0934d90d61d0a9a5c105059a1e84388874301b612bc2589342a69306cc0da81b71c66380c9a3c05901794d1625c84b726873cf49778f44a6831b2c36480e907414cfe4278eaca67b15a4589533b8d961b2499cc0e107414cde03a884f843e0972044c07101111c96392884ea66b1a243729333a5661aaa998c077079a10a2997c023006e08fa996c10b05a94cae3659329813606c2993c4c10b094ad634492b4a64b0c1c788531186123c42980d3110f7908ae114822b0d0121c61b393008e531ca44385323816612aa990c6890dcd4c3698687bca63f0bcc98ec85f263721bc3d647298e52217435753198d3e1a0c384832b0d854c5e1128038a62b1ca43e853138d2a1b9a3dbc7d10f5f21cc3db47238f5e0ea439187d4a62321cc3d5530f82b20bf242bc8570cc51d96364869b0df91c9e3938764a61b21cc42e530b8e461eec17e480f90e6203a984c6cb06ae0d64175827aa60f218c3d75305806600d42da5303845e09ea980c0b3039d4bfe38086c0a5fb007c01a8400a5f7088c11092eaa5f34bac97bc09d044209ea97ac07125e7042c04252f180e211a4044448387aa120a977c09f09760f5424552ed8f0621ac3d0435b8d960d841ad52eb8d960d6a974c0e101c615f2973c6c90e0a4b961b286de889f113c21c9026a5c701dc21252e18fde4b7e424875c8bd7109c2f585f50d014b7607380eb0071089611182250d014b6e03b84bb08494b6625e848aa5af1af429e52d5898a03ba969c12309c14b4634e86c4a59f00d40a652cd80e20212965c11d028d1b1e29986c699bb1b243658cdca59301c42338086a58f13543f4886b0ff9120e04f84bb090515fe6e685491ba515ee2bf80ed0af54b1682d817b21494b0e1b486dea5830d9c36f52bf8d5a16f495ec85f105f21bc41752bb82464ae609681cca56f1a243058611256b1ab437292b390ba4ac64398870a55f04b40d552ad8d1e1aba955c2e306de0d02954c2c90519) (ReplayFast.packedGroup 6 0x12b4a57c64f1d9d52b63e688270edd52ae98e9440a7bf4f7c06d54a980b60a74a53c221047d52963a280daa71f0cf406d938f0335528e04e8714a9431b2c04e829504fd51ce0ba9472a93f5034103549d843e4db2a4dc05f2649526619e819aa92f01a407980a900fa5256a05873aa927045c0ae5491867a09caa47c5631b31523636486cb03da0e72a45c64f1df5522604a8272a8a3514406d47ad90de1eb2a43d32b290b047c0e9545381361b44365801f00be016ca29548386e60e9aa40cd950a9a35b23a5c74b28ff12cc06d547d8c9e3a22a3dc87528f321bc3df547780d203ec0ec820702ba51d69db87769c0f4cac08f9351286e381ca39c17f1c6d51c607082d8a8df50c416f931ea8db01c402992f2a8d70424a2c5469900a519e3e78740a8cb0f34212546380be052a39fc795104e1cfa9f4c09902120a849f4546190c21f529fec37327f9517e4349430a8bb161c2bd545ba6a251263649448a8b30a8416a5457887a4d3606d934d00f9515600f805128a7074c0d7545190921d22a27c6bd0665513607080e92775512e039811d02d95126076864f1ca5511e36486cb075e0e6aa18c6890d5921864318860978f511c4fc4ba58e96036a5b5ce6126a2390a5acc6cb16b21b245e386d10d9a2e941b6837306ee2dac5a583b906562f1459b89f90d120b7ca1882f30f6a1f6c43486af288f149c5cb543193f204f45cb487ba6a2397a40ac815105621ea5d2c6cb16b22ebc3648bc7174a1a4c2b486e710ea21bc3df9430a62b0b7c1794cdd85023b5a63cc3a30d9631e4a238cdc9a1b0ebc72f4c798d9231e41b783771a1931e63648cb306e631e23dec3a7262a1ef2a23c37518d951169e786498bba1922a21c6930ace1b9aa20c2df05e14d7604d935ca87f07b41d0535183d64d42a1dc09b0d9650eaa1ec09b0d9600f401f8df51c3e50ee08f81c7035d50e61718377068550de0bc81751c1950c61a182df166d1d3e3a7886d0e59237e46f84c88aff15fc6d548df91be50c4a1ac6c9286713143275431962a1b245908b130ad23c2a9e0c2b705723ac29c4c06b1dbe3b6c9e081e7271150be1e48018a85b50941d054058d921b2ca02542b820e4f7246fc8df099250a458a86c916421b3436580ed098a0e842cd8307162e159476454298992503e364864ea68f047c9c15325843e08fa976c0e101ca4d1a704d2ed1c12377c0da8de09c1306fc0db8e08a5db383472a81bb1bc5237e46f92ed09924dac16186d1284e007c0288053281e4e0c0e7810113c24eac9b59325150e2c4409d8e16a84f01c436480852847038c327536380e607c49b153258d92085ca11932491bf132436488df284b03b432748df89924fdc97682b900da1b24365839d0746237c9a79423895a193a976c2b926d61b2436581d5018e508c1d0839d05f20e8c97680d0a7fb0b7c9fe53f3a7e638d40eb8e36a847075473a81d703b2396c9a88e3ca5e30154978542183ea1612a0fc17900f5507676e92ef1db5506e04e86cb04fa0a0414182112649506606d9417a7664d52a0ac85b0f0d504e71e8e171b6e50460ba815ca81f1b4400f805100aa014c9c193a11bc6073c7388e0d1caa06ec1458a86a81b1ddca05c85b0e5d5026039816ea80f37349778dc8a7e301b49f8540583e20c241d0540382f2081aa00c06b01b64ed40b253ff820a036a9fec2f126020d0a9fdc8730f794fe607683a0a7ef040407e8daca7eb4c7435653f383b2077c72a53f1807e01ea3d6c7ad05e14fbe4368738a7db0be49aa53eba56220b29b7c66326de20b29f4c05b01794f9e3c293e590da1e3a9d9d3b30f0d4f8e03693cea79713049e553e183ae06dc06d80ab27bf1d0c4358736a7bb026402880bc8e431b44028805303a11c763f980db0e421d32388c7830f161c4438e872b0fe24eb29edc74701b54eb69d6807ea7b3036c20b874727af216c3f653d5853a09f29e9c06d00de3b0a9e8c21105014f3e10b8252a79b0f2427f841ca7971b242c253c980660a029e3c06d0d9609449aa821105023b4a9a8c09b26a14f169778f34a7871d6c0ae53c1821e045c9c18e5aa77f01ec002815ca77b02a416687390f4721b43d153bb80a602129dcd3b501b54ec69d880daa76f216c3ad53b58eb64ece42d8746a7631d2496f815c8f531c743d453af83be078c72653ad8012105a9d5c093012a396a9d4c86b0ead4e9e03a8084a74701ac02080fb02f24e6603d939181b64d369a6872aa71313fc0b2536d80ea0c1c12e476d90921db2988ce9d1b6210dc75047158d964e22264c6d10d9e1b2c264871501324c44124936d055a4e261138280a6db092438c8f10a6b30e8c10347198d961b241d78307073509261248718a6970be41d18b02a5db4bb41664719a6223ab4767821300da1c5404c939909921b2c364934b1df60a647718095057a4db438c83a1073a0be41d782510f0e216c46d874701de12b406d471989921c5414c8ee3057a025403686cb0d9207d47a7934501b61d1c38c878726aa0be49ac536d8e2a3a249cc80fb1bb601449665359a6da0e6a9a5d3111d5a3b3c10987150132132414186d10d9e1b2c16182ad050200cc9c18e6d01264d2c99281011d114d2e365871501320a040149399095a4d1407781f51e9d4c9615c806d0d961b2406d934f0e8e0e8c38c839b0f0e0be412853118e2a)) (q (ReplayFast.packedGroup 6 0x1d2c72c809329261d5c3ae886b10921cac3a494b101b6268c7468c79808201ea4d1c0fb01c20394034807b007600f46f393e9017a3ad414e93c08e97056c0ea80e1109e1d2c16c8e5c8e970754427874b02f203ec03494930eae21ac39594711bda00f403d484f82f203ec15c93788f133b8ca508eac86e30dc4368815b039e1d2e034817903aa1d2ca49875710d61cac3ae88490f1205e407d81d501da01a4364937900f60ae415e800700823a4c12a94b50bba194c771474b82f203ec0ad81d526f20ae415e8e5d296a396a1b8c6d102b6073c0d9817901f605440ea80ed01ca01a472c8093022e524c3ab875d0eb621ac424885b0e561d243b5819b033a0dc476392ef090e127c7618ebf087a010c03e43718126075433c866d0a923b240fa83291d7631e41b8847901b5056e99f93ad03de03b436494a30e961ce4750815a8e731b3404a80971cea507427f859b0b1a268a0adc15b294603b4364864f1dc5056e9d681ed26a2075407280690d9603fc0ad947302f239ec9ac8e0d057e00f408f80db035e1d0c0d9886b0e6e02a41418289109e39c20adc0ff02b64eb40f681d500d21ce4002943d02ba0afc9dc473981fe1d2c0ad93ad03da075407680e901ca01a43658739035e00cc01a810f091605743ae88490e921fbc06d82bf04be3c6479085dd0c064f3478b473980f23ca49df81ed1e5252bc0d9874b02b64eb40c68b5903aa01a406d87430e8e1d24a29886b10b6212439c87730eb61f2c143826b02c639dc77482090ace0e12a57c2bf056e3ba2794c1b30e9607b40ea80ed00d21b2479480ff28a6036c15f864f1e4151fe2c684ff19a1514e0ad93ad03aa01a436487430e8e1d24435885b10921dcc3ad815d02c604449ac94cb0412159c53f53599bc650ec7064f298366528c0c68b5903aa01a405080f30e720a0c134828901b61d0c435877326b2213e10f9453047d1ce6079874b02b64eb40f681d501da03a403480a9292e1cec39c842f10b621b43ad874502c6036c27f82bf1e2e3c84301842a8e9707bc07682658d92193c7a7415ba75a1d2c0f781ed03aa03b407480e500d20be44278ec91e363a0ca5180fb02f23b7c04a82bf29863a9c0208215274601ec395886b0fd21c3ca3e8f3f25de122c79a803707820f3c13280191e5217740ad8437083151f607686c9096a3cd47a7941f8c06194a427c84f267f1d2c988c0ed0d9252ba427c0ed0d92213c750c64f2689213e9d681ed00d2213c3f4886b0e563a840209311267e39ea988cea10082213c3f4886b0e56528c9d68069262239d499fc0fb283d4c4642787ed10b61d1c0ea80ed00d21b2404a82bf01b603eca3e4ea1909e1fb442d874705f207b40ea80692986532474c8e71012a0afc07d80da909f0be49d680e9267e51fc42780ed01ca01a403c8ea325de122c75083c1079e13fc9888414a993528ca618e8ea8ff4cfca5182f9275a07b40ea80ed01d2039412e8037091639fc78c8edd012a51faa61c0e9109d4cfe17c93ad01d201a4a6194c90bba4f3499f8603109e3a8299fc2f901d24cfaa64c0ed01d21b241328653043e3ab2a61c09729464eb40f681d501da1b24a618653012e528c03485dd279a180c78b8e7d28fe3b6aa61cf211d123b8ca3fc2bf27454eb69a881ef1c9a530c0f68e430e9638eca518e3d057e38dc07d81d500d2025406d874710b61fb43a1886b0e564eb472953d18bba097a9d6c0ed00d21b24329860327a217747238e5108864eb2a2dc3a305b14f4607686c90be6194a3a5d45b00f2533c3a593bf81f64fdc73b474ba8fe07bc9a881d500d25324160937928e605e47068e832876378c04893bf0f16209c3a553bf81ca1b2c9aa825127a239d29bcc069277e209c3c582510026001c9bc54cfa8fe07bc0ea80e500d21b2ca6482c129a6533c7418179277e209c3c5935504a24f4476f53bf80d21ccc3af93bea9a75324160947f03aa01a407d80f31bc650eca5a8e0d1cea05d4088935526f60572a67d4c9058251fc0ea80ed00d21b24a6788490e921e241288257001e177406d86532689533ea3f94cf299653429d9d3b304ad534607686c928f9533ea3f935103da19e4336824b06522d0aa64d47f26a207b433c866d04960ca40f781d501ca01a436486cb287a39ec78d80fb02f201ec395872f0e6221ac42d88490eae1ddca65815d02c632a408785672991533636486cb19520dcc63354cb8ef21d740ea80e500d21b2c0bc815d02c6043c2b194c9835e06cc10454c790921f2aa3fd47f28b54df606d937d041953161d1828305a1530e25b84b91c924bbc723547f83da039403486cb05f650f473d80fb02f201ec395872d10d621b43a187570e7251fc06782b9057a3ba476b935d296a0a041418df5006602a40d981aea8ff07b473d817901f607bc78d81d500d251fc70f811102be13fc78b92ef1e32025c25b80daa8ff07b473d80fb03de3c6c0ea8069287637d4048947ea87f3ba417d8e3ea6b3075407086d10d9e0acc738935905a14e6e36486cb287d4e3600c80db271a1c4a3cac8270f293a4e3658e9327363b4aa60c11d297d52f6a5e8e6ca9430884a50416d80e605b2a5fc07303e605aaa5ec33d1dc5308609d813918411f8642d87e0a9771f3c3f954b986520ccaa5bc3af05b152d604c86cb053209f2a58c6c9296152ce08e814aa963) (q (ReplayFast.packedGroup 6 0x1d1ca05807e884b3d3c27f8e5282b7127c237408181fe02040ad80ed1c46109473293c3289d10960ea93b903ea07cc66e89a3084a51f24d1ccdd1c46268c25793429347533c66e80ed0102388c9dc81f5299a268c0ad94a327560754070806901b61d1443687690f1e4d02a67ccdd28f94ee604093b919ba03b471184c929994ee666e80811c464ee44d1815b29464eac0ea806901b613243a2886d0f1e1da49d581d5299e067c771833d1e41533e0ea80e11dc64d067448f2126820cf414181a1002609caa4cc74d01b5524e72685491c91268e711808103aa03b4a4981f503e61544a6789a327861096790833d1ca6109474449a383e607d4711815b0102528c9d581d51cfa391ca4c81791345533ea518edb27863b8aa66d4cd057e3c5c9e18f20a99b528c76b8edb27865122a4cce471db63c5c08b9498a9975124790547d8102528c77153b981da503c9a28f3528fa4ee2a49ce2319ba3d3c2a49342a8ef3c5c78d92ef0a923c62788d41d0a923b7a711ccdd0992388c66e8f209c47388c66e944e9c470204a518cdd1dc6388c0ad808129464eac25881d500d23374a2480db0e8a21b43c787691e22038419e819b002609cc14182d49c47056c04094a3275612c40ea806919ba512406d874510da1e3c3b48f1101c203a407281b30aa2524c70494c9067a51dc0d08013022609cc711828300ba02f2a64ce75036a385aa49c55102b60204a5193ab096207540348cdd2892036c3a2886d0f1e1da4a64833d034200540098273050610f4a4954c98366056c04094a3275612c40ea806919ba512406d874310d61ff43958f1101c2039473a843d036e37a49f48059017e3a3c246804109aa07fc03e54c582ea057aa61c06902f2057aa58c0e105a9524e0ad808129464eac25881d500d23374a2480db0e9221243e5874710b61fb478880e101d2105c2ee948b84c60b4417c83a3070151de03480db0e9221243e5874710b61fb43a2886d0f1e10dc1e184170bba097c131821105f209cca628380a8e7008412f4cd38d921b2c66c8cd30a92514e27f8e48a89f056c7365449857e3b8aa1fc2f904b910960bc8424a83f122c76e53c5a8162002788cf1101da1b24a4553c38d92507a9dfc2bf067a005400b81a108f609e2788c0ed0d92193c7888e88a7734bbc79f535f89fe5002788c0ed0d92193c2648f11074a3c82788c08101da1b2432784c90d9a1b441dd935f29463a840ad86cf0d963c847368ee317ba0ab410f80812946056ca5e8e6d03aa03a4034825d1e220be418683811ca61f240bc8117275b216c9e1535f81da1b243278f2105921b2c5a780ed0d92193c0ad8081294652f29acc17928ed4cfe0bc9492a6233cf425a8f449e9b1d0c06d4bdd874a0cf45ee4ea1a95e0aec76b408181da1b2432780808c2f0cf466a4081810207c430b877d9d9e0b04790461781fe02040f88ea102b6075407280690d963b3c7368e891e423d3c9a2809301b61d0c3a3886b10b61cac3be878726223b8c140827d042208841418ead008207dc75f825100fe08e40c282f90c2e3c447a6944f1ea54c460ad8e6d01260754034934501b61d14436878f0ed203b407080e5067a085c13982832682066c0cf80150a923d14977848709163cf424683cf1e5e10dc9c952eda78a3cfa794c2810422094a75fd35f04a53a860f980818102512270ac86f10aa198a040c08129a132e61b98b3c98f3085c19e828304e531ce36486cb299a0dbc1ba8cd88eaf1b243658c731a0a0ddc65d474b8ad232e2040c08101da50a2397c3cd08010dc602f814483ef01a463c4081810205e407d815b03aa01a41b881f7109e1cbc7308ee9022e524ca3b8757036606dc4358ebf1bea1cac03e93e900823a62397c1f703aa05e41b880fb05824de20fbc37102a2056c0fb808102f203ec0ea80691cb23aec08b94930e5e51dc3ad8de7036606d442d8e150f924bb43a58eb1057e39c619e838086e302041b8931099bb03b4a07474b850601a4a5a829d1d6a3a3415d8041059a01eca0587a48e5f056c72c8093010205e407d81d501ca1b2c0db8207084a1de419e88491d621cf413e8283007a02a2212c1170126268c0cd437182b605e407d81d501da03a403486d10d9a0bec7308cdd0126045c1b881b3039e39c410383bb0eee1de4a5a885b10923b5c38b872f0eb61d2415e815f01b61d2c03e8019085e103c1e084251e2d1d2e070804128b23a621b8c15b05f639840498cdd01f605440ea80e101ca01a475f8ea1007600f402080431bea3a6478a80bd017e4fa4141849f287e3c6415c84af269d02060bc80fb02a2056c0ea80e101ca01a436486cb07460dc417c839b0e960bec73080931ce23afc66e8ea1007600f402080431bea3a6478a80bf27d2127ca1f8f19057212bc9c880809d43056c7308117012605440fb817901f603b407480e500d21b24366807d0e5621ac38780190782122c2bd8f190b3a0f141e48f151e2e115c2124cdd81ca1b2c108821719b939c636586c905f20e6c17d817901f607540d98ea104121ddc42d872f1ce23afe21780ed01d210f42248f1728ca3c52750c15b0d961b2417c839b02a251740fb4e7182f2383607d8a3980d202024d1c6c90ed221b43ba945d04111d2e1d186cb0d920dc417c839b02f23aec1b7837514710dc61d1817901f6056c0ea806906e2) (ReplayFast.packedGroup 6 0x52d402e8edb18f203023f9c7f3281e3c843f9940f0efa12c4049806903c2036ca0786178d9a166c06186cb1e9e3a24a69858d0c2d379e20a83c10792536c7a247f38fe63c6c75d81e31e4212c4061809300d21b2425f8f190792379c71dc9a30321379e3f587ed10da216c3fb874708fa036c24982bd1bea52d476b47f38962024c03481e10fe61df406d874510da1da46f3842501d6030c04094e49bcf1d1c42d87ed0e8a21b43b481e1087a12c4061809300d2105400a81a1067a534a3f9c1e101d6039c2588093010201a436587f329d2036c15f82c11d923ac427f82811c7600cc0b547f3897e0784073843d0962024c03486cb29d6036c15f82c127723ac41e494b504fa10546f382830fe6124ca338f10a9d701a43a2874710da216c3b487ed29c61052a74c4bf09621b243a2874710da216c3b487ed29c6268c0ca54e781d653960b594c983c2039c04986cb0066043c08e82810342067419e94c8a9c707840618093002a0f240d0833d27715386a078f2084ef036c9da815e8187030c364808104ee1612a6fc0db0e861d1c435885b0e561fb403e800908294fce0c686c90d96075c9f98e7b29bb0c641d054db813e122a13bc277018653662628f2084ef03fc13b547380ea03baa2ece75296a378a9eacee3296a380a13bc0c30d9202049cb8276a727112426a4841813e122c1e7802b090e1b3c9c980ee84ef030c04086c904ee12b42c2427781860204364827727a915060f080930a811c5626084c51e7909e607182d484ef030c364827904ee50cc7a242798e2a0afc04981e100d2036c3a3885b0f0e1d14436878f067a030c2b086c90d965364763821704f24f3c2d286370bc6210443788750dc62d6a13bc0750e2a0afc04981e100d2036c3a3885b0fda1d14436878f0e8621ac3fe833d0186020436486cb032251742ee848d08ee124ca39896504ee161414180e3098a030470154d98e2a0afc04981e100d2036c3a2886d0f1e1d0c43587fd067a030c04086c928ba11dc13c8585042e1314767545d8d9210f4a2e84d48e2b030c38a86c901024e5a9eac545264e3cc238ac0c32832020438a93cb26211c56771809d0e2a0db43be81e10126020403486c901b61d0c435872b1d5a4c9c79e4ead887a027403486cb00fe00f40208e0327aa3ab2a69c74710b61e1c771809d0e2a3b3c1b6877d010201a4365878904260a04128802900660be417d81691ca551f617d9378a89f12c42578f30a85f0aec1608eb49e5301a43658ec31db6027479454198d920204a02c4c50b09150608b82fb2801030e06185411e9d4f460eb8e82a7270424255533fa9b2122a790c4c91e413c4601e80ac82df0be40b74ea781c60b620ccc06926a9030ea6886c90186193a0c8c4af00d20f240c8419580d2064621e84168187030c79f80e709863cd41e4843d03323c6c0c88edf032a50149d74cd3a6aa268c38841958d96020436483a1087a030c79f83c9095e01a466982f91e7e12bc07f809300d21fb43f7885b10921d1c3ae80db057a3b2418c8e83267e524a0c8c0810d921b2c1d082f901fe024c034871505023b2410882211d4e010403f872b10d61c3c00c8195032250620ccc0c309863cd421e83c901ce12bc07f809300d21b240f081991dbe0afc6fdc0db0e8e216c3f68cd3882e268e2ee864a833301a4365871505023b2411082c11c463a9a0cbc9a301b5030e364864f032e030c2a486cd0d96130c25f8f31289e524c66984ff0aca166c66840c38d92535c0cc82bf272615240f18197012601a43649493022e03fc25980db0e861d143a3886b10da216c3fe87690f1e1fb40cd864f096603fc07380eb01c6130c798843d1bf6030c13941998a92078c04981991e22027c25f802b09152f761438bdca72701cc0cb86c91e220afca6b86c90c9e024c2a480ff03c601a425980db0e8e216c3f6874510da1e3c3b4874310d61ff4039808101ce038c2618f31087a37ec13980c30336043c0b54dfb80d2084400b8217082e4f4476340c383661b3c1418dfb017a030c02e84a29bf712cc36486cf0d96129c6fd80a7198a159426a4f118a92078c0498199299e4e4ca0e41998d963b74259809d0e2a0a049dc821128f9065e0cb81930332534c7888e4d01021b24365942f1e360e841ce82f907464d6474154d9805603ba788d4d11e21507e14288de9e233c442a494d30332064c04086c90d96524c78c83a1073a0be41d193591cfd3c462a486cb067a3c440148025005603ac140941ea9a706640cb94d3285e3c6ca02d4051e15506604984af29b23b7c15e9418a9b312bc23a8093031a1b44367941b1dea52d46fe84a7039e124c549542f81261b2c19e8edf013a1c54a6782811d923cfc108822105823a9c02080690d9203fc2578ebf01b617743a2865310da130c389942f1e69535e25f864ea9ab0c6430554d380e63c442a4944f29a312fca07544f9e3250147824f118a92065c04986cb067a513c788809d0e2a0a04108947d299f1b2ca66c09d050200dc25f848aa8fb01a43648f311d8e130c07f84b30582194c2ee8ebea89f0cf40cb93938972152404980810d9e4ee404f84bf090e122c246803707820f3c255944f012603fc21e9392a89f1b2c15d80ef0502042476953b980d21b2c73f8edd01f6027438a8281087a3b1c11082c11d46388e06d80411347)))) (q (q (ReplayFast.packedGroup 6 0x185c061809300d21fa466994a3281e3a8426284bf098653ac7988f171db6036c3a2886d0ed21e3c3fb93bf1aeb124423e4cd38d9205bc327809300d21b2426284c329d63b0c78b82c101b61d1c42d878713463b0c03493cf1e511fa630b81999dde130ca07416f8fd213240cc80810d921c643f4816f2946334a0b7c7e90332024c034877d02de2c0c06d416f8efa10f404086c90e861d1c435885b0e561fb43c38de70b0a1094039808100d23b3c212807f000e05bc12847e9a81e06663f48b030332528c3f484c919a7532c66947f38186024c03481a1000a01fa3f4c19901021b2436584c50fd253aca6e93ae8fd312fc2628199294610f430b80c3010201a436486cb0fd20e8417c8307063237c43f982b71c4635d41378cce8fe710f4049806901b61d1c42d87ed0eb6534c78587f328a5388e77a84ff1c7d37c62058edf1dba38f41e4938909fe1d84a5d84148fd312fc30b809300d21b249f984bf0332528c30b809300d21b2476b8ed3057637c20ccc1990fd22c0e0f08f208fd3066458187e904ce334e21e809300d2036c3a2886d0ed21d0c435872b0186063403f80051e4252f40d04b0384921df23f4c1991dc6024c03480db0e8621ac3958eac833310f430b808100d21b2436584c5033203540f194eb1d923bd41ce83a107460be43f48cd31dbd1fa607386cb050209f410882831605066626286170126020403486c90d96388c1d082f903323b2477a82b901b6505c74c41998c2e1fa413381991c774f0415e8eb483331fa404086c90d96388c1d082f9097e024c03480db0e8e216c3c387f303323b1a3f9c09300d2522c06d47e98d961b2471184bf01ce10f430b809300d21fcc140803304423a6474982b91d8e3a34020807f0e5621ac3f48e3a9d2703ac30b808100d23bc474983c9008201fc395886b0fd2105427f816b1c7d3a6607386cb087a0204364839d07461fcc13e828300d2036c3a3885b0f0e4d3c04086c90d960e8417c80e7278e3ad23f9c6c91da63ac415c87f29c4712fc073843d0c2e024c03486cb28524f44140822129da3aec7748e990572388aa76c617012601a4364942f1be150a625f8617012601a436493f3a95e37c66f880daa7a3185c04986c91da63b5c75882bb0fe7268c792461781021fcc30b8841895a12c42579343278621047984df981b6519c3a246178fe6020430b81e127e51c662c294ea8c2f185c364836d0e324f4230bc7190c2e503c04086c926a5185e3f994a3012601a46fc94cb01b63c842b086169bf31c64a07498d8926263238cc7f31bf21c64a1484c91e07130c78154d9a8ea0832a14cdf928521322a69c415002a0f240b28e48a85337e43f98719098a3c2c6fc87f301021b2436583a106321314366859b06da4fcca5180c3012601a4a1494d301b633641378d951b12159c6ba4cd98d921b2c66c8cd50ace333aa69c4bf1bf21fcc04086c90d960e8418c836d27e601a43a3885b0eb6522c73f8e4902f2045c27f815ea9171d1c42d87ed0d9238eaa14c6cd0b3639d471e858d09fe35c26fcd48b1bf20784a7584c11e2d37e6a148f210fe6528ca1494cb012601a406d8df929171fcc040948b03c2077ca6c8e42a91750a479087f3294650a4a65809300d2036c3a488490f961d1c42d87ed0e8a21b43c7876901c601d406194d3067a068400a8013032a09cc2ee82832915536677e8075061a09740198170a8531fcca5180c3012601a426284bf098653aca148f171db63cc419e82bf01b61d1443687690f1e1fdca6c54eb83c2078c78d54e38d9a16342cd94e2a85312fc26287f32946024c03494eb2852036c73d82bf1ce953ae3f994a30186024c03486cd0b3650a406d94e30b1a3c6c15f8edea9c71b243658cd51b1a362413783791dad50a63648df193461d1c42d87ed0e8a21b43b48191032a538c78c47f38fe637c425694289be337c4a1487f2a7a3193c7904df19be213243f953b3a766036a6f8c7f3098a4d5426186cb01021b241ce83af1be23c0a9aac1e327a137c63f986cb01021b241ce83af1be23ae2782c2bd26a937c63f984bf0d960204364839d075e024ca7582bd18f23c141e481910d960204364839d075e030c04987eb10da1fdc23e84931daa52d46f854eb81021b2436583a105f201a406d874710b61fb43c38c79032a005c12c54e9895a503a9a0d341033d53669df819f0aba11f263cc6c913451fce63c87f301021b24a6c8584a9cb1faca33c86d0fed31e663c84ad096212bca07934298f31fcc04086c918f216129dcc09d01dd121e04f84869bcf01a421e8de698f31fcc262877d098a03ac04981e100d2036c3a2886d0ed2030c0408c79067a0684087811702d6394a63cc09303c201a4a6980da8fe71fcc63c92ed27725382976c4b3095e4bb29dccc79281e1df404981e100d2185c06d4f2580d2036c3a1886b0e5601fc0038ebe98f31fcc63c8f1709863c8263cc4ad0fe6030c049806903c231e43be80db1bf31d14436878f0ed20784049934329a64efc3a2886d0fee1da40f084ad01c6039c06180932686534c23e833d091a123c249819f1e5e380c0d9805d017d31e60f084ad01ce024c36584bf09863cc476182c101b61d0c3a2886b10da1cdc3b4878f0fee31e423e8009277e3b6ca5a827d1bf20a0c0564c798582038c0738093091a123c2498f251bf2) (q (ReplayFast.packedGroup 6 0x1c5623d80c3010201a436580e701d612b426284c301fe37c438a9351036200cc087811f050238fc6f38f311c8e389c04b817501b61d0c3a3886b10b61cac3ad93f102ba50fc7614de788f61b2c07380810e2a06c401982811c7e047c9a880c3098a37c40758de704be17747944e3fa95e3a847694de78d96039c040847b0e2a06c40198281023e043c9a880c3098a37c407f84ad00d250bc71f809501b61d0c435872b1bce3b1c7248e2902ea4fc26f3c4ad08f650bc06184c51be23ab238ac0c3098a37c407f84c3095a39747338e650576379a23dc47b0e2a3c82212c6cb013602040d8810f26a2030c6f88e53084a3b3c17d940101f63a2238ac47b0e2a02043f98eef8da21b2c7774cd39c7a4d6473a4715895a03ac073847b0186020403486cb01fe334c38a8df11e5e528ca2487f326a206c4019810f023e097c976847525de50747238e27012a05d406d934d84ba1d1c17c93aca5db528ca2480c31be203fc2568069098e17dc771809501b61d0c435872b01fe01a47298e331ea600fc0ba845300f93cbe0618cd30e2a37c423d877d01fe12b4073808100d21b2c3f99351036200cc087811f0502388c23a92ef283a3b0c7238e27012a0bec0ba93b09c4712b40348e231c7f12b4073806900f238fc7588e3d012e0bec06d93b52825334e07580e708f6020436587f326a206c4019811f05025124746825f0bba334c25e8e991e5310f407f84ad01ce01a46398e3f1c9238a404a803f02ea4d32669c47b19a61fca746c6cb01ce02040d880330502047c08793511d1a3a660f28e529d1b512407f84ad00d23b8c711c0951c2f036c3a3885b0eb63b3c0348e531c660beca084cd388161b2c0738081036200cc1409449006a10f407f84ad018601a46f884c7091212347a78ee3012a036c3a1886b0ffa1354667c58d1d111fce0618e6c88f7030c04086d10d9603fc23d8e6101364d240d88027023e1fcc0618b6b1cc21b2c04d80810362047c70f8175287a01a425684bf098a130c78c8f1b1e2e0f2474c447b8d9211ec327475d8d9e026c04c809f1bc2129c4c68e6688f711ec06184c51be2130c25680eb01ce03fc04080690d96388c7328095057e4d440d880db1c8e043c08f87471c4e216c0ba875b02ba3ca417d8ec288f7030c2628df1097e12b4073847b01fe020436486cb0eba38fc7338f3f012a0afc9a881b11c92043c27f8d79199e0ddca00475d99a6528c06184c51be212b407580e701fe020403486cb1d1a4d440d88033021e047c12f85dd032231cc3f782bf10923b7c71e8e170eba13fca624e8d99a6528c06184c51be212b407f8e5b057e379a669c0c3098a37c425f84ad01ce03fc04086cb19a63b1c71f8e671e7e0b0404a8e8c99a7030c2628df1095a039c04086cb19a606c401982811d5a0afc781c2c11d613ab607f8de699a7030c2628df1095a03fc3648e590582334a23dc0ff0186020436886cb08f6398404d93490362009c08f87f301862dac73086cb013602040d8811f1c3e05d4a1e8b5900d212b425f84c509863c6478d8ead1e2d3bbe04d93490362009c08f87f39e0603ba23dc6c901fe193c06184c51be2130c25f84ad01d6039c3f982bf012a01a406d874710b61d6c23d8eef1e53030c04080690d9639949a881b11c8e00cc087811f1c4e05d4a1f815c9ddf030c04080690d96379c7338f3f26a206c4724810f023e13fca628e2888f71fcc04a82bf018613146f884ad00d2036c3a2886d0e26130c25f80e71dde02540618b59010201a43658e651d863cc40d8821708f6043c08f8019007e389a777c0c3098a37c425f84ad01ce02043658de71cce3cfc7638e8da6a206c4724810f10830bec9af47f38186020436886cb0fe63a34a518e5b1082026c9a481b1023e3bbca398f038212074a777c0c31cb64d4471e86cb013602040d8811f1c2e05d401f8b5900d212fc26284c31c7e3b7c7118ead88f63a6621e84ff00fa1054749d3950e553a36a0787f30186039c25f84c509863a347118e3f1be20b042568de69c47030c04086cb1cca388c76d4e8d818602043658e591c463ac271fc0c301021b2c7338edd1c474f240d84df183ca07a472693511cd1379e3648cd3934631ce03480970e3a06423f9c0f301f651723f4d3a50fd5030e07f80c28eaf0e9465d47198b0a3c6a30bcc730ead066636886cd1e420eec74483a516c5030e06184b1095e4bb4a0c934282df0cf417d8c668187066426481990fd2379c04086c90e32066479087f3013a06643be809300d2036c3a1886b0e5605bc30b8f3d00ee379c9a18ecf018601fc217844928ca3cba061c09300d2036c3a2886d0fee1da4061803b00120014003803d08fa06746698e03091a06cc14180c48fe706643be87f29bcf06646f387e9a946532c79081e1012601a406d874510da1fdc3c787690e8621ac39594a30fd1379e0cc816f1e7a1304a7581990c2e1df4790819901ce1b2c3f9828104fa08441418ecf19a7024c03480db0e8e216c3c380c3269e094417c8c728fe7024c03480db0e8a21b43fb878f0ed21d0c435872b0fd306640b780c3031a4d0c77194bd277e1fcc266847c8c2f185c77d819982de020436486cb0fd20e840cc940f060e3c0a0ccc6170332503c04086c90d960e8417c809300d213142618ec31e6a0ae40f1941b01b6505c76d47e982de) (ReplayFast.packedGroup 6 0x2043678db71dae3b747588e3d00e2042c17d8199098603bc04c895112961e2e25384771289066671e94351db63b7c27f85491929030e0cc80c31cda1e2c3f9487b9e3639ec366859b0b1a36223c1cf4f0d9a1e0a3f9cf211e8a1b242c287cb8d9a3d3c2a487838b361e0a3c5c0c31e8a030c9d581990f164f2c0638f2127a612b4071833d0a8a3a2408180db0e8a21b43b4878f26811e2e7a286cd0b363d3c2a48f210f071b2c19e8ccf19a9133e0408dda8187031c2678e550206030ca0744cfa81e066406384c50186122c3a984cf02063a0a3a9c1031cfd133e19e86cd0b36152466c448b820639ea23dc081020636b20ccc1991dc5023602b808c833302046db810b00e60664077802d02d5066676e84af1d6201b40408db7018e4eac26284c30332036c07c8de9084b01449c241999dba3b6c1e48e5b1dbe152425780811b6e4eac3a2886d0fee11f424784931db237a402b9384818f031c15f82bd1d75031e7818ed68187130c9e984c5095a4eac06d87450e8e1d24436885b10921da43c387cb0186031c75340d18a923c2a063c4c501c601cc04080c705f203440cc8daa81a3038c039808101a237040ccc085003e05a2068c0e300e602040b4801f299202142bf40c78746130c9e980d11ce2031c72c40d189864f4c75d80c78d92085c4d1825881871d1443687691dae3b7472d8edf0a92539a040c1990186020436486cb07420c1c1ce86d10d9a0efc068819901021b2436583a105f20e741d18eef018e131426440d18332122c061c0c308f60662061c0c303320344264426990921d4a068c19901021b24365839d07420e8c17c9405018f1b2c04d80810362043c9a481b326a209a4063935903ce3a0a063ce3703ba3932061c42504d2031c06a81990186020403486c90d96396472e80d1013a4dac1408283073a0e84108934a81a3030c73382690332020436486cb0fe6396c1d082f901a21e2c327864b104e130c2ee87f103223992134c19904d211eea6884c884d303fc0cc847b01021b2436583a106320c1c1ce94a30da21b343c183bf0d9621ec04d80810362043c9a481b303324d1c36483a105f20e741d180c316b21b443668eef1c0e334c0e9826f04d2132450084c50176166c51884cf146d21ee36480c316b21fcc72d826f0c9e395471a86cd0d9613142618e690b3651fc7324783833211ec04086c90d960e84183839d0da21b343c183bf0d96026c04081b1021e00cc9a481b303321b241d0831905f20e741d194a300ea01a47778e0719a6038c2568095270e036c70b8e368f07066423d848b81021b2436583a1060e030c72f447b833219e4336847b09164d446f38719a91a4e6c1d78324891703ec0618e5488f7066404086790cda1b24365847b073a0e841d182f90916026c9a8934903620c940d98033021e0ebc1408e3b19a5122e365819901021b241ce80c31cb20ae46868e5c88f7066426494e908f61b2c04d80810362043c019934903664d440cc80690d920e741d0828107460be47038cd3012a036c3a1874710d6216c3b9875b040e057471b447b884a06641b680c31cba396423d84ad29c111ee0618e67012e066404080690d921b2c06d941b0e8e396c42d878727da0e82212c1990186020433c866d0d921b2c1ce83a1075e21ec19241998186020436581991cc2026c0d88035084a3c6424584bf1e411096061819916d63984365809b010206c408f8e1f02ea043c013803308f6379c04b84251d76528c71f8f210e2a1c640f394351e351c660348e1701b51c5625684b527863c5a212c0c303322dac21281d91cf5109623d81991dd2030c5b58e610d96026c04081b1023e387c0ba8de727e21cac43587430572025c03486c901b612b425b8718833311ec06180810d92066421294a31c7e534438a84752686027c04086cb0f061fcc0d88de7006a047c24584ad00d23b8c7298e271c651e0e9a887f28e2b4e5c6f8442588f60664a178425013e02043658715036200d4746848a8e2b50bc3f98425a5de030c04080690d9212fca6794db006a0f3c9958e631cba399472c8e5b008610dc07e807f0e5621ac3c1944483331c543f993511d321c540cc94a30fe61b2c04d80810362047c087803308f6379c9a8944900d21b242128e491c523b740ba80951c46036c25693450b0a3cfa711c0751c2f01a49a644258e2a0664a5187f30d96026c04081b1023e11ec6f39351289201a43648097084a036c25684b726a51096729874310d61cac0348e33007e388a0ccc4250e2a030c04086c90fe64d440cc81e51be24c9c723419988f61c543be87f30d96026c04081b1023e379c9a88ea10e2a1df423d87f301862d6470b8efb08f2066270bc0970d96026c04081b1023e043c6f3935100d2385a711c17500f5109638a847b084a528c3f993511bce3bec74c87f30d96026c04081b1023e4d44a24840b262201a47118edd1c9238a4713c095007e05d4a2b4e23a89201a404b80db0e8621ac3b993511ca61b2c04d80810362047c9a481b3286e3a241d28206884b1c543f984251d1a389a212c47b0e2a1df43f986cb013602040d8811f021e00cc9a88de70d92388c2c287150efa1fcc756840b26221092756c0971e89388e36582811c451c5638a940e9d433b1c7248e2905f605d49bc4e278186020436485851be1379e07d80fd1ced))) (q (ReplayFast.packedGroup 6 0x195479c433fa9461d5ca1a84ce818f031c061833f099d031ea1a80c68ea7040c07c8de2891702046db847b1b92375c15f84af00de0f2421d93d8818f030ca5193ab29d6031c78c8f1b0a923c8478d84b7010237040858e7b294601d423c848b1e2e538c03783c901b61d1443687f708fa123c78a80570109031e06194a3067e031a2b7c6cd0b361b2c0378edb1e6a39f419e858d12c111e626193c2867f1b440b7810b294601d436782d526ce0aca0b7c05525e9031e0408db7067a1d4a061c0c7018650d473640c38186031c73086cd0da20eec72e8e55074a39a472a80811b5601c47338b590d9a1b3c2cd858d19fa11dc6748425094d031e06380c31e323c8475d943502dd09f60388055010d05be73d81d701263ba4080806d05723c6c25b80db0e922124412874310d6207c2a486cd0d921b2c2cd887b0b1a33546c6856f0d261b9443a886f0f7e21540b7834105be31420b7c635067e198c0dc849109ae157a0b4cca30c263282063c0c71e8a05a4061816f03e619e433683290d9a1b441dd85450c2d05be0b7894084e71b2c65d85491e9d05a60638f4502d205be06180c702de067c2674201a77638220b7c09d0da21b3c365939d04f905a606180c7285e07840498efb1282133c03881690132041c07784c127a63b8c19e82010e8a21b43b4878f02de004c2a281a082df041c02880990d9e09cc14180c109464b2432a8f5282d3030c06386cd0da20eec77d81cf02d20cf436782b10a8a25120b4d42f1d6239d46f4806d074a06dc23c854b15a9031e0b786cb013a09f414180c3285e078404980c71d8e3bc473f806d074a0404a74934e818f030c0b786c9284a1b3c368809d0d9609f41408221056a08440198029050650bc0f08093010253a406384c501de041c4af8dba818f1b3436883bb285e0784049895112be041c07784c30b364f4c0638e730efa3b22063c09303c250bc420874710b61e1c36686d1077619e433681690652185c063825082d3024c0f0942f10821d1c42d87870d92268c12c82f902d1257e0408db51b5a4fdc03683a5269d254636486cd0d9639dc77a85490b36163467e8cd506e636320b7c6c9284a030c0b78edd067a3bc436886c90d9a0eec73f83a5280a1d2e3658cbb0d9232fc3a58f3e88f307840498ed31bd239d40db80f7074a082c56b8ad50ef211e4a28494b8e92036a4a0c6cd0da2030c1dd8757033e1f2e36886cf0d960ac40e787cb067a25044a285491d062f746fe49458d9632ec5f083a5050e378a4a0c6cb1cee37b477a81b70a922b323e5ced31bd239d476f81b7074a152456a475781021b2c6db8dbb1b5a15fc19e875682df05bc758833d01863ad436886c90d9a1b2c1dd8e73074a32ec2a494051d91080625793fe833f0144038938482df030c0b7942f0da21b2436683bb04025014083806d03c2024c3c4833d042e21043a2886d0ed21e3c139828327ba1f2c0d9819f0336045ca494841895e036c08281031ced1f2e08380710da24f740e6811d02d51e26366859b1da639d476f877d874a15242c68cfc84031b3436880c307761b2436784a7039e501436886cf05621b34365859b0f120cf43be8549159a330c66a8cbb17c2029c1008de28f131b342cd8ed31bd239d476f8493074a1634674416f810236dc19e86c9280a1d4a061c0c302de3374736416f81861e240b787cb099d1e0e2a487828f9703b407080e90cea19b4042808b00461184303842c8f133374061477d8d9637f474181b709262b223a9c6cd0b360204365857f1ba636b42c68cd482df030c076940f1e42030c076940f1e8a030c076940f0efa19b40ea86790ea60ca40b794b50cda19d430793110126020436786cb1bb63b3c7298f3d1d1252f417d8117020631b46338c6b280211dc2ef841118c63d4c6308467094505be98893d30d9e129c3658ecf1ca6380c0b782fb09260cf46314753818603b4a0780e50d9607cc26787cb0ea63b8a0b7c09327aa1e24744849301f2011c9f040c382de030c26747f388c2021a061c0c3013a1b2c3a9c28102161e2a0b7c6cb018602741408081281e038c0b7878b1b5505be061940f0986038c365809d050202040b7878b1b8105be049816f01860274365827d050652d4a5093d3289e1d4ca0780e30d9602743c582808ea702043a98dcc8f1700a43aec02101091d4e0408db51b62368c1608047092603e40ccd3df0159030e061816f160639b20b7c16f1cc250d46f8416fa86a53aa063c54929260bec76440c3818e3c840638f4502de031c73686790cda030c194833d0d9615146338ecf05f6394a0b7cee3018f19e433680c30652020436780c716b239847338dab1cb238d4038810b05f605bc26180ef01321e2c3ae416f9cb238d417d94351cca39a427f853f1929031e0618199018e01dc20584c3279619e433683290d9e05bc08580ef0132129c3a98f1928ee26346fa47538d960cf44a0895f12ca255ca49847705f63b1a063c6790cda0ca406393ab286a1d4c78c8f171e36390c27f854917391d4ea1a940f067a12b49e986cd0b362514a4987f3022e3b1c7988f3f0ea621024a2c6cb18ce336476482fb1c991fce25686cb0a92524c7648e83022e0bec0818c6901b61d143a3886d10b61da43ad819b03fe05720b7c6790cda0ca404086cb1b6a36a46e0857f02dd066633c866d0652) (q (ReplayFast.packedGroup 6 0x24c0cd425180da0942056c091015909d604a8274833b024c0ce41a18126068220cc06f0831105e037841681530244054441580de105220ec06f0839106e037841a84ab01b412a425980da0962129c06d04a5095e036825682cb01ac0b2415f80d6057a0b0c06b02c1058e035816282bb01ac0ae447d812e11f2055c091015502be04880ae88ff025c23f483b80e64eea41cc86310ad20c6431883a9027218c40947bb90c61eea415c86310611e6643787988e2f216c38b481990b620623a8c85b0ea11fd64358f4c8e1f21ac38747db90d61fd23ecc7db0fb11f163ed87c48f6b1f6c3da479f8fb61e7a405c82b101520ce42888449053214441e482790a220ca38fc8730e3d2096439883e903f21cc41c47cf8f9e20a240ec7cf103920163e788048fcf1f3c3f34781904e1e0226fc84909bd206e4248824900f212440d477990921de2389c86d0e251f7e43687de8eff21b43bf466390b2198a38fc8530cc5157e40f855e89bf201c26f40198e3e006238dc71b00311c5e38b80188e271c4c00c470f8e1e00623a3c0fb00d21d1a4a8c06d1e09251608b806b26fd15be0eb856e9283027498148db8d064bfa43dc68325a1215603192c8818b026406240c1813203022eac6850ba9097603a825c890b027c2424489813e1222130c07504c1097e03a825e84c701d41314281813a0a0213dc09d04f509fe04e827e8dfb1b2437e43578d960d5a37dc6c90df51bfe36486fe8d7f1a0c35f442780ee109a0b8c07302e1022e038808a817f026405f40bd813202f20b5c07302d5174e34285d28bb71a142ed45d78d0a175a2ecc6850bb1021e03880868d831a0c36046c58d061b12361c6830d850d76365835c86b31b2c1ac43558d960d52420c09b255d06ae04d81aa8353026c0d441af813606ba214c077085110ae03b842a810b11d40424745813a1d123fdc081280d1fde1ea92da8fdb02046e947cd810237423e5c0811b991efe0408dc88f4702046e2479d810236ea3c7c0811b6d1e260408db48f0f02046d84783810236b23bec0811b511da60408da68ecf02046d1475d810236aa3adc0811b811d4e0408dd68e9b1c0c36f474b8c7e1b7a3a4c18504111d1ea4f807a8e3301cc9c0456f8126044c0da819a88f321443ce442d81fa4fc2212c64305590ef63d1878e876f190c251426580b20512124c077085908069db87c881b7209c3e640d1877a1b5c1db4085818619e4336808526a21c62042c08501861b2436583a101da193c1244085818611e446d856f0216021404e875d0e8902162b780c308f2080404280db16b21b440e7810b11b64eec70480d115fd080606188db08490216061808501b750d426440858da2030c0e7856f021611e446d86cd0d9e021472a8e691bc2129c2cd858d0926080456f4085818615bc23c88db010a1b440e7810b01b6152410088d281b7039c132408581864d542b7810b0cda19e423c832503e2236c04b80ef095a02147398e831cea378c03682bd0a92092426187531cfa036c24983c90e9a11f43a1c7cf0ff50216061856f0cda19e423c832503e2236c04280c308f2236c2b7810b0da2073c36786cb1daa4eec7048acd04d62ab40b782b2810b042c07784ad012e152423b8ec91dbe37f403682bd01ea4f8401d80848adf1c8423cc0c30d961b241d794710739031e43587668187030c06384790e41122e04880f70516011c05440c7818602043a580c3010215bc063848b294638fc36686d10776030c23c809726a202046dd93f71b5236b403581e5074a1da46d3811102e61d240f78dd3096e036c3a1874710d6216c3b9875b041a05740af82f90ac6185a3a4c08126a236a403580970d924d240d982070ef221243a480db095a12dc2c28dd28ed302046db8dbb0da21b3ca1d811f1b460ac4995828717ce07bc29f8dd28e9711e46e0456f88f23732245c0c326a219e433683290d9a1b4406383bb065911e623c871500e21b44042938501c215ba23cc11f289a4caa0d8c11102e60572063c0c7018606c40408dc10e2a01d497941b1818e01d406181b102161c5404241b1818e030c0408dcd1bb602046d681db012e528c03a809b0d921b2c23c827309161774329825f01da00cc0d847458d960a02390c0811b7d031e06180c701021c846e040c78186031c390d2f50e2b014c04d86d10d9651522b7c1d32691031e9a8809b010236d46e68dad1b520b040ed82fb1bb6025c03680810d9611ec25780db0e8e216c3c38c7904b2084410b82811b6d030e0638e670186528c73684791cca0f2425a8e611cb60afc9d582731cd610ec72a806f0d92076c0818dfa84e71b242f9864a818f09cc78c80c329464eac0638f210e2a39ec0eb8ee90202528c71f84791e2e01bc06d874510da1fdc1e4940f098a3c6c2a48d7484e71b3436880c70776030ca5182731de239fc76e83a5067a1d2ca1a8f44867f087c1224243843e090a139c0c3018e1b3436883bb067e528c2b78ee3067a1c8413993a70d921d5e07080e30b0909ce3c48783067a3bd474183a504e51c8636786cb00a6014439080571c1212a45668acf08ee2b222b7c0c308f2031c36686d107760cfc0f094a31c7e4eac364940f01c613143e587890ade254402888410e8a1d1c436885b0ed21e3c3f693bf0c96528c23c856f00ea17742f98757085e021a3abc4af082e) (ReplayFast.packedGroup 6 0x222e44588bd112a04fc45148bd827604e449c488b911622f409e88cc85fb0bf42ad854d11a50bf6016801d028a4f0404e809b1146256c49c82e305e61eac3d789930d32056417e90b9067a42d291ac699261d48261358477246a458c17d9208a7931ed440653c7813200b400e809b0296072a9e1c01d005e08fa9e0c0e5005a05c29dfc7050dfd17a62f48680a77b0d9404c801d013a00bc973919d9cea0aca865c8330f85417e04c809d0136417c8ce81bf21954ece06e82d89d1b12d4746506f803a00bc1225063a0c64ecc87081bb20dd4c2e9858876a0c7418c8d053bb8132026c8cf9061037e43329dac83910ed433e06e82d4a0c7433c0df9062a76706d40db9044a75f06ec83b53ad844e097a9d5c05d01814e9e5c98b8107ca2dca9d1c6590cba140a9cec22d045e1a029cdc095056e2e929c9c21f04bd11fe25a83c9083a539423f538f80da084c3874e1f879a387a9c5c11704ed4e2604b84b70fe94e1e16081e927b54e1607b81011eb508de1098236a70316242b950a3891e1264851537f83da0d440d453678d221b929afc4c308554d5614a822104fd4d4e30e85c3269b4af4356534b8b4617029a4c493091e411a9a2ced30c714d0e32b872510c939ae735841482fb41340be9034a6830cb43614e83896210f4741841aa64f00f4988c49301554c0e2a4847c8e7f0a1c054873f29114bfea4a80a899a70134669474f889613b43a7807ca5e7044408b90368e9f1d3c0a052ed82564ca296dc7130e5909de0358276a5a3018c01c52cf842a0a24a4452c98b624abe3528680a553038c91bc6f90c9d0ef615b82cd077a522283ac5d90c7e19040624275856e085414282749f8f038c12f8021010d3dae0f5812502e13c6625d8f189ea707b41a883989e9f0d4413f4f4d8c723d161b6826706a93cfe1528f3d8212030279cd3070fa93cd613592369e630e1c17283548ad715ac3714f2f8176074a794cb390c3a2cca78dc5a10b79053e38486de8293053c00f81489e330f542134f178b76211e415884288130bd432f85c087ff0ffc01184088f3f211c3cf92a89e23017424f8f0b879e1002782c2dd06ea0bf21e8c67b0baa174c03183d108011e5e41287968f831f0498393149e0702d42534efb8b5e00e277ac6890d5d3bc63ef87fe9ddf217c3574ee98d0a1d2a771c5af0b5a00e276dc097012a18ea76cc3610dbd3b5ea3083a89dab0b24147434585be0d12767c097012a3b3a769c86110853b3e2d1863c9d9301b43f893d7267a4f6c00782529d8f007c11f4ec390e20d9c0778099039d3afe1e6845725c53aee2f386639052198a6e9c2071ba602a275ac05d017d3ac619e83849d5b121ca6d83cf09553a8602f82449d334fbc3f54e8d8792110c744c4171d073a4c03f4e7f80d613fc42992e102c939f6022806b01ea39dc0d88e7ba7521cda73bc1bf01510e0615d83a5070139d634282449ce70aec1d28ba501b60e02738c043086e105c735ce9300f939a67348fc701e641d2734c0fb01ea3daa732c1eb024a06a2731c643095139860548dd30411397e0858e5d80ae4b2272cc3a503b61d1a72ac1e505f60572729c0f9009212640564e4d80aa11a40434e4980b2052a723c1f102d5390e020807e8bff17e42ff86809c7f1b842c243d987b20f5c3404e3b812a0afc9c74e37a6ea094a71ac3d3080138ce00f816a9c53158c1044e27842607dc9ba82509c47117c0434e1f88b2109a70bc4b30fe9381e03981f101dd380e1d986de9bfb00f4224849900fa37eea4a80aa9be3007c9664de9873a0e7c1b18de89bdb0cf40f0819a9bd30b949754de783ea4b526f1c59109a937861e18414909f01c44274ddb82d600d49714dd7841202ac6e9d3ef0ee937462628db686370c6c18a86809b9b13041244dc9898210aa6e2c1f113193706a0682089b7f0f346ddc4c125c536de37c86509b6b00cc0a54db185be0d026d6c499015536ae202863f094d36a626b8c689b4f00dc1224da385e24c6c3e983a69aeb16441044b6b8b9e2daa154c2a9054e1b7a686c3b10dbd33a61e692e299bb1fd4a4c872b297601fc00484148b17162c27a820928ea057a66cc4ff02c933563fa938a99a713b40a04ccf84d21c6a65fc3cd0491328e37c858498f301fc9ba895098e7502c03f4c6d89860f342134c698e3e1eaa633c055259931862ef8bdd8786105a157c4c301dd0aae15786dd05552dae1e6845908092d663fe84d496071be41cf453d8d7a14f257fc5cf08092b7e0f894088a7b161c29e4ad7a81628e256ad40b00f52b3e1e68404955b1f641d443d387a60f443404a3783c61fd24a2c07b26ee2512379c6f3073d28c602992cc90e70ae44394a01823a51340b5487381ee011c14588729347118413e498d823a05aa4b2c1791289258635e86308f8f0164a594327a7ca1f1a18fc31f0ce60c9a3c9c793298e0e024afc023259d21ce04893bc833302440cc486f80da3afa436c06d276521ae07a93e08bd701dc2f54863896a31ca388c06f0e21216e0ec93a290b30254a48485781fe4e4a39cc5610e711506160854090a712dc9e648518122525a0d8c1d903611fce03b87f2909f042c9b3484983b2530a422c1d9109d06562588194907f0244788457f810215fa41ec05f047d113e228844e8d8f1a0c363407f80d201fa03dc06900f501f6034807c8337))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc038843d08763dc47c684ff043214f40388f870b9e3ddc269821a9f0f024404b8f55093e3e1a10dc07100ea3de4109821b00e63dc40f3806729321f3c2b9886f0dc203ac03885dd0ca23e3a10cd509087a4e8c21d80711f1a449435e8218aa134e8c89294c500ee01c47c284532252541e35e94ed885e14eaa45c21304a151861d79490a83f09ac95553e386c606aa9e7cf7f087a443a9d1d3a3003601c4013843d02963dfa9d1c077298a443a98fd31f0d594b3e074870b0e060e7a893c0fd05721fd413b872b000a01ea892d4c500ee449c21e84512249449e03b80712a123e1287ec21710dd220e013801b110543ee15e92cea1e708d417b90b90b85430615e93e2853f0a7c41e4ff79f6e0d840d44f8b9fee0a1c49649c18732404a483c02700360512441c3690299178e34d86be8bc325b4164892c8b9700ac00d8685080916fea0f878e810b02143e545018d46522a27dd3a30bc90466a62811886974f3c98a43358056006c202863f0801086621786328237217c98d906a82335184483811900ee01c47c284532252114489280ff223a38948938073218201d487d876928c210bc06f802b0036164c87281d902f22bfc2e5840521e61b7c2db8041042607dc39687310efe1de411c8209041a0a0c0d983a306d602f482481b70512434c1a590fc823310f40388f8b28c201c403a8f7900e63dc47bf80eb00ce3dd40ec950d1f124474a7684b1087610c408186bd0232104427d85010236086c10c8091012e3d54a1b8f86843701c403a8f7901be0b0415c8f81296e3df210cc1d912962e943bc933d0431046e0388f891efe1af403a8f790426086c08d8f77105a21742e785bf0d56270210cc1d904b20be40ac83350746083208dc21b04321c7a08cc07100ea3de40398f7100ce220c4d3950705820bec9ed940127ae005408c811b083a178c2f09510aa0f01c4a838f8eaa231aaca87c71f10b954360bd950b89ee2292a84c4391f11541e7c092b50df226a2a82c7ef27ae4b7c9ed800d02bd540e2d585d4aa0318cc31885ab0bb153fe06f86330c820b52435c09310d553f61b38336a9f716842dd5457858251f2306d31b05ed1826306866f0c112bfe015801b15fd46962e7945695ab2b5439d5067a0ce46940dd9072a0cf06fc0da9066a9f3198432d8502a9ef4ea40ae54f580ee01cc8a5817521c953ce34486e2a717190c05d84aaa6430dcc9904fab83be4e2a7adc7ad10bd3d667ac8f5b03763eaa7acc1bf036a3d62a78c2350b8553be93990068e471c8c98a54ed80ee01c47c6843b1f093a2600b80071d1153ae03b807300e23ea421d8fa091b71a6c46d54e9808601f41f687df0e59447603b94e9087a112488e54e980ee01c47c284311f05532603980712991054e0aa8153271949ce21e844924e5539e74c80aa8b9700ac00d85cb0809539634f832b27bd538e31484709b470b746d14e71878639c2a70d0b905e1534e0bc888ca993437ca648f7f00e601c4a65c1731f35532603990df00e23f0286fd0df02f205fc85e50dfa1be05d48a2537b84b24dec0b254c5804e006c0a554c38c9e183276cc6cb1db152f61d19490a96b0dd498994af874e1f6443e54a186d23cbaa4fd31b05e5525ea3b8404a927177c7bc549181be0b62a46c29505a122ee1c4835f0775221e45d8886a91701d4039839305ca0ca2456c8ad11361044452547f8c82176aa3bc07700ea5172a32c90728c3154c47c545d8b56182aa2bc01b005209128cec6db23395156234808aa8a71cc43f7843d082a002403e438183b60e02a28c2b910dd1c4638882528f6f1edc1d4544f850209eca24c2e5288b0d841ab543f83d605aaa1ec3c308661052639c4d518e62002a09c05128254d6e02b935aa877130c2134db781c636daa1bc49f286b0f3c242476f8d461bf239fc22b04b9066e19e82870ede066c00280130e7d1dbe3b7876d0f2a1cf442c8007015150be1b186dea85315240d0473f856e1cfaa0ec06b03ce2e92a0dc3dd0d01506615e8258a82f04a40b85413820e021a798c369039e2aee0e9811f2651287625f83dd0909209641287aa926b05ac19448c986be3cc2449c8931192276409e8aea919304e409f8a5e9127287455d813b1881221e443889f027e224a45dc935117604f44644935827604e449a541180ea097c01780eea5cb1b2c1af86de90131a2c355465d8e164b922e0c053011110261f3840909e2197433085c121720bca204c809101a209c3da8408a80f0f9c9ffc5a30b754efe351838d277d18861f286210b754c7630e93ff104e16f432c865f0d5a4c7417a53ff8f62219417a865b0d594fde34486aaa7bb16ac9ee4f178b463c5c31b53f38b4a18da9f8c3690c8602ec15853ed87e60fec01c53e18d3a4f7e38486c09c6f38dc03f4dab813e0264018801d1b5612929eec6270ba5420e1459082851b1e5c14653d9805e09729ead2b10dc9433686f90cd036e410a9e8c2f3279f1ed443486aea79b1a1432086dea797187434792bea61f16f485cc8270f6142d616e813905e541ae16e82f2a0bf026404d81d093271874485494785120a148474939a0f60a1c8f548d391ce08d448548bf8b4616f245ec09d20be22f40db81bb21b522f682f8099013a40fc0da906a85fb0bf4451c367112b0264016801d0136052c0e842fd91160bf445f855b128d) (ReplayFast.packedGroup 6 0x1b2449685850fd91dbe382876e8bc71c042f1484183de21023b2c7010ec94a7604980950689472e2608ebea34f0b0c1dd51a5846a0a428c8c6250d821afc3038605060e130475f93370bad46361728320a2f31a4c371476f871a1dba0a1c4ed0285457e019801f04894556a6f8003002239aa892c35706ba0d844a04e899d12095288ec67d0c1541a60bc9456a04703f43885017a6ee01f272cc17f007e3962805c055264910661e18418a00312fc32647119d121c422c0c4c503ea1be42c04fff842e50627fbc7030dfd2b762a6855b0ab22b724e8c9d513a2148c4ee487f90fe4ebc8d34fe7a1be402a6cec6970d1a1a4c6ce4f9ba1be3e6c86f817b1f813de630f8f789f6310f419a4f998d4a16ac3024f938c322dea7c7c10b05b13e2e975829525f13e1e5bc8f798c462ef25b8c3e907ce2dc249fc03d127d3dc610982c104a13db602992ca9de31a041e98e458b6600e2701c68926661b8a6ebc3c5091e11f26e9c3a1073e37061af92ea933717c4a1d496d844e09ea49fc0f325fe01ea467c04f088e16e41f648b1950e2a7411a8a88915b017405e471d888a126402480f909620f0c38e943d0fd64f5c3ef880107d6148426a471d888a126402480f90a2214541f58ef109a9172e28885150a363592227c09300de13cc0f1871d2879055e1e184b10932012472981990e76055c9eb8414881f042ca2a440d81160224071829f80464b8a107d50f0d590466039829f081e083c08c840d088245340bf888c881b01cc03884391f490ed60df844e853f103c456807300e253ac107829f076a46947c943b580e6103c03888ad085e25b43be820f053e172ca7586bd02320ed47cc8105087612c403a8f950a12019c0258213111a245c44088ff05721044206868d28a2094c355878510ba219c389880f0e4e04540c581dd0a0922b621e820e853f10f414f440f841e10f4456840f023225b410788b102e653b403886bd1ba610d47e148b1915a103c4b6820f00e224fc45886bd119d24fe207842f0d5214ea456c40f12da541c217840f12da083c08c8dc1115a05d4015801b080a24fca3b86b50a7524fe03a80711ba624fc2ef8fbc927f266c09e893e9ba701c47e54dc1823205cc456c40f12da083c217802b0036370435a949711593706217853b081d1ca639486e28433011410c4aff842651424d4c1c10411269e11f85d8934b52243ca939a93430be47a94987837e03d46e948a589c21a02207c40f023205d4446487f837e06d4834440f8232103c10781772a15103e107898710fe103c452487f930e01c408c8fc900ea3f9c4b6887f05f20bec80b84d111524b3c2ce487f90fe076408880671342040c9d849a180ea01c47f382b905823ffca309016930f01c408c81731f9125b608c813112775324446490783ce1d1e27f815e889f0a2c054442d85920eaa19ac44908a64a72107c119066a083c09894f51119083e08c8335007e10bc03b807500e603ec0bf844f0e8e241c0ec915f22d6112422984d1085a46348c9872d0e621dfc3bc820f00e601dc03a915f0056006c57f840522aa16dc10982c90471241e19a811902fe03ec01f84d11b811d1e227833501f6046401f807700e613443a3890722f11d1e2178119066a113c2298451127652f43a3493b80ee01c43df80731c8a464449d91928e8f05fc01f81d90e8d24ee35e83b4920f07647c745e1a7de02a2227c1190366221a19ac07700e2046419a8fc528ca161c038807700e63e840ec811102e6057c9db877701d2009c0818209036606d40d58fb6869306fc07a80aa866b0464038807700e63e848039465066a408c0bb844f0a2e167435c88b0866b01c403b811900e63e8419a81731f890cd6038807728ca161c80381191f8a040c1a4807100ee371c3df842f0a761af43838907066a1b7a1a4c07100ee01cc7d081d9022201d47f180e900ce178410487770eea4edc9d281b11caa0be480983ad07320ce41a4856f1f6d178603b8071037e3da407480df00ee01c4013801b036606d47fb80bc843306fc6eb41199c06086403b80710bc208647018119120f01dc03888cf203a111c81348cf8876220e218901e8233449408c842f25ad0466701811900e253147ba41199c06086403b80710232178680382038862401208cce0300ee01c408c94c51f09046608c85611106046410c8e03053e13fc101429f80e601c42188f9e840708647019125120e04644968f79053e1b7c88e87030e161aec25c89a9134e188c49d84ab12da142406f8071114a07f410188cf2716071c99a82d70bc215047d8493b899a261a496c56101d603a403980710056009c3be94db265613fc2bf89a0920f01c4013801b02963692441c6d50b350a7e039807111060a7c7b88fa9120e1af4a7e488380e210d4a628f82853f13fc0388029125a24ec4d28f8d1eda241c14f888306c6400413f8f8a934b1b6c36886dd003600a435e823f0cba0cda49dc01b00520a9c11f492d89fe1b742178f870dba01c47c68fd90bb6220c496893b046a26927bcce0300ea01c4a628f789c071124701484585f621127c7c1791b83370403d4f878d7a54027bbc28b0159380e03b8219087a01cc8c694d3239514f62d585d289a721943584219885e00ac00d8401004e006c0a58218876b53fca48821b876a380a10cc1192a1212e49d19125085e)) (q (ReplayFast.packedGroup 6 0x3acadd95b90066570c1aa816d0296292c1d88f9b150103ae07584a2ab871c34464803305d616bc0b6814b06aa174c1b683b10c223f9c5dc933515014be61b1867b0cfe13842ec81a725f1269e01b80230b5a269a95dd2bb09c14c2634d83892b5e1d94262857d01ca4c22ae0c4bd097e54d2adfc5a50c71313eadf8c590ac6313aadfc5670aca312a701ce031436146c6264e038a56144c50c4c5ba6c20eea618ce0318b6188c6184e0398a2313462e8e0318b556f61ab8359013a56e2294c52b0a2614a452455bb86c656e401c9585834e560a691c3632b42069cac24a4b9496146c2968d229497292c28b8a6aab0b0d8cad09585034a05aaadcc2eb05da00e272cd02d23aa396493055b788ee45ea984c1ef261156d63809340ab67071c1ab558585ca0e4c3519585065125061aa89410d0156c60a09373041156be38283890dfd56b634286cb05d616bc3404cf7859233daad5c7d506da56a6a5786e4926b0e1c1728934a2f315a48bc55458ba655142ed55a790be21749b292b10c7614fca7955a5a68650c2acfc60b0c0e551e26192e2a61307d49845527990e0b24a939546a9eb18fca7a542f8d0a18fca174d33aa1a0dd4a5745a99aaa153c699456b8d2a50c495a885f10ca21741be837f26ca1c94958863b0c6e195c2b585a9020a26923eac69f05ca0d8cacf479b8d261b92147c3630f361f541d3836d06aa074c13380a1051d4c1e983879aab4718dc32c86e4ab430b941c98356a6a70b941c98354a63b08d49a984ef2639567e1ab8355034a069c4b68934ab3b154c2a58d5aab3736246b14ef18d423bc2accc6cb00720bac778553991920e1ca9c55918d125642acbc3cf091154d6380953499671a243478cb29b1f34046068d8f194a56561649593846a368aac8d4310f5b4afc42f865f0f594d4e11a861d26a653c4ac7c65b29c154862b29520ab1b08d458b558b981e54cc6535589846a2c7aac3c5690aca35f2ac2c96d06a9560e13d92eaab0308d458a557fa57a1aaaabed54926954c3e98782f6aaf7357c2a78d3aaaf31a0c36582e50d3e1a02a30d46104f555de339860aaaeb2fd42a58bf6aae7136c5f95571846a2e4a573cae70a9615445744ae79aaa155c573556f85ca0d72ab6c23506ea368a9a6d34d27fd55ae26d8d50aad3135c6bb5567846a2c2a57dc55b15f535062a685591a8155962a685591869558e09e860ca8c316bca304d898a9a154c6c44afb8a9a154c57d556184ba182aa17c6cb285d35162a685591a89557e16e8eef9c2a3bba6bdc5691af555762a6855318a1556e2a685590aa634faaacc50f1afd555e2848470944704ec51155558cca199c3024825904a0bc2aa9c4ff209d554657f903caa9f099c464554d85ca23241c3869f065625b41904da985ba36a277dc5db0baa0ff477d554baa62323aaa4d0b905ed551ea57950caa8b19f497c55438a6e1afaaa0c50f0a46348aa9fc5a305ba1a54a9887b10f56209c38f84e5269554f611a8f5b9eb64ab2a9dc6af10be20bc98d934b09de0bdaa9cc96d231954de7a286e4aa6b1a6c37d46158d161852a99c2352a630b74178541b87b6506aa97c35f05ca0e1c1ab50eda1720bd286bd0d721da06dc82946158c2a1ab2a96c3930d461bfa964c6cb05ca4b22a95d29108624a32a94c46b00ae11c2556caad10f9549e64383751abd549626c84d71ae5260608c89809eb70b747ad48478c3e211a306c60d0d5d548e076839e9c0715a470155218ace35caa8fc365029d5476421882b27fd546e38093869daf0dd476b551980660a02a7ec0ed29f90d160c68344aa2f00d4011814aaa2b0b7417a5513827a0bca075c02b01d5544634187070dbd543634a950b86ea1b92a84c131031a0742075c0eb29b5541e1ee94da841f1694345820ea6034c046d854ff87ba0f3c2e9422f845e08842ea54fd850200dca6d5429a85221da404c619101153d61fb93dca9db07ac09281aaa9d73d6c35854df8c3a195aa6ec6250b56534a29ec6250a79534e34e8604a60f4c1c17b49df827e04f44ef460d8c1a217aa03c5692969211e2d18847280d49b62b4926ca99f008c12254bd8cca1b7aa4bc61d257d053e341814e908f211c31e547b8c3a380aa30c2210bb1514e1fb85d8a87f0fe4255411b82364ab276bced7255950e61fe823d0bb150a64309430a8330ff42554933823224ca9e4d3c905ed25de08c8976a75f187ca0353a3844e0a029c3c69b0dfd053608f814c8a3b147428f850b1a4d4e167cd8a652703144c52c533386ee50e4a3d86e4983f4fdc9568c1e98e703fc639419b8576066a730c0f51cc1162e0ee858a9c77078471d4143809a050a227c4b9089d0ed608083b4843303d410c519d8db24672989c6910bc9251e07f94529273251c49c52ff80da4e1a3a4c0fb0e914b5e25993809d0703fc7414e7f83ce39fa758c2bf1d61218e07f8862a24b19f48924f77808e3dda967c1e3285108de02082369b5b03e46d64e77808a39da6fec0f91bf9216615f885890a701bc4294851807a21426ebc4af1bad0d260228348a59707c4a6e4f1b824a50fa736c0fd2709399e3098f1a9cb70dd49894b0383ea2c0a0d8c06b03611fce08587f2907f03cc41f46c78e0e1b1a496c093012e399c04a8e5b299e39b20d7c6cb035e00d40d680ed29b607b406140e981d201c403b87bf01d6) (q (ReplayFast.packedGroup 6 0x4bee30f8b729e733ce417952f9a6361d8a95dc7010eca13149c352af897a15f294bc4bf2836536a157c077055d49965fd9263846a552a914cd2b14f63034902c13d046a10228c8c69b2b69417e365958325d600cc82f50b387b2092282fc03709c24e727a6c1cd1c92073a778c5d300c608fa4a0c6cb1281396631585e28faf1c943eb4db58b5646426d1c12902d934c61648b5e93570b245b149a7897a121a439c47507be128a379d3710fd503ae07584c7898e183e2a9854b1879131e61f854d18a108be0108db481d703ac4d3822f01d6131c380942f0aaa154c5c0450185922fd2263c9ab0a02183c26385a88dd72fd4a938cee8a0314042d446b7a7da174a280c5290c7e26ac117850107ee1baa280c64b0a96154caba8d171ab233bc30d82c905a64992263c0eb0d3a51dc2d583630c7e50bc29484c70baa174c35381a507ea56ec280821f0de6181a307c0eb0d3a16ac1b186850d960b94abc860f0d6e069c69888730daa1b043ea84e1060e0f643054d318b5655e434e83d10daa550a697c96d1a530c1c1aa460f86c60b9449d85ab0c7e14a42e983f50c1d26ae2d480eb285e1ae4312822f0c96154c4d54b858592195a4d5c2d30a9655d44d58cee936f00cc01b84e093570b2492543fb87f6175a117c22f01d61c044d549ad87261f52117c0eb045e1c244d5d42f172215645c2422f845e16a235bc2e50d3e560c01b89b6845f03ac35b89ab045d131e31f83632a8a0ff435384c693571534a1789ad0a5226ac69784c68d6f03ac35b89a78e1250bc2d446b78d6e16a2439c53d07e6138235bc0eb06c618fc294942f01362e442a68c07135633f416488731a5e174c2ea83f50462269c35b95b906aa327c1b68da28d6f026c29489ab10e618fca178d2f0ba60fdc69486b70a4a29da697cc0719fa0b2431286b905a6192c92546b7813614a44d58873180e33f4164942f0d6e18fc0d395790ba60fd427046b78c4a1adc169864b24c53466426884b26ca4ac437186e90cb23d3231dc84d10964d94958863b1e8a568a618c5531861313e07185829863155461949b98d2a1b8a075c0eb0b51265e43288290bcd26062d585d6929b0d8c4a645a9aab616a24a6d5a1034a069c4a6497f804200dc200494d919225b435189348b5316a42aa854b1a6122a634285ab255d226e68785551a3121ce2d785ad2b75131e1b184c70c7e174c2ea83f525f656ea386c11912fd1bbe9a286ac8ddb1a2c2d2950f10111bae2e985db0b5e08fa294c63f016e5062280d4a7047e0bac1aa44c78cfa16bcac143b18aa626e2117cb8f0a962e42075d42f0c7e1a1436580eb07ea0fdc1fe83b1098e4b4c35385292b7256ec2808033045e3bc431846a78132027c25344c781d60fdc263852992ee154c4c044c7898e0d8c82f942f07621c1407583fd07ea56ec4db86a3065d14061b195b92b760d5437789b6898f0ec407583f7098e532408c889a898f0d8c1fa83fd20be50bc1fb95bb136e1a8437686ef0dd610a4ade81a503a602cc78884c701dd0ec6075899707620ff4280802702951406280809b01ca039c761450187fa0fd46da95ba876318fc4cb86a701d60fdc28e853507fa0fd4a17836320be14a44d38501076224cc45446a78af603ac1fb851d0a6a0ff41fa942f0c7e0d8c0d986850d96173c353870d18620e8c62792051cb24a041d8821b13f625349308d2f245221cc33995b3216539666188c4f0e1a15ec1b181b30d9644bc28083b10436074c94b94131cb11a9e07586a70a5127ee04d80252b7926e62a68d8a8d4f0ff41b186a71372560c0d3814a93730bb40a546a787fa36d2294c63f01d60ff41b18529134e26e44cb942f0d4e0ec41aa867d05d608fc2ea46a786c607347b5857b07ee14d428e86a6934f08bc13d46a786c60fdc0e994131fce1a9c4d389fb0c4627a24d3d1d70b1a4a9a353cfe713e514a61b1905f1372265c2bd80eb07fa0fdc1fa942f0a520ec40e681d3034a02cc7888d2f0ce61a9c2f785f506aa131c4d3827a9a5f171430786308a5303ac4dc85288c1f26dcadd802709c2183a4dbc03309c256b24a6c07512da22a6adc83548a530fdc28e85c506c6417c2bd853507fa0fd40e692bb03a606940d38f6b01663c44a098fe7129a183c2f785f5098e269cadd85291151269e01480ee8c1f1a14ad6959925ba01d403b864f0c1d253635395ad2b762534294c4d1113514764d3851d0a5229942e58d50934f269caa089b6937f152c6ae49b98c7e265c07583f72a5e23240d281a712da24d4352827b0c6208ba4d3cd4b1aca145c68c49978e1a50ba49dc09b005e560a280c57b1862313c94040eba85e18fc0758705134e12ac4cb80b7004e14040a58331127526de697850d1af9265ea17863f06c64be433986ef28c20d52075d42f0c7e03aca7a870d134e12ac05b946111921a9c97c802702960ccc49d494d937e265c4d589b9129a26dc26c82dd0c32083a97cc63f09564be404c80b72b5a56ea075c0eb0c7e269a525c6890d1e1a2c65740eb949650bc386863f06c612ac04c80b72826518407588c92b7656e40198355029605b41d895c30a3a4e12ae1c63f0956026405b80eb2b7651841b195b9285e1c341aa83b1119200cc0b6814b2826292c29a8fe70aa6152c52d4a4b8c7e269ca17870d0a6a18fc1b184ab013202dca0994611192) (ReplayFast.packedGroup 6 0x1ba62d18c4b183630bc31dc4d70d324dbc9d745b59876309460c82c909b61a6438f884b0cad16562d18d152ab631ea1f0c61f059215b432b42f5859252d4147c5610b290a363758d5e834b34e42da81a50abe0f84147828d1dde0bd42a68d5085eb15a42a686930b46311c371887510ee4d9441c93072a9e3242146c0eb0e160d8c6ae8c0f1aee1a4c62b823505ea0b7465388c9070e099c1dd930705860a321f0c3e10abf35ac281c54d1b250f861478b990a9a0a4e1b18d03181e35dc164869318ae08d414986e506da0d54133879f260d0a3e6b7854d1b2d069660e80eb051e553463a8d43034a0f84a4085030a9a353c6478a630d2615a426d81590a0a204498d92651889140e6958a7b181a356c9028c5487c3350c1f085030a9a1c1c1b1856d0abe187c32b82c3077e166c2ce86bd0b0a131426092a301c610f404590328abf31ec68a8a470d2a15a426d8159102a26e2281cd430a06350c38383630abe0f9c9d7861f180e20b413392b106aa0db437485610b35157e63e8d2117da1a546178235187d140e5fa8c871a2e187c9c38c3c87c3140c2a68bff1aa6324c68f84db07c1140e6548d2d1af230446af86990c3e135c9848c58851f0a3c2a68b970a9a03ac5cd85a30a9a0d8c2af861f0ada195c281917917e61a4c2b486e310ea21dc4178e1510264ffc21894f88a07140c1648cec8adb346429f863a8a07187c349856909b61b8c68c88750a06195c9b28c9e8abf15341b18d4319c234545f485690592346497d865687c3187c34c930918910a3e5d7828f01d60f8407583631a86157c1f393af0c3e301c416882f04ce4ac442683550cae0db4372869319ee30022afcce31a422fb434982c91a6656ac63e43e186c612342c381b30abe352467787db0a02350c68b861f0cae213468c863b105e15b49ff83e108f90a3e0758d791b2a30446af8d0509ae0b246a18d2d07ce4ebc41a882b101613c4098828e9c8b1a7472253098b4608d416e95449c8b1c1c29986290d7d350e38385330b3916d62da8d39a57a25064a0854d0a9e34e24a0cd5d0ab2350a2dac5b5128136260a581d2928325042a68eef1b12311a4a0cd5d1aee135c6c985a31a4626b462b45b581d630741b1893b0d961a0c34d905f1b1a1a041ee8029005601c403b85b51c8a1c36386854d12ed0f761b186830d3625041c486cb07ba1a028bbc5a317a50e561b18395034a0d5a6d4d1770d7a463a6c4cd5117fa35ac69185a317a632424d6cca72a96562a1eec1a50d0626b41b1893b01d61b2c1ee8d89257e16d401084051b514afe2999190a57b0d8c07586cb0c8a54428bcc4d92ae5362607581a506c616ccadd80b721da15dca8381d300c23622876c7030b353bbe26c956a87bb0f4c1ee8d889c8b14cca714da99b125704a6d4d8d834a1b2c33884e100560f4c1ed8d898e061294059859b0aee03ba2b5c5a30c1e1874a3d85470ad531463448c509aff3294a9e8c0c9ae308d4876934a87630ec45ff4d6589b23bba6b1d58f0b7935862d88e448a0721d443b882f102622fc281934a9aab0b2414986e29a0f2e442a68ba8902b20542824c958c3a31a6a1494f297b7099c9b2930689a7134c2de4bd3846a0b746344503886a140a3eac68d0d1e32521d8cc1109b22f4c3078bda81d70ec40758d070faa3582683c3b101d6518267ed46909a933e608283bc99571f6c39b44d3904e134a64fc285260d301ea8e9306937f301c35849a5842e1e6615b89a48c1f1a3caaf43b18c1e1e644df83b1193e56346c4854d19561a346b84cabaa7613a4275957c993f183c3cc955d137d0ec63cc83b0987f0b7417a49bf9ac635945fb8c3f193e352a307c5530f3226fc2a5860f2b3a55d46a48c9f846a168c30e8c978d1a4afa63ac3631e99314630e8c4d8d56301e95e88be9807149c2878a6a979f08d4412c2dd0b46135c63447998f32549c0758d610f32549c07587d58a9a361a3ccd5270f32566a3cdc82f109a195a3ccd527173e549c3cc954d06c6168c984879b0faa1a4c26d8569098e1b8c43b883916891f566288c071ae2327c11a869305ba355417ac5a309ae1c7c41687ab269613bc17a479b9b1a32ac60a47998b52549c6d487990faa0db45b28c0317721e6c58b823505920a4c37486e50a7e196c41295a28f372f3c3cd82c9295d30761b180332b091e6e62e879b1899300e6288c072b3208d416482928f33168c63a8799179e30546038c0317b2136ca86883910ed1e661648cf919fa307411a82932a1a45e464b42938b4621d4417879926ca4d2c14994e10c6d307660e9407189933f62d18cab995635fcaad8c5c99f3314464f95792b2531d66838cfd19f230a463a93b58d26136c2b493b4ab3335c43cd8d8caaf3327c1ba8d8caab708d416e84db18d31a646349530aa8b1c7c41688be9b53549c2d189ad2a8a36a42a68c069b53549c2d189ad2a8a55742a682351ae2327ca9886991b5155166aa8c3f1a963224aa284db2a971a6416e8c68aa8b2fdca998c88a67f027c99f5543865a236aa89c2dd2a25550611a8b20aa4f152c2a98b8e90730b7434c8838aa1f06340e653b585ba4ed44dc54e181420f7c23a84a499331a4c34a8c98a8ef15942b38a68a60f168c31c4291846a4c1c14854618aa6152c6ab5419aa6242e685c88bea70f0b749c2c23529c222fa9a2c7d7074d)))) (q (q (ReplayFast.packedGroup 6 0x28a45a0455f9a8a55ea240c48119e51406374850f0dd2149c51e4119834a046407583e18a120f76385859c85b70b541dd4293846a4c3a08cc1a5023216545e3855e8233069408c850907c20b9414982db0a02153428783dd1af114061b185010b6a168c30e856d1892354c11a8c968b6b168c6128cf519da08d4344861d0ad216f49f586e28a0333bc6af85010c3a5692149c1a5023214241f082e50b6a1bac149854d17f91bae0758b111a86280a2dac119034a165428483e105ca16d42a682928adb0b242b694de8dd333b428d8a3a8b6b0a4c6b78c4719e6354411a86930ad235522cac1a501d61c1c284859c8a7f15345b1450d97b6294429285111a4d120667d851114850f8628180ea851b129c756848125b1046608c828d03490f76344861d09d24d3217ac5230a5a2962146c28d05b70b6c287852714110b6e5f9851b140d0a3616d828d0b46353c28d8a62851b0a3461d8c85046a4f2a16dc50f0a4e29c450c8a270c3a4e1a146c68d0a36285c11a949682330464146882d0a7d0a3614681a502320b6c3ed8bfa85b7168c1ee8a0317962ffc5f98bd5276a2fd2146c119034a0a343ed828d07ba0b6c2a686eb0a1a149453442db8a9a30bc2868c4a851b03ac38385090f3e0a3416d86730d7e18449c282f4851b0f743cf8363051a16546248c2b07c230922cac5a30b2a2f9426d851917a628921eecd4301d504660d2811914fa046407581a5257e280c5884119834a04641ee854d137d0f764158c46823303ac0d292bf0232204c5f38a710a1a293a08cc1a50a1203ac2f18611257e16d408c83dd05b64e143744119926604644a18bcf12f916d62d181a50a1203ac2f18611257e25dc1ee82db270a16d461e43dd8d361a0c1b1893b07ba417a501cbe9141214345014be98a4a14445f54be78a4a14446924be599da0f846a94bdb9aa2299428c8d1c94a329442868a7294fb2ff46028511141d24ee60e8363127603ac3388d8d20bd26fe6ae8d770a2229f24a6c4712a524b32310c5a30c41249e21b8188906b30e42a78c588c7b099c31e4825851624fa29fccb11a16367c1ba853e8c7b11d431e456b81c20e7a29fcc1718be32c4aca8d0a8a071c0c2ce44d38b4618da175c4bf267d0a4e1498d96834b134c1d882eb0a7e06921d8c2e517b50bae07584d30e160d8c41282e505b6168c0d2833905d6140c2b583b1137e1a246b242eb8e160e241dd82c305d6219439294de904b134c075870b034a0d8c19c894d17b6140c412854d137d209619c8bdb0a0603ac2b5c70b06c6153441a953d104a3162281c5a30a062fd44938bcb17aa15ac1d845038a062f925edcc1d01d61c2c1b188c9070e09ec62d80211b11140e2818c1917b6324a281c68f2a7a312430e8503183d2f9661e8d5f17b708d4628494d81d6134c38581a50d520d8c1c4894d17af0ccc1dc49bf904a304241acca9104b187499a883506da469a281c8350a063132269c1a509a60b944df853f904a2f5c2a6853e97af15346224a298a9a156464049bf937e134c17282db034a2f5c2a68a2897af2f6c2a685a317ae1874347860f09ca4d325edc61d270928a62d18c1b0c3a1a3c956934d10be139470a49bf834a134c17289bf0b4628a45fa8bcb17aa45e43074a29945208d453dcf5b168128a660c861d05924d0c95649bf984a2f94a9e8c70904b35fc62a453f97f654f464744d389a606941b188250a7e28a430e8363137e1ac42a6885f18224d9499a8f45260d26fe2d1861d14f618741648835135b153462c453f8c3a14fc6228bfb1ada20e611a95908a7f20e429f8bfe9073168c30e853f14f63122412c8390a9a33c44128be489a706944d684d3137e28a62a68c55263a30324dfc61d0b4615344df8bcd0d62217c41793ff09ca183c6918bd6937f168c30e82c914f6153430e89bf1895134e30e8a29188a2fec11a94eb0cbe134a514c5a314522fd45e591790c1e348c5ea4a298b4618741648a2914f708d42694a29987626fe34693430d5526b60d2861d137e15346138d01135a2f9a4dfc61d184a33c45f289ad846a26fa425c6a50c0d14fe30e93f710ca1c9442f93650b4651ec32b86370a7e140241ccd051a02187499a93f706da217c5ed8354906b4d0c9fb482599de33d42b6861d0d124fdc62686570a070a14ad342eb8c3a1ac20d2c1a505d60b94412882b0a0620b6412882b0b4615346bb84d7135920ae6a88bfd1ad632446ae84db22ed209662b854d188d0bae17592bc8c7708d458842f5984a306462482f517950bae075870706c60b94176863b05d631d46a1834f1ed60ee4120882b104a1534914482b9a9e2fec6228c8f14c64bec11a815922ae1af48ac42eb8c760bac172879f0fb720942a68d011b2a32941ba8d8e8f3f33c46b68bfb188a323c164956c85d703ac383836305ca0bb4175867d0ce61e7c1c483b9077609743ed479f8f3e204c412854d1a023034695823505920f9c30f879b0b8520962a68c54902733c468d8bfb188a0b2430f92630f621c9432b463b81d60b9416d8d430c76204a374c54d0dd1204e5958b11046a0bc497d90b88fb7350c38387652576193416a80b303a616740a586bd0046567a3cfc7070a664d02375c2351a5a54fc63e463b8a9a168c3758c0117ae18ec5f646eb8dd208d43758c7d14520f9c09e8d708dd72094a0c861f1a41) (q (ReplayFast.packedGroup 6 0x1a1499f52fba6de3752508c43d08924bea4e6ca11144a04fc4e652fba5f63cda9b7c43d1e6d4dae07f8e7084ab084c12a534b8d1e4fd4a984da780c6369c2025341ab1a2ed299fc2a104814c7632f82f0a61f2c443429570a6171a143418632a61333c41dd45bba6de16ea97dcf2b00c648a296dc2b91df14afe10992bd8572094a95dc4b109a94a8e9ca87dca4cb127c203526381f235e424994e6a45703fc4a34acf80ae2b3a914c685159d4816578813d157d29b62938a6c9adb04fc54d497d809a35b24bbc97d12ee2a0a8fac6a50651478ea7f84848ddf169430c86ee87b70f6ca6d4a4386420c940f88a4302d5469e11a87aca3470c1c39f519f8c82175267bc7010eca33dca9a519b83be078c8cd514f83be075c0f1914ea2f301a4035806f1f4145de2c6820aa2af1b740e74815843e3a82373c693102a1b9a899c11103b256c263ec05118f941865e983cf018532f665e913320c145562ae8d129a1318fc2ed4cbd837e418212bc2c104ad31de6848cbd06ee31da8a6c21f0632097289dc0f300fd43a6325864d098a1bfa3ded2ab06de1ef2838c70519621bfa832d065037606d48385065a0ca06fc8d1506da0da41224a8d041207a40dc81c9049209601b44a881d7020212d499e939aa1ab008c04350d3a09a43540db90e8a1a343440db90e2a0db43940db90d2a0c341b40da9060a26706ec8cf50dfa1be2ef43098bc0a24f2ef4ac48b38a1bf187430c8bbaa18b4f6407750b9808201f23d3c7790f4d420e131825f061e08aa812c367039d40362a4900ca04340942a49020a0bf10f48945033897a50d2696c1d902f234b2811c2270be6097a7e4d13309fe44a27d5d39d04fd3e9615d937c9f13076c89d4f77835e1d727a2c3c9096a105a79cc03d00f93cc60f99408927700dc01a893a9e0b0764a6c815c9de305cc8214eef89320d244678ec98fce1d02763c055048a08fc32085d29d633ac42ef91f90b724a2a758d1df0b724882756c7070b3935d60818d749cf716ac31285d49cef089c12e4e73823a51340b84e6b80a6052a731c4bb07aa0922723cec9082e004400bc01710dd378e21c8de29bdb01ac03682fe9ac704f4a4f47ad8f5a19646b147ad8f5a1ab26f4c6d50a7936d612d823e941712f424247938f26282c28f8a0698272ff46098521141d1e4e295852717ed198e33185e4843b0cec10e8793291136b608284b3269d367e60b83bb058656926cec0630f0d365638385330d7d363e15c90229b1b0f2425a806f012e077ca4c94a50e864f949f7847d2912064c057419780d2065a6c5c09d01320aac4704d89891e233a5f3c1e709ea2f9a6c1c4b9287935fe25884f7287935e625a83c9082935c608981d703391d3e01f874e9adf077c0af4cd983ce33626b6c3c3086635ae27683ea9acb0d2473d81b09abf008c2424d5b871a0cca6aac0fd00fd353e349930b2885351612785e69a7304fc8354887910e41aa1a1c2df068534ce15282d49a5b03ec103940d00f934ae0ba81731f95349e16f871e9a4b4b6c03f4d2380ee01d403986a518b219f41944d21a73a513a68fc60304bd0ed602283b49a3b07847584d1b8176398a57dc70b0b352b9e57d8ae69a33190ca1c4d1381ee3dda685c0f51ced31563208c5497b71b2c5ed415780d6055a0a9c06b02a5341603593b09a07076c7394cfb80d6541267bc69d1b69251e224804300f921260bc8947087a4b7c4248015000a39aa679c055262d33c616780ee99df16c49714ceda5fa20b2672c053010d338e030840099c315e42cd4cb9825606aa658c38f01dd0ea679c83a89953015c0444ca586e656a264fc099013e12a264bc6710ce604ba4fdc363013602740728de913f531f608380c0985f30bc673855919dd31ee2ed85d50b5a100263ad3a50e5931c6300868098bf0d9c0e94c5b83ea0e7244dc89b0aa615646894c598d4a182a62ac5af04761752628c1d3039e047ca314c4b85d24ca2622c039034e56f22dacd9d0b6930fe1888680987347d484f8289245d30be2a6854f19c9237e86f8fc129963dfa3b3c79d11be1d9a60fc09b013a4baa60ec6d703a52fa6915908323c51e1e04f8be88b7f1e7406185bf0f0d2d4e5a9855916a9306e36f9487039d305e1b692b49823490484b828b23e1237e9b588df050e1e3a607d3ef180f01246d64c058cfa088c7784c0183da4ca25f6c0331d8d2fae07481cf03a6026c5ed811f268e01840618be9879e00e25f2cbe521d23e240bc90c497cf04440af4be597ca3e940bf914c97cb05cc0ba8fc88b7f4da42df4bdb806e00cc994938301da2f4ea6d80c2979f0f6c2424b3f864a391c1904a7fab0e35dc2b38d8a94fb044c6f694ad1d6129de0d181cc94e31a547824a6989fe3eaa1d4c3730751298e77795691ab929663528a190d01294601f807c949f2d345ad836f16dd28265048cb9167d290e1928a3d82521a0251dcb9b0a9a2eca50cc2e7143128a6071865294330ba401c4a0986ea0ddc5a747298d121ca2280c06d224d12062808480940702ec25349bf82fe3fe24bed47714ee15a4535497794fe250e2b18a7492770bbc1e9493380de4552416c061029520ae595850f1659204e65b837718e11eee3dd88768fb71a7c374479f8242048c34046eb865a1b02374c2e906411b8e07780b11e6116d63458d828b2b2ca42ac8b2a8adb) (ReplayFast.packedGroup 6 0x49b2012c61111b6039c072802501ba0264018801d013a026c36a86d70e0e193cade858305b20ac406e82d911e6247c478882311c1054e30894e505fa009407280e701ba1844a7290c5013200b400e809d013639b41c48dd3064e194c9e3814511ce223c45b813921ad029634286410cb9028e051802f04be0264016801d0136054c0a5890f0396029445b427185ca307a0cdd23d0bbe482a08bc09d01360b941ad40a58132026c7ac949304dd028e05280a301ba18442d58f9918b2045c16c94e51235045e0a980e70c22193c0cd801d005e184411f9503022e18fc4958559161d066e04c802d013a026c32082ab05620da448d88db060e0dc46e0888b1f023df47aa8f7b1eea066c7b940a58146184421a80a5219e02940a9809d0136184413882fd1ed20e241ad83af08fe19cc9ef89c284e34ecc052c153014909be833906c814b028c052839905ae09bc1c4827085af026404e8641080509c600e802f0c2208fc08b9543126109be137847f121d09be05280a3005e184412e80e5013a026ca2e83270d42374a08bc099013a242c08b8f5d050a3d8a08bc28705123f42052c0a3013e0264047809d013618444108153129e22144a989c712e2236416b93c112ce24bc1b78fb51fde3d9c80a8ffb1f3a09bc135827101ee12d41e481df022e36344a5938d08ee1db4052819c85af027404d835905ae1b7442948d992e2254c04e802f0136270c130896f12ce0d641b188d90aa226d24b7c92f06de177c7ef494f8146054c41080e70c22253c4d8896f08fe19343b249b1805e16ac34e9560929f028c0178611129e1a6c4d885ab2ac126c63b280e70c99253e05181531362253c23fc0e70ca611fc814494f81ce194c4e2894f06ea406a4d8c0e70c9e5372497c09d01363fc47eb8fb688ff177c23f4853a66e540a411c373013a0b2479a9253137615944d848219cda0bf221ac0dd004a039407390c50b56182430586a10c9d100e1b082b08733039417e8398864f19cc88e42d7813a026c1ae91252aed091e81d85b9208d028e051815381ba007496640a3848e100c05182d7121e246c2ef86e105f2026400e809d005e026c30888db04be09147e68fdb1f5a3d7c7f582150512054c7ef8d1d064e21620a9c6e106121be47ca81531fd1091e051890f048e100c05182d70c22177c48d80e5005e53941ce825f123e23c47b08fde848f100c05182d7003a0274017809b05ca0d6c123890f0bbe10d449788d304be3f3221ac2d70bbe00740178247014600bc12f88e711c208d47e6440381460b5c201843508ff039c328802f04c23faa201c02f04c2100c21a8fea8807100c21ac5df121d100e01680e5005e098420181711f29100e0178261013e3f9425a80991ebe026c7d6809d1fb61b84037811702a63fa437c8fdf1f7a03e40db8e3a82a7026c7d681df013e3f941e484b50062007427f85490aea208c41093d728ce105423e842f086a12342018fe08147039404e809b1382054c05186730d4a374a051c85308fe054c4e085dd05ae039404f809d013618446c586050cfa374c17c80a3205613fc48040a38132023c04d8e691ede40c40518fba9cd3027404d8e691f5d362e4e080e70c9d11fe23f885393823f8a3fcc1b7041111fe23f81531382039c072802d0c2205c43528319298511fe2ee82d7013e00c400e809b1f223e9c7d1854909720f2423f847d0ff24f5c20b842f086a10147cf447f813e3e8c04c84931ead054e4e0891b0c22362c34e80e727b2530a051c1df022e0f2425a84ff0a9239fc429847f0fd61fbc9d2946725be4b3c0ce847d02be09bc13880a3014a054a6c5c09b013a55bc30894e51b16247c4788f6186e623ca6c5c01d005e091404e80991ece3fbc7ea828901ba0b646c54e6d813a026c7b049c1938239b448d4f69813a026c1b083589cdb027404d861111b639b419582fd1ec30d7c1ac4e6d8c2239b446d419b83c206dc0cd4e6d81ba026400e809d005e026c12282d905560cb4ab789151f9e234c47049c1938240444e0809f2012026c7d9861111b61be480689b493830b5c48d89c106560e2417e47e990a61fa49674dc1813237047368f629b8303dc07a8fbe9383184404e89c11b82026c7d7832d0bba0be418383090c123e5c37c8e69822e39fc7fa4dc18c221c0406e801d005e370430486f905b20cb4a968245122b24546c5826b11e13706017936c938300bc4e0936d013a027c7f9809b1f72177404786111fca182415e82170df240ac0f184b910dd270604f80991cd1242e7b08fcf05163fb216bc90b1382026c7db809d1fe2371c06e8f69204240a437886f92026370419e86dd12ce4b9476c897105ae24c41648ffca0433da47f1c0e701ca16127ebc33d20253da604d8fb7013e40826e0c09b1f6e02747f880250062007480995bd067a259a4e0c09901ba007404e802f0c222704a7282451fae370416c82aa9b8302647b4809d1fe20a2447049c18d3a177404e802f0136184412e860b0cfa27046e082fc938300bc12e8fe3003a4e0c04e8ff113824f9c86049c1813a3fc410b809b1f6e02647b480e5051243ec42c83391381242e48786131215408681089b4a70709147eb4efb8c7e3bea177c037006a0bba9bec63f0ba54dbeabf93fea6130da4984474d8d921d32170c4ab094e0f7c23a8f16826f0b8409b82f2a67f))) (q (ReplayFast.packedGroup 6 0x216e18c9044842b17cc82880e301c2037410a8f55195e271a10ac603209217cc82880f10082110c03f872b042a12c42c1cdcb2091085681c80f101c603849d493950082177404a8ddf1bba0854824843d1d0606544e280150e621de442d80d5057e411482985fb0c0238a481a817909fe057482782f90df22c0c2c183a30b0e0832714c31902e228f60938a3c90b701a442d87f5206a075c0ed9037208a0c647b54215808217dc8288453138a17743958759042a40f46e5c60320a5085610a82bd04a537069ba807e9b633704078810b1eaa40e46d8903d1c5241246e5825e9c5340e40858f5502f2076403480f1087a212427f90b9209e502c63590451ba737448294dcb806e038c1244dc1895e12c48258e63209136c604a817903b20af4713885b28ae0be42599043208a413c8298d8d875e2c0a6c5c17910b1359627f885899eb061451c4cdba086527481d4ccd821641042308570997b007404f80dd004a412c828808708c2103c8244caf80e2042c0774c93a07e0a541694c7783b60aec3fa4c6b812a0afc9ed4aed87a64b423c5c4170bba177c81e878b04bd15c632a9050881f2af4081806f095e025c2079041158215c460993da9447516c106440f9446413c72f9349208e042c08184af081e4b34826801f1bc620049eb8d7f297e40d2511ce5f2692040c257858d09aa20049eb8d7909e6103c8264571895e0f249eb84170bba35e4081806f012e2b04576904f03ba163427f87f5129640d43fe881b14463c6c071903720a619442a486e10ae12bb65768c1383b2075c81a8f1b206d2bb6560806f012e12bc08187f50ffa2bb408184af209a378c9a48b6588ce32a2576c4af012e11a4978903b161e4124576858725d2022a587cdc90bba17dcaa84aed895e1ff49ad9047269210c426a4ac1856e0ae481f903d2046414a55ec431208e015c2178088954f084c15c84b100de041407184c5097e413c8258097207207742c694510fea177c3fe9051144610c472e9046944712c426a8e5d2691281e20b85df20a1256e0f381e312b640d24efc041138908a6113821f055612c403782832072040c4ef836503a608a44ffc3af208521660b890348453089c81f809504520844019904506aa270c15f81a9294a216481b49df844e087c7c782aa93af4b8c07180869397379caa949c78caa41024e2c0ff00fd270e0ed903893830c3482149bb897a0f6a4dac307208526c622d808c9327038ca464985812a43f2422d03f1ea640da12bc5dd057225ec01280790586377c6ee8f25096212cc8249053209e01dc81c810d1bce4114422903503e6095c3fb497b8006003c71b45f9812e12bc7924257884200942fc85dd00ee25ec17c82570eb21cac03f803b02d604a452c497b82e2505c09385fe92e340d40be947c92df0d8c0e94967a75a40fa4adcf6b206d17be0ea94088bd317bc2f4495788b2266a4a9c3690162074a4a8c9d513ae147c4ee494f997a4332497cb9b06e62d52495cc7719b60dbc657491f98ee0dd41b98c6a92374ab4656491581f6500a3c9c7931825242e4108a669207240c4858aab027a2a9a485c13902762f2a481ca07139604fc4ff49018932123c82548f391e6478415d91e491e70adc15f91ea91e305e40b148ed9b86235c6e548e189862382473c685067d238668f8603006e092246cc1d909ee058a42cd3e510b1235e02e8685079e4992469c1df25be1db43bc815f1c520672466c683066e386a463c9e313da04fc4e448c397262ef42878ba0917b130c12448b78d060cdc6de432f8d060cbc786488f80ba48a2442c3cf0809220e13b8cfb10ff005420a482393b62bb409e8abc9043277c5118ac088ff0ca46028240886b154c2ab8a948807100c10281ff151d100e5b281fd15350ea609581a8873f097c1944371992633341b78cf486d72c9cab38b6686b70d9c0a44335891a3592193c43d11050c06085808c85fb042c04542d780c252ca168c95b0ab2255a138d2ad261a4aaa0cdc87f21a5009601286230c3209c49e382d10ab615744c2819b12f50b4646188d729ea231c2ac88cc84e3264c01241bd866e0c8a0cdc09f01320fdc2524025804a0264016801d0136052c0e58ae6804b0094073803112364b8c7228248831f190c961415380620922072c6730cfa1812051c1752215023e16f83a8810318442218334804b028c48d80250d3e0be40a986830102037404f8099005a007404d861111e60b5c13883070602239c44780e50336023c4788363022e22dc0a282d103fa04e445e8951037a4322047c0810d06054c012869f05ae18441388307060203940cd888f11ce23cc17c809f0132023c016801d01360ce417e8369116e05140fe813904de22f4864903921ce436425a818f01e6177c15e886c85fb4f1c1b5419b86da039c06e801d013a00bc3088c1f0dbe0b6417e88e1047e0c9ca2e8915121e19340cd432791ce23c416f88d305e21eac9fd89151b610bf604c801d013a00bc32082450555039607286d70e02307c1ce42718d3e039446d86c1073a1b5c13842d782a6009404d809d2ade23c4016801d11ce052c44788f30132026c16b81cb116d0b5e04e809b03fa04e486490db067a4382012c02502a60cb2012c0e502a6027404d861111b60e7c01286c10ce60d7407280e70b0a0e7c47988ed123e23c4481890106de) (q (ReplayFast.packedGroup 6 0x75407680e10582252c3bc8013206a07cc827858d04b2083421f81fa84b303841d183a505b241020fdc1f303f6413a009c163207a01b4227800f03aa0b049ed94150ae6412417d8259002623c468288d382f64132007c44f0ae641240b1903d01da025c04980cf209640dc1ea81eb03da07bc81a9045209e003c27a92e308be41323a3d039089e058c81e87470126000c006903703d607b481a904502f2405c72a4747a072113c1278163207a07547be8f25209e0b0482281f103da3e4481a903725e628e439881b911a5113e0819038849f17742b99049049e3d5481c844f08c2116c22f9051208e41342c887470ae641247318163207a01b40ea904b12020f1426a88010ffa1f843fa8d89057a0ae481d903f2082206e110829504f5113e2b9904901da10aa127c5dd0ae641240ea80ed049e206c2138f19079a412c82380971ee9093e0b1903d0582093c8228f911f2a113a40dc5dd0ae64124076881b209a3d9c7b790471c3e41446b780031ef53dbe0218f7a903715cc82481d508ae411c02181970e8f025c7b7457382c640f40ea84b10e8e40d40f881eb03e6411481b904f20720b0404981031f3a3d5421e8573103613cc82687110bbe414423190471eeb010c0cb481b82c640f43a3903503e24114160903902063e747aa843d09621c448298747206a058c81e81f103e603b42ee85df0ca24144a8d86308ae7058c81e8747206a07c482282c103aa07ac81b80932072040c0f9904f00da3e747aa843d0962252c40d93db27ae16340768f750ae53e767d18f9c9bc310c46f04fa389621d1c81a81eb206e024c0ea8163207a01b481c810303e24114160894b10364f6c9eb81f3209e03b42178c61209a13cc96b8f7588361b842ee865120a51d1e2588163207a01b40ea8747209a40e40818f7509fe413c0fa81ef208a40dc97982c105f6024c9ed8d0527ae05e47aa8f9d18c310bc234846520a231848234f75a072040c2588163207a01b40ea80e110923d547d1904503da40dc0498f751f4e4f6c9eb841b085e022a7d3cf7520723e8c82281f5209e16342588163207a075407682b920a641047d3842f08361fbc40d85730dc2193a7d3d0390962040c42482fd1ea93dd681c84b1020621247aa8747209a058c81e80e11ee93e8e81c84b1020621247aa8747209a058c81e80e10582003c7bac5df28aa41423a3d03909ee10e425881030b2205ec3a38761100a207426a85590a5d1d1e0bd8163207a23643a38f749f3b03840454f9781f640e27cad37714713e460f8903902f240d27c7cebf208d35be0b1903d1efa413c22a8a390e56502c9d492ff208a07c40f69035206e13d49798d6e9ef73d9c0b1903d00da07549cc8093206e07ac0f68f7a9f034e741404f7d82c640f40ea81f303ea40d47b990449ef725c48224f7585f641127b9d06920713dbe731904a9e6b040481c474783aa07c40f681f5206a4bcc3a3904e92cb03f40fb444f83e207b481c89652069058e0b18f352085058e0b19052845717dc12f4163a06a08ac12f81630be6113c4e5cf611ea9113e828878b138d08ae0708021259a40e481a8f5501f605e48298163043e40ec020807b0e564ea44e5822b089d272e0ea81ed13964bcc0af48f181da038421fc45f053f0a7c04344198ec252ec20d424785aa41020b1c25f0be6414468f904904ba0be42ee81d501c210641238f55088610fc82784b9138240d427f893325c2058a21fc1f303ea40d41159038848f4144966935b00aa260412389f48833347c824825f0be64144826843f04ba0be42ee80e111e23dbc82781f3206a40e411584f711b24b343b08057297610648234f6f9a3e412427989ee91e341340f881f5206a413c27a89ee889f23c482841fba09a03847b38f5520724b340bd8021206a410c0fd903d061a09720fdd04d1ece3d5481c817b206a07ac81b80930396038496680552076015c0ea82c10426113c82882471ede21bc0fd8a9d13022a7a7b7cf671eaa038482692cd207205ec81a81eb206e0b042279051004603b42ee85df04924122227c1851eaa3974823808b08c24124081844e9ecf41340c290389e6b0c3479a4f6182f240e2499c4ff083523c607685f30c990f6e008903f083a17749d6422ba0a63d5407d80ed1bbe377447882f9266e40ec020826304ba177430086030456412474683da91e3414c7aa80fb03aa03b4499903b0082251403d90370e561cb40f793a90fbe413c478815d09fe13d400a9049209a180c75f8e63208e36248254933a0a63d5407d90451ec2412422189331472413c39581ef275225964b290369ec739dc04a903e9ec3180c9c9493381f60754070844309fe12e449982bb057e410481f829505a90f6e1ed904a9ebf0be412e4db181fe065a4e5c227207e087c81d802f005236c43018215139641226d8c227207e087c81d8037005e00a445e904909fe413c6f38db102193d7682982b7208208546d84f5983e205c2744c4430bbe3a226e5ce77207d1e2e085825f259a4144011803b00aa015c123904720a2111c085808b1b96117c82484b107861e2c3f587df07da123424489009b97372c2354f57887a271279ac25d006605b2736c3170d020f4c09484e09cd30f2420b4e37801a0572714c3c51b11003e0f2806b05f6003c9ed9401282a004c12c400f801a003c9bd4b03a06a) (ReplayFast.packedGroup 6 0x275a065c0e325c5004e0b29035003e032c7aa88d301963d542568027005a003c0778ccd0026272e259904e91a7234c04440cb82ca40d47b089cb019612b401a8ca2939701e425685eb05f2059481a872b0eb212cc829904f0f9240f417d89cb208a410c6c6810c939720742ee8027001e43049dc903e903b00d458745eb940e00d497185eb207a1f260198d1e8bd71f247aa89cb25be1cc43af933d085e032471b8e552082032c2f547c993961d84402842f08b6117c81c9047209a16443e4881d20821d1c8294e55885e032470fce1f00fd38de6aa8e1f800e09424e5c165206a272c6c4c1d92071272e0b29035021e05744e588d388be234c81c45eb82ca40d4064810f006a009c016800f1bbe37740778caf01e23d5481c817903b2057468292df0126000c398903700fa04ac096842f08a617ac8284d1f9a3e414a690c0331ebd328e51c842f25c5270682585dd1cc5068601a94da82cb414c0b289c10c9d05960168027001e270407780f1034241140b2903d00da049481b80930192043c01a80330df2413c0f194db209612dc4a5876d259e0ce4140903f130a31d62ee864c93832704638d049140f130c82949c182ca40f422784ad00da049481b80930192043c82984c5097e413c82581e30a920f244a594990eda1d0c0ce855d08f91e2e0878033098a12fc827904b0f164b3a0d0c125206e049c087803306da414c503876d0342131425f89c1209d2af6a6d904a834300d455e81a10a8b4b6482541a1824a40dc0f08127140e1db41b6810f00661fa481f833d0a8a068255ec125206e00d40938a070eda0db40878033209e536c4e0d04b259e0cf44e04a07a0a6113c092903703c2059481e806d012604a409380c91bbe37744a584b1095e412482585ff1cc5270681f87e98502511413d4165938205923c5c3390501194e019825e82cb00cc12e40c98192414a067c7e902c90326064810f0066033c26184c5097e4124827904b0ca6098417c86f70f1640d427f8cd90fd34b846bc478b8066032432982611bbe37740928129063a0c648228d210f151bde21e8abd1ea9194e06784c3209212fc82583c9098a413c06480d9021e00d400f8027005a377c6ee85dd0be6414421d84170fd64e9432983392b724b3c0fb812d206d194e06786470bba12fc82584c5209e130c82480c9021e00cc0078281207e0afc82283a125960be410ace7f2069033e0648027005a00cc00780ef019e0a0481f82bf208a097c10a8cda819f00b401380c9006a007c0198ddf1bba56e4067834784be07de2fd8c70819f00d40168027003e56e419c80c9021e00cc0078129025a40d4a6d90372096033c2ee86032092034c3f48ca3209d034ea22896d06b9033e13086530726513cab740c98192043c01a801f004e00b4007903d05820ae415e9053208a410481f80cf01de32bc81c8f5501a60ce4adc8351068e40dc7c5903b2552193c3268041209e1bdc2c68a07025240d4a6d8179209607dc63a92ce940f177406c80c91bbe377434085ff0bd24124828843d1d1a31cc825848d1439034e81e82bd2a3240fa067d03d057a40fc019828120a612fc82584c320920f24262904f004e0af481f82b920820b0482280d901a6033c0878035003e00b419c95b906a20d1c81b8549259e1dac3b893d70e86375c8238f8b2076084c38b80411eaa397c55e8a06861307a42f78309208935be03485890966113c3fa87fd10ae1f2467dc48d090530fe0b59034982700dc587c8bd20a5259e31690df20a11e2e15f903e801b0794a05806b089e31ac81f872b272a003400a87f505820aec81e90410f163d549d685dd0c060654824478b844e4eb42f9878a928f0794035844f02f2160c4a3872b28164e549d4815d002a414c47090490962065463585dd12cd251e2278ddf1bba251c82383d300fa10bc21e8453209241442fb84288b07079400480050082057481d8761272652ec2ee81950b0525ce4e1904492c3003c0b5481da976411c227800f1bbe377440e9049096235fca1e8de3206a13cc2469053209e28740b58f31208623c61748129187d207632a905120a61fce2f88e628f93113c8258901095e13523a3c4c3001e32bc00e80250fe641422c5c5dd0bbe414423489608ae7042ca5b44f581f60f5e0c2807c853f077481c42598bba414c262864c849f0b04039903503ca0beca489039074605e41c187c9298e4edc71b894a83f733ec20a40139b76004c82880230fe64104560903902020f548258097079a411c1eb8035001e37742528901095e07ec8268591088a13544b987fd0fea31dc0ec81d7208a40d481b8dc902e24b2460041fba07204046098b0f25e240ea009cdbb07aa0f3482384a51202111c522400f80263d54007842f0ae6412407680e1053d004e0078573209203b422884491f1e4132007c44f001e12cc82780131efa3d52009c00f095e412c2b99049002641340b1c45f0fed004e0b1903d001e12cc82781f5208a07cc81a82fb207207bc979844f0b2205ec12c8f04801f113c0ea824f20721d1c7aa8013208a07c40f681f5206a4bcc827858d001e07ec82684f50b16057c3b0881d0ab614ba0fdc7471eaa15cc4789048801f003c22785732092058c81e81d501c205ec826845f04fa0bf481d8aff2081004e227824f0e8e3d5400790390ae641240b1903d00da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40f210ac02503f63d5425f904b098641240c894bb0e6a1fc499e84c5209e12b4229844f09f240f430089c503f63d540098ddf1bba00140218041208e40ec99b821f15da0be418b821489f307ec7aa8013001e3a2451c82f90453362c81c41fb845217742c581fb0bd641020fdc1fb0ae108a60fd90510aea13e482481fb20a208a481e85df138e17ae27c904920a607ec8288025207201c4007854501de412c22784b1087613141e4904f082e16349eb880109aa4d24123c057259908a627c904903f64144007825f0b1608a432a82468b1707ec82885758216271a27cc1fb20a2414c3a389c683f7414c0fd9049081f11844cd8023011107ee20790411582113c81c80e5206a076403584b10022413423481fb1de232a4823843111ea4f6c9eb84f909fa162c81e41fba072039481a844f081e41045608011209a11a44f4844f01ca40d481c840f20822b04008904d08d210c46549046802312c40ec817b087213dc0fd8011110507ee0bd843903f515ce23085f71f8e10aa207d039197a414c81c800f0e8e1514824840f2095151625f8cae83f7076427b81fa89fb12c42188bdc89f312c49ad8089208e008421883c304be177420b433ba09240f427c903b0676414a27cc2b900de113c25680e30026003c82984bf098a412c827809707921bdc14f8e47174a1fd49ed85df267a1cac9eb9051082a359427982f9209a387c7268f5486770ae425f904b098a413c37b8097089e12b45538f5500820a7c0cb4275a0a612fc82584c5209e1bdc1e48097042201bc22784ad0026003c125821f044e40ec81f82b7050a15145d293db0f3219543ca93d704ea105420b86351aca13f427c84ff1d7640d419d885a8a8b256c0f381e9160508ae609822a8a831304124803704bd107613183dba072410c17c830d060e0c3c1819035128e41120bec2b91e6a004c007940b282a28e471b817d05f205c212bc2b91e6a17742fc904b04ae41441a3c5f120a509de81a81e512e1080627f8c3e802f076c00b41658be65042097c3cd12ad03960098960819307749c44017874a0832009c013209212c481c9053025e113c00b8201207a004c8248165206a01ac064810f003e0764424827727b63d540bd93d70839005e2278165206a36241a3854105f20f6c82280e5209e1514100903d002e40dc0b2903500d60324019898510de40fc10983511e9e3d4c81d935505060e8c9a790408a8b17746e9454187b64114072904f20a604bc26286f90c9215021edc0132092059481a84f7209a080481e806b01920bec829812f27b6502ca0a85410bbe10448288f711c3e0f6c81d454181920804436903c87b74bc47aa434781ca413c01a80970a8908068298017206e04b409580331bbe37741a340e58066039481e8f5f01ca40f41008165206a079c009904909fe005c81b80c9021e113ca008095207e0d449d14201a08a004c824810f02ca40d41008cd90ec252ec9db80e5207a079c27f806b0192113ca008c6b07b508060728d2120790396829812f01ca40e2097c035025d03960729041089e059481a81e70026412427f80c9021e09dca0081791de20bec7aa8573208903960b2903503ce004c82484ff00d60324087801f1e6a03947aa9039040209dca4c817b297610768268c61011108060198095207e0a0400b9037002641240b29035021e0ce41a8904505f63364100838081cb3cd401a905301ca04be04b904b097e536a072c165206a03240f38013209213fc0878f6104ed005e009904902ca40d403580c90126077c072903d0bd641042a08f350bba04bc82784ff09725264a5d8017083904be829812f208a1be401685eb2082009c0078f350aea1d5c077412f8bd64104072903d02ca40d417d812e8bd7414c072903d02ca40d40ef809300264124064810f005a003c2278575195e3d5481c81790962410c5348d05209e0be417d8d8d208915d68298165206a077c0498013209201ac06484ad097e1314a4c904b209e52ec2ba4541a0a6059481a81df0126004c824806b0192410479a85eb293252ec2a084bf098a412c8278575879213fc37b84148a83004c8248165206a003c82990410a82039481e82fb208a48dc82784ff005a009c0778f3503be0324049806b0bd652643e7803514521b842ba8549157917ae0b2903501ca40f42a082fb208a414c0099049004e00b400784ad097203bc6db904e8a83004c82484b1208204bc8228f3520a6059481a81df0126004c82480c9021e500427f83839ba2413a097cf3520a6039481e8165206a077c0498013209201ac0648027005a003c2f594a5174a150409793a501b613fc81f904f0f1603bc3ab86e107060e9481c45eb802612c482440e58ca600cc07289b504b903960729051070b17cc829412f82ca40d4049806b067a340c81c40e5a08a004c82484b102ca004c0c6861101ca113c81a81df0126412403580c9021e003c5d2894b01b64b7c6908cd9209e131471f8d1d070a40fc19c93a281cb325c07286050cf604ba009c165206a36243e4903d006a059481a85eb05f64114064881d0bba004c4698f5505f2410c4eb9041075e113c4c2903f1ea640dc049886f1e4a084c217903b13264b8a4ebc8d31eaa004c40e85dd019200d479a905309864b8c217897b1e49234e469881d004e00b40078423199a03ba469c035003e) (ReplayFast.packedGroup 6 0x3417c8007207a039481a800500ca4cdc81d8f5d1b9500360fd8065021a001c81e800501ca40d4032800d208a003c81f8f5d19b5003e0069045000e40f4072903503f63d5481c817900ca03c40098227019a40dc4a2803b008240ec14a823e801b0194003903d01ca40d40fd8f55207205e400280d901aa03c42c1905300f61cac00694f6800f410c072903503f63d5481c817900ca03c4003903b008200141609045057241041d782bd207e004c1698297065a0be44a2903703a64dfa003c0050582411415c9041075e0af4649400583f600140868064800b003c00280d701ca40d403280f103f63d5481c90530966001c0bc904f207a410c6c694572089003e00280d701ca40d403280f103f63d5417c8007207a40e40bc9378800f12c482484b3209e414c3018540800b039481a81fb1eaa3d8407290351b12003c003903d02a6039481a806501e207ec7aa8069273200140208d0520760be499b415380ca004c04a8093207e40dc11380cda6fe254c7a7400781ca40d40fd8f551ec2039481a806501e207ec7aa80cd0746001c39887792072076448a85570419001e03280f103f63d5403d81530006001a066c00f01ca40d40668d89000d054e0728d892069001e0a9904101ca40d403280f101c607ec7aa80690fea4f6c9cc85010e5650540038a3904a610bc20885dd08564122066c0e5206a019407881fb1eaa025404980cd207e40dc4d0937882a7003c072903500ca03c40fd8f55207207649bc904305f20ebc0a98095012621120a9c0e5206a019481c81d901e2038c0fd8f5500d21fd49cc872b008628e40a99047087a413475f9048801f039481a806501e207ec7aa904503ca40e40bc800f28ae40f2007c16503f63d540078041266e40ea007c16501ca40d482281e503f63d54034806501e205f4009800f04524e620bec16501ca40d4822817d207a0bec475417d9ec605960b2817d2079080610f8aec82fb07ec1ed8f5482cb039481a904503ca019407881fb1ee63d520a9c45119e901960328165209201dc072903503ca077c0f39045206e413c04d8de720a501961008165209201940a9903d057207ec7aa8f3502fa411c0218449032e25ec04b89c082fb08ac81f809d04020594824807700ca054c81e82b903f63d5479a8069001e0f340be93db012e412c25d80ee849f10bc3fb417d82ca41240be92e302ca31c2115c20102ca41240328153207a0ae40fd8f551e6a01a404a898527b61774a058215208e0f340be943b20a505f60fd8f5500ca054c81e940b042a411c0b29049085e115c0be4215808611244e242018966413c0328153207a0ae479a81fb1eaa03941008277208a05948248077095e414c825809f1bcd08064e581652092472c82381fb1eaa035c0b2904900ca054c81e84af0892412c12b8e6282cb102c0328153207a0ae40fd8f551e6a003c19d843d0962414c38885dd02ca40fc04e80ef00e640d4100888100d21fd49ed819719ba1caca0a800714720564128420183ca0854822416582a640f40fd8f5500ca0ae42588f35087a1c442ee905308160cec0098165208a080410a90351c0e026c81b81e3297e413a10ac1e7070508060a9903d042e025425881fb1eaa10f403282b91e6a01a4009800f0fea4f6c66e872b282a28e41288159187d05960a9903d042e025425881fb1eaa019415c8f3500d2004c00789c327b65054151825082a701941618153138e41420a9c38502a64124032800f04be09d4a0841538bee08aa032c1fb1eaa410410a905102a6019481e85f708390196820815300ee003c0328a0727710196821844f2082054c03b8065042a41440fd8f5500d2003c81f8095057a430499e816501de12b42608ba5209e0c24a0e903482cb0d1c487415382a64124032800f049e412c0b2903f013a4ee4a39903d053e01cc81a81fb1eaa362443182c104010596824806503f63d54127904b03221fc499e82d902ca40f415e8fff04b2218c17c85ef206905960a9821520a2003c0b29052849f093c16c42a385f20bec42c429f801e52449dc424f82a6003c04f9473207a4124258844f00ca07ec7aa806920a603bc0148073206a096481f864f05021b841c4824f2089096625881fb1eaa113c0349043075e41144b982fb18d650547ff420193fe41120a9c065209207ec7aa8ddf1bba414c16a82d9097e412c0c894bb0e6a3d5c020903b0546086c821406585b20b5427c903d0bba0854828800f0aea0804824807700ca40fc04a82bd04b2413c260815301dd096622c904708ba413421781fb1eaa0a7c6b74065842a414422c807703f6004c00782952772019420f8c1325b908062ba84f9207a177412c9053209e08042b88966840312c4217844f0506085482881fb1eaa004c00785b7047240ec2e78295208e40fc1e1809513fe411497f93d7040210522bac2150bba4144318825920a615c64ff951b0c9508e61098041138a08e43c0873289f317742ba421583f63d5410a85dd0ae213e22bac1fb083a3d522b8c215004a003c2ef9053055e412210ac2150ae2243212ac255008237022b8d043042a52dc0fd8f5500ea40f40398f97206a1844009800f208a348c0f2822928ad13e620e903c842b414c01281fb1eaa003c077844f08a612b426184bf2092412c0c887f129764cf439a82151d1a010481d939309f2)) (q (ReplayFast.packedGroup 6 0x13dc8eb416185f21074187846521d6475c088817709ee058241ec41d08b647422d8c3f301364fb40968a58883b0c3c232845b085e0154473807103b24cdc17c841d29464eb42ee83190bf620f40d88761276e52ec3bb85b1254219240d981bf215e0a74a1545b18bba027425885b11266106c1e784f714b226ec953483da26244a425888d9083313dc20c441d82de402c232933727261a9417c830f00aa2c042e8841d259916c62588b7a883b0a0c08382b10dae0d9435f8337213e39f488843198d4a116c02a8f9915e6181412186430b62101a187c465161e4cdc18c8b71005a00d4091841d00aa239c10f807102f64a0c7a48ea1107a4e4c1878641140510765b8811f021e2c3c18c81d9266e0be4232845b085e087c02a815d276e1ddc5b592a1235e16446ba87f9036642bc083841d07ee09125b5c10f03b20be40ae876129760ba402a821f0962097c2ee841b09ee3d245b54b7180aa2dc49664b7b883639a427b92a496e3015410f807101ba2c0a5b5c123063b22a41224319a66e2dac18c918b293a45fa18cc05511ce01c418c883b023a0c5c18e8f1f01ba08025b5d33700aa239c038836d16d620ec08e8317063a0374071906104012dae99b805511ce087c0388e5122fe3a845189393061e0c0c2d580dd0f3e0802587ce8700aa239c10f8071266e4b3406e939316060ba409181f723b52c0e9f6824495e72bcc580c055067d2bce7cc845b27b92b4618693369407540c2d58a0295831ab442f936510460a1431c46ef8d161bba55ec05b04892ae655c81df03b207948d04ab99572075c0f0914695733e2489a40a38146400a151c2a306b92ab63138f98954f12fc2424a819d32394a53ec09d25a928de0498a3694eb11842154a73887a363a534cd7b1b3118de247863694c34ab4959950c9013202476995be945f52fc1944a27aa822cea512ca2514c228bc2878a2694c314442938c9a944b2894642851b192101ee01f80fb02fe01ea52bc095056e4f6a52acaad26cd06860f784bd03424caa524c6730cfa181a456c4a7115a128a51cc643095528862a68b009427284c0774a1f897e50d2509c0b5057b1b7415e4a078c4e540a485c09905552086410890b15e604e46244a038f3e21ba35bcc550d6d27fe0318b6a8f4f040416687a70419271e61089c7142527ee24984af033127764ee9205027604e462349dd94ca277409f8a2093d318743d649dfa1d634ac8a849d78ab62a7a047c1fd011d273e33e82e90d6d272e35f8336938f271c565813d139d271e09f81391465270e88591bf02e645d24e0c2c1057e481a4dac23127f9264e339866b132526860938f58932719e433f8f80930b19f4339860706261bf24bfc68f0d1232724bdca7f1b2d134626884cd1a7d1fe60eb87f8926712e449940118206004246cc17b11b10c9e21d832681fb03f451c48eb8d9623aa08cc5b7023106962db81a492e7114c4ef4971896237822a2c09f0a891d9e9d0876692cf03cc79c4961807a44ea4adc17717cd255e2798d82929706d46b848d38062234a2dac6a90b6917e638185f8928f07ac9ab464f8d9219b433a864b0c16130c327494580e233ca0abc43102ad24561b18c44921f040468148f583c229f2475c6d117d516fe36585be91a700744fd45b58d1216d2286c2f50a19220e3fb84a690df017c98b47f981ea1fe2436c63f07ee128a431c36f10890c260ac830890b716dc31648538d3a214ca2e48598c524f82424c5ab28661812422c2e32469208e9a186ac903f04c4a87481d8c863b62407c62529c91fc68e3918102f240423e7c78527de1f268aa848a8f2b16cc140478b9aa6149c53a42f58f16145c17a478b8f16146c2938d148f17291c2878a488f0305640c347718d061c24972476daa92399a3a3d1b722b605e47ee474380920fac388cec9015516f611a882f26364c742de46f7a9563bd234bc1f50df25012338c4b11091194e0ec82088c9306046ba4635827204f456845f98d4215dc32386fa8bdf0fdc68444fb8d2e203c40f84fa8b071c141dc45758aea160c5c345eb80c2545c20245cb81420a1c5f443d987b24b8a2c5c033006e25fc77d84048b074e9c2ba83e316f115d65b893a68ae339142e04557896238ea2a0c8230a8204ec09f8a1e8a83298409c8c428a571c2c97245218d421bfa280c1811aea4dcc66944f9896e4c0a256c1cf00b2073223ec05f00b60742227c63921960d0220fc11f0355107602c80be830f04e40c392f920d50fee53f8d9a87b70f6c309861b16f10f6e5bd861f17750e1602a808887073b8c2eb43478b56189c1fd433b86d20732184c6b1030e1c9c43342fba68a195a15ec4ab094e0f3ca6d42a3a7c60d5214fc68d17390a5e09d813d15710a562e582950a4e14ac6a5400f801e425483e828521150a562e58d7d0b9614846a8425184a22a04532850b14e509de0f792ae84eb07bc994425985ca312a12bcf9b1fcd09461288c0314b9094628f93808457294c52a851f14ad08a6338867f0645089e3858367077107ee1b3835f0351067634f817d9e360c8a0b2c0750401054e3218a0281cb052446f40d7893e565a06ad139036e4162066c367077501960298e22802712cc07c84930a9206743b8876d0e861cf423e80090155003e007922d051247ba007c28b050e479a006c1031c2d001e02e8786800b) (q (ReplayFast.packedGroup 6 0x244441f880904d623ba0cbc07700e211b42388611234e24241fb85c911f105563868917110e1a3c453885f02aa4c6c00d802911f22424122953311ba17ec2e441558e1a245c34788a710be4c6c17c842f00ee01d40398071004e006c44088f90c0222340a58333027a443c85e910d21fe3dfc87b95150962055402781050572065a443c68f114e217c98d8886914f01dc03886ad0d5e1844aab489f8e160d9c1df434b827a0d2a41fc41b00ea01cc1728387065120f60bc81731b49205609c931e8ec31d643958d548ebf12c420a46498c32192220dc41b122e1c346a194648923124478b441b88361be635483368c931a2c411460187ee17222fec2df0c3a4c7c9a684ef11f117ee1b480bb0c860ad22f0c3690c8254422e4c55911ed155e2ad88b48837106c2ab889e8b630774104455788361534453441d916a156c47c441ba98a532220cc53328c90ede30e83818d1e208a1a9c5a1132d049673281251ed607ac49a433f8d020d4c7d541938ad215940c98af6867319f433986790cfe1cfc30543279f620c9c81343359e622b7ca8d43178b5e087c2ea430f892620fa151c1d30dba12aa14ed341166109661db942a84a3427c0df91c48487090c30e8f8684873de45bf4201850a41e20f2c405080218fca8140cb879a116c06541b180260e120cdc499009210c41e184fd25460fb20b0ca8109f9054612c82a32651036e1b0835481ab1a344bf40ad895e124c26a94690159033e14a8250805b015412285ab1d8d004e9c98013043e00b42f985fb1d8d00b606785730059033e99b80552726087c5568244805b4e4c009821f0bfa3b1a009c05511ce087c038846708b600b4012933727261a942d8831d04020794067933700aa4b349c986a508ce00b401288e700e2087c2d8845b063a0804087819f02c2036c19f83230b923e6420c841d2552451489c917b20b245f406a81d70025036e233802d004a0154966939302c2033c99b86a511ce01c410f85b108b605bc18e8201021e177407880e301c20be40cf8465085e52740a880db061e07dc09685850dc2513c0cd81b120aa42dc8a59135228201bc25881bb1c7506c632a9057053a45ac89b90bb22c206fc2ab419ba17e451c8c2918920c6060420d415188ce20f206dd49d021e239c18781f7025a2ae418b40cf80aa4e4c10f81b108ce0154966939308b611940168071043e009499b85b10d4a0c74121815111ce080408782f9033e1814340841d025a036c19192a903361804067419b82a207648a781e72351033e2328055259a4aa42cb846710f6067c0e585dd02de116c21780cf0caa05dc92d925f1cfe49820bbc29512a1033e0cd80cf04dd036e217846508ce00b40b79337033e0154038821f004a16c49c986a511ce116c18e820101b6090c302841d0d0204b40a8810f0bba0be4a4e8ab90c02195419a40cf82ee033a19ad251249e05dc880431d8cea509c3024243a66e01549c986a5004a239c10f8071040207963cf81b18b56091206dc07100aa087c233802d004a4cdc2d892cd27261a9407188e706da418410080db0f3e16ac40a40db80e2015410f88e708ce116c0168025259a038c9c993370d4a16c41b6906107a61784a6d8201021e1194078819f02de10bc19a80db025a513a067c31d09ee05ec06740db80d6177417c802511ce29640fb88a90f2a090c19c82830c92036c04881b11cfa243c88441b183ca476427b8177019f033c87340db83ca001406d907702ef05dc18e40db83ca05cc0d8831d0ebe424c06d83808c9301ac3249073212242b404b890e8c9307940358649237a43948e782bb008a27ea324c09100d6243c73e9102866b119c02a92cd2726239c99b86a500e2087c01680250b62038c1b6906107a6079417c819f08ca116c2588601083a12248e990b1066a44aa300c4af0962448c856929f239e06fc32494750361178699b805506da4e4c3528467005a0094038821f0b6211940b7819f02a20c8c58085d120160ac436b8365139516c61748b0288372ae403784b10b62106c9eb8f45227a430c8c388f522c5106e3bb841b020635d4103916f074a46222d8c15d063a1d84a5d8f45247e4a548d888f52259106e8a19141020a295a20cc5b111d606ba18ec41902b90c66287851f173d0c5e32a91370caa45c485d914320ae45b40da8012861f087c7cc8244853b01ac037916a82c3015496680e3266e1a94473821f00e2453418b9061040204a418e40e7963e0b245b6402d80aa087c1228319266e087c12f85fb0bba18040b7883d085e116c1878161083612c402a88e700e20fdc01694a30b6239b4863919522e644fc73481050fd64fbc073905d053a31f2073c04503764c42016c3f3043e0c6412f85dd02de20f4217845b061e058420d84b10df2026c04c80e7281e00b4863919522e6459489f905d1cd204140228287037617843f5402d80aa00b499b821f04be239c18b84e103ed1be61f98319266e087c12f85fb02de20f422d816108360154473807127da1be48a681290186296237cc25f0bf61774258806f085e39448ca917322ca16c404b8e69020a0adc89f93d727b607548cd81e1098a161437c918a8633087c18c483d843e107418cc25d043e0c6412f441d943e0fdc580441ba3262b4493d4161a66e087c12f841d08ca10bc2ee883d096205843b094bb0836) (ReplayFast.packedGroup 6 0x11ce12d8a2e845316ac35186c90d0a009430894f526fa157c1fa825b110208fc01c812904520ecc19b4325940616ac2ee80290d461844011805b047a018c02a85d30daa1b7437e864725ee4d4c2398a030b6e4b8c19292392112066c91d460d98622cc202fc05b00be074a18bc5f911b905560aa8a0312ee184418b415594061a142d5802502aa0d1c01486c90c2226041f988812a0618fc36e84e125a604b40e68adc8b6b14e42be80e11299157e2d5945d079a567a28ec70b25810c963118b0d16fa09ac5a84029940618440148977166a299c4fb8527027a16d43068231062f17bc30c8b950ab22e22014c25714062dc4014864117da4cbc367831709c222a218bca0305ca2dc45bd94f5046216545a986f70abd00a6014825784ae2e3428d89ec84af143c29389ee80531a945b88a0316f64f740318685004a0fcc39186110a3a1aa412b833700522c3ca7a865d0f9a122422b80c3060e5172014d3dd07e6018c2d586a50d0a2fb411f83170052517432784e10bfd095e0128b7b14064f741f98b7100c618443528b0f0b561a1419286011092142439088810f3e04a412b89ed0a1e27ba424c6a516e2280c5bd93dd00c6009419286010c222c3c50193dd14060fcc352851d0c222e7c36688490f992e7e0128a030b561a9434288810f3e04a45c8c8df13f727b42a689f0864b00949ee83f300c61c8c2d586a50d0a184418b802906420c9432789fa96ff156c54b4b7b8c460c225b8ca030d4a14743088b7096ef048c4164b71aa061b544c0859d109321242cd4add95ba2e042ae8a9482ab280c30895030c7e188c0aa451d8a3a152a52cc03714b11ade32086b6966b186459a49f78c3227da533c6191729296601a8023265e19045b6454b8c32152c5db49778c463e4a18cc31914cd1476501851d0a6b53d42d440138026175a28eca030c2216ac5b886410ba614741fa889a8a3b1aa429a851d0c22280c5b8864116021f342d5919f047a3154352868505f2009401c8881021e1e7c094812d12ee0cdc1d1857b14b247548d9912f232e40b40da93589093472c42443ad875a34325b8cb71140618fc44dc62311352dc650186112a0616ac2e980630d4a08fc9978b7096e72e6c2ad8aa496e30c5cacf4b6d804a18443008b6b909a174a4bbc57b04ae25dc9404b1f998e144c6644b0f88b606c4a2e4b039ace144c6a94af78cfa2bda580c3851952176a57bcc050ba92bce351935312da265a536c6a3072e15e437f497f92fe29b46a6454b8a96154c6ac4aed8aba34d2568c01f018129a65348d86895b12b40609024957b35b45c84ab9905a39ac2394aad8a9a15645c14a81ab022cba53ec0e1189d1d9e04287668027004c2374a67971a144c5c84a59a5a62f944bb40d385ca034a522c3cd2a8d05f6172918d01a705f40694a3d8c12181c2608cee94330ab455e82b0942716142cd478b8f16143c28d8a66940718744a849fb83e2009a4e7d3bf098a1dba4e5c4c501dd237646e874c932f1c0c17283932a5a0ca42bc8f1b02d60d74019944e92ff146c2878a5e92a32e4c2a68baa926b51845da49339e360ca248ec25b18b1221e2628886922f047419247298ace144c39449159726156c54e488582a64e2c0318884922305cc899490f86d211b21a5c527069524360ac8d4e92131c2c06648ff85ca07cc0f780d306511e06a7683288a2b07fc28a878091f343a437e48099012124c2479098901349d424c909c87330e341cc880891ef300499485791fed23d60668d5b077d23be994902491d341ac09894a0837b0b941c995a11e3606f23dbc36f040a1edc422429b86d20a6a471cf1b0399006e00d8a7c90df006c43748dd8036284a35bc01b0d6d236600d89ce8707006c1c1458b8036162a45ac01b1ac1001e00d8006914f006c576488d80363672443c01b2611220600d8a58909b006c771484b803641c241fc01b19e1202600d8cb08faf006c48a478780361e1a391c01b14311b8e00d86e28e1b006cadc460180364fb22fec01b2771172600d8ec28aaf006c6f340ef803603ba01cc01b00710fa61f48a4488db02ec0e7441d903a046220dc1fd02721c8a20ccfc9218d0ece32192e686f71ee491a43798c86547a184cb730a9a2dda14dc64301760aca0d6c12726c5065e31788da82ab0554688854d1a1d05562a785591a2d03a64268b8481bf18c42ea4077985a143c6154075885a1f5c5c240738c7e12aa038c351035900a612d884a804f28f40b5401b911a23e447f802900e601c4013801b0a22052c5f2402980521064386406787860faa015c51b061100a6a62888d299200a420d807500e60ebc033841d005619aca5c406781be00a416a94650cca1a1c339841b07660ebc385891701d2086c9e6829b12120d5448888e30bfa23ba015c41b01d2037c62f8d33043500a647189170e1a01dc038802b003600a40aa819700ce11bc47c8601048a101c2fd855680cf05543868917032e106c07480670d0a190432e946480cf0554386891711d2065c48486111102106c1b2828300ea01cc31686a5107e23bc23691f50cfa019c48e87050775019e03a807708360e8c03392b72b4a31a41bc837b1b5911b6352883f11de106c1c6891d0d1217f44884197803600a4474823f11ba065c28488f90ab223dc23689090c3a469a236c63f07ee53d42ec890d0cde)))) (q (q (ReplayFast.packedGroup 6 0x934530813300561a1408d868f0d56217c98d83690c821d345cd95131675093608d868f0d56217c98d88668267131c08d868f0d56217ca3c931b0266093447485a88267046c34786ab10be4c6c3778b5e805700ac2f281330541179608d802b0d1e1aac42f931b0f2209c6544855b165500ae01589f5005604ce08d868f0d56217c98d8b932a262cca015c72702361a3c355885f28f24c6c50a802b02660694138402b8d1e1aac42f93651d9e20bc9ff88bf10ba1ebc98d85950aea183c2f2842f005528be14082b29457504c2e081d2942b27d44f1860f13d90936075827082671a3c355885f26ca4c6c474824d166500ae01581328e4f046c34786ab10be20bc393936516ce168c9ff824d0c6e2d724e4d31b138a27244f2cd3913d9271685a9513152909c613889272a262c44a0f8b54924f2c14a0f8b2484e3279413889e090cf2d7c4f39513164d218e50b855914291e4630789ed216a2a5231ac63513cd1c9e5b3836b117d1bbe2a98c292a2628fa307d2ad10ba1a3c16e84e48bcb013c76785a30d1e0b7483582330c1e37b41e381150e36137c2a184d288271794283424d989a168c9b781f984620f7c31e418b8fd20d72015c159255a21743d7886310ce1c9c432872510521a3c2d28a2b08262e1437786490bce0b2c036824d0f3252240fc87910056062ca05803f1389179649384f08827169420985e4945716946a2413390be4c6c42e9531026641aa508c16d14ee502247fc39111fd0e661c483988b1700bc2c54845885e21123a7c1030e9d0afe08182be8ce303ec338407183da01c24d0c70314d9034e2d680d2862b0c544d047458da21b3c3a282b294071b44028805303a50676195819c93ef01a49cc49d980d23492375c7070dd5055e07c815690a7189442945cb8586172a2c5c0210b15275e15c8e36923f040463b400d83ba0032422c45314211d3e2588de2857f07748bb421d857e08720c1c1830e9d04ce02587af05ba37b4099463d853618f468d45d58c7e17523c5c78b0a1e149c51a478b9466146c66344818172018425540d581aa1aa43c58a252a1612023e6c3e707ca294a272c5a3269a139438f471382ea4662357cc870aa22b1230cc8650e4a2e12067c5090b3a033a2d3c2c9290515b61b993348a97156c563453586ee211226ec38911f111f662f811f20490bfe36786810f3e4ae208dc0290c32046c5a4802902362dec50194f50ad904ce09982fe8237046c30e847c85ff1ebc0ac923505fe084c16082530f0a1c4c2d384dd0e3d11f63548b931e5211cc4fa42a194be156c4ec411b96f6046c29a854b02372dec4eb94f50b561f3434780290c221aa4199825705421abc43487d908fa08c44c0919f05a627bc5958b111a6227b448f811b248e05fc2328ff893df15644f58473165111f67ad956508f9275e5338b3508e627da4bbc1f507410a86a7a8367113e0a84a8183471e7e074c812811f02950a86628805f05423cf249dcadf077124ae6988b108f9b1f34533861913ad1f365bd87cd29ea2b7248fcb11085a2d7a3e6c61d1229144e3e6851f0a263212470c67f0ce61cfc52448ddaa4229a2453c1a70071226e581851f2ab1212648f892a867319ac19c464f9a8234d42a78d56862f0c5c645447788ee193a3e6ca2b0a4e3222327caed15d50dbe675836f198911de2ad855915c1089e19982268103020421d84472039029e23b826b014e421a323c93b080116d60a480048a5b321c2a78c7e88fb29ec595427184d609c2239c68f05ba04f429393d0864341ac53881731dad0c66296852314bd0c5e2a68ca084534b6437d415586d24f320a8c57701dd034e1fa937c8053280c0148155062e034c4bb86850d921a8c0a88229054e1c0c9e6836915b90a9e320868507ee1d341538a3881a70c5c0a8802901a60e4c1cb838d02aa1a8c3648a030d0a1aa401285ab0bf20c6419094f508e50c8630885ab0c82174c01280ef0d0a157c18983d31c6a536c78143198d461b24012932f047e1c8c10f833714850c5e2a58a030a6a280c30883170c8216ac2e981510052034c0aa86a30d921a14012889b0abe0fd4189816511021e7c096833b15cd0c5e2a5815502a208fc10f802514062fb4426932f00521a8c30885352b3d054601481550c22008c031805502a225dc2a5870308de37342cd41518052034c1cb802502aa0e34501823d0c22018c2d5937d0b5217e407782d300aa016c08640d382aa00a435186c914061a1435480250c22034c4bb81510452190462a88d904be0c84973833684532fb4997823f09c208920a8c97700521a8c308802300c601542a58ff71b9a11ba069c15500521a8c3648a030d0a1aa401285ab04521c0c2fc8a6d004e05443238319062e0c9419b831f01a611ce3718adc864b20fc1b283ba86332fb499784e11101054601482290e0629b450185ab02aa1844010801f047a018c13d85d326fa054436e847d15b908a650185ab02aa00a435186c90d0a1aa40128611063214e419282290c8e174c23983370b6a315432788a9114e1bde09483228c9f280c012861111b2226a2dac23f180a096c19044738c2216ac01286470ba61a8c3648685139e4efc3b7847318aa0d942c1864f16da236447891f511c216d2327c6851c6a0c0c2af447397da08fc60284728c8f1a8c36a86410dfe2fb4997823f0e46) (q (ReplayFast.packedGroup 6 0x73a05bc0b7287d04660d392ea805718741e38a4d00560d2c32193bd06ce1c141cc83b30cd60e5405d94a1204a047c6008118872b1c141c483952b5e221c37e434b878e00ac1a58af08a3f074c289c11f10590d2e1a5802b07120e3c1e38a4d06ce0b541f0c0b3157621c21a5c3c706ce1aa4576802a82330e6413a86fe80570f1c526811900550b8e41684aa849b118c9c54119a94202ec812811f105a4e2a015c119078e03ac1d1834b05c60f8441c8ac100560932171c6a90a3e1e4c2898e0305c64e121a5c3c701d62cdc65991a7141a2fec1a58be287c31d142a98ad117fd0e6633694bc834b04747a64119878e29340d283e1078e1aa408c8afb0aee15e423e80b30732089a0d2c3c7149a06941f0c0bb0c860a3457d41a587c20f1c38583670d520694571c333074126b64d68c4891df00dca67481fa62a207c1a147458e8a3172256c4ad11de4ca2560d43110be20bc45f85a326ca2f24ad28639046633e241cd43110be20bc41c8b370b4622fc3448ac09593186460447cd8c322f323a2d1a718290fa63e683e88e2b1c0c67041bba59a280c0cf805500421d1402980571c22240c365827f1d1e3a7401186cf095612247518de5092a1c5472b81bb15c609ac564431d8cda0c72192c0dd06490cfe9ae833e9607119c58748158daa2052539c4b114e5271e0d989c691b30b9c46c4af18d520d9c3828af095eb11f4152851c95e30ccc1df4aed8e0a2f5a575c2dd05be2cf251ac55914692b9699c83ba95c318cc7864ad1a34e3122177c2ef28352b1e1b1935292670b944998356815b03e40564a7f866e4a0a53dd335167523be568847c895b0d9c25646e98dd252fc18f447d88fa23ba2d3d2fd105a074a2c1c38d0b0515565938b05164a169c59d41338266155253bc62713011e9e15d83a50f4d29b60f780ee8f031e04a224a69a75a34a2533c92f16bd298613d83af06a9286e31f8a1a94bf11bc1844a5da6b629721cbc39701dd297636e819f0955294e0cf816f0561253629c894c949b2ab451f4a4987ea012a2aacbf70aaa2fba523cb550a9a2d5a38bc1350e2d28fe5c08a358a9e2e3a26cc4d909ae2bd2519d1b522b205e47ec43c7878e28962a8855b171d28861648b08943722942ec4a17804202f250ac0dd010d0c8e3518323297e1bfa4fed06521a200124fccf310dfd27ce0b98f9e93df01047ab48a587a6229228fcb1f0a1e147c66849eba0be3e32446d11b231605cc8e44791911a1e447c643e9948e0fa452647878f0e129a4f2c9e506ee0dd465a49e598c60dcc63749dfaa56111421c928a938b3f044e291c093b748c48fb8289214127264e4843b088e4a2a4e4c9c92525204e8538499251d131e2638d5d0aa22bc21b8c37110260dcc1ba8c6493ab05ec8ba49d18b72066a4e4c431251d1b0e38386c2938b10dc8e1497ba91e36422b1d00f238a05e48bf43fb94fe0fec4bd85631b09249e7c082aa8147028c8ba460f8d9e030c830860e92031b243658909285a13223aec1d703b21d749a8877c8e2744c4389902e91d310f48e8488d93be05fc0bc90c690e724049a4911e880b00d42024867a39a407c0bc918e902b07d42cd47919a563ea238dc71b1fb91c9e90f85df24f91c6e21e92148ddf10f48f946aba48a490c21b8ff88c1f12ac24345f58bea0f62193c03f007a0012040c081064d17963d184310f7d080e10194ee8a4f13fc93e451b9b924d7ca9a451795be3cc47fb44e3968205645c644df8c4a4f82263c55b1441080e939820287430efc1dc94b1074110b65f0854d17bd0f1e54c854d15290a86417936527fe21cc26941538bf64fc49c581530442027403183cf111a1f5ca8c424d97aa154c5ec422ba8263f720fcc5a3269a07e445f407780ee148c28b8c3a826f18645e541338aa615645f84115a826397c15a40d583de4e5a025c63f2a023422015c3772669006600c8bc70055006601586a9144a1a3c08d86ad10be4c6c015801909d641ac415401993da0064015811b01aa149c28d8bf30d1e1ab443487d910be4c6c025882a81ab00ac2938b5e809741ac0c0842c80330354015811b026620ac34786ad10be4c6c16e934b20d608c400c88930c82279435489d113aa281c271820f13b5006634786ad10be4c6c835934b009621743d782dd1bda4d942d18ecf269a08cc08a855b1c2a04dc2ae8551078e1c6c00c84df0fce145c1f5413381aa00ac08d851b0a4e1a3c61d8ae505ba205206ac02b1056046c01581330d1e1ab442f931b20d606cc16e953110ba1ebc6f68115049a1a1411583690c820352126c4eb14bd045602586ad10be4d942d18ecf269a08cc70a8115078e333c669422b8456285c28f8a1a84571a3c356885f26361aa483588e9045613ac2aa8a5c81ab1d3495880d4826700ac293851b171900ae0158b4b005627e40158b3702361a3c355885f2636544c5cb802b80562d042a68b42805704cc015811b0d1e1aac42f89c913c504ce015811b0d1e1aac42f931b138a09c2015c02b023604cc12682a1098d16a6234845d08c63fe4922936b2485131e08d868f0d5621943928b8513c10a86320836914c21a1434786ab10be4c6c4fe874d13e615544f588e913c509364f3813385420934099802b02361a3c35588650e4a217ca3c931b098e29845958b3b124e1c0ca1789ee898f544c5c28b108543) (ReplayFast.packedGroup 6 0x5840cf80830216304484b91f126b6499c72984990e761f840e785c108d2117c93792690786233a0e7c02d02c2038477e86831386293c0b5803305d21f6c094825f03ee49c20b0c02d033e425c04191f101164b3402b805324ce442c0c0926b28aa117c937926907863bba041c02d02de020c099c6552481048e4ea926a81070e14016819f0106048c2308b6524d6425c933871d24d1048e362869f1649020e978926e805b020c091805503620e1496680e3026600b20abd299030205ec88d8a01231504ce314869d26b6116c2f194c2805b015496680e101ba0e14722862903621a7401686bf08d61b5c3848421080620e4194832c805b0e1431481b10d3a117c30585b30059048e0b081cf26b6081409182fd026619548f541338b7219549264123840a048c195808302c218440e7935b004a17740cf8e4508be0dec0298a3128da052450095171cd600cc08f87d722ae0fe499182ab0266055a1bdc37b20f647dc8fc90f1093213f474c834886f716e418e8f1b0396100a102c1230656020c0b08611039e4d6c4c0837b1c8a2d9c1028bb486f7020c0b08611039e4d6c4c08611081a27245bc4123839e293c0918b4b02c24d6c18e85b9010618444c08b33168e0b745c98ba11ac60dea18ed18302e64452091c1cf149e020c0b0861126b61aec012869d0bba067c2b885c100a651b422f83390246182c2d988b5023e44943f482ab02ae11fc3db835b0775048e3088053063a1a74341873f024639aa23fc93913b648cc4e89084839f058430880830d3a1afc36b819f0e0e1c242018c1d039e047c55c85c082c3020c2ee819f02c218a435e8b350b82022c598810b061a0a5c1cf818112f642940d491fa873f001488081a921e10a5e912818121f1058604185dd033e429c8fe829724aa0a2c0d49227053a0584949845f08190a7694c8b2502f60c348c54161833e429c9ad8161251d0a5e0cf90a7010651b4085888d2236022c96681bf1c8a007ca5f929b1e3616340e5829715d106a610987cf2579020e0d4935b0d7a020c045808901c6008c21389c90611020e0d4935b0d6a1af4041819f0a660ea436e836906ce0cb447992cd01ba0a74a8b8e6b14021c8c019839e853b067c0e58f1b053a06c423f429d8bb60a72479c36706d21b740cf805500a6176c0e58f1b053b0a745a543298e460ca238bc4fd0c260fb22a0d0f902e645720d4c083033e06a451888f2835306a434f8083033e1c5c2a086be8e2f020c0d480e3033e1c5c98c86b916ca245c3158a6107530ea40e94a6186d2167412089df053b0a74102836a93bf47e483d91f70e3a47ea48bc19f0b8223ce48b8b308e2f1a7c38b8a750d7d1c5e0cf85418dae30741d4c1cf023e39aa0d4c083033e06a4a36832d0e1203320d4cb311ed6072a041c1a90e0e067c2a086bd0d6a4d6c29985c10116022456880e10042007c4e4825f02d6020c19482e50752418c548408381160384044801f02d6038c2e0832d064a020a2a0cead035107ee8fd818121e106a6201832b02921c5c201832b0292277c5a8802104c2015402b8709033e1af4527888d169606a41b283bb05fa117ca3f81fb21f2001488a91170bbe27420fdc5411d62224a0d4c1490806277c5a880550656293c5a586bd0042098402b80230e12067c04188f30bae34242ed867d0dba0eeca5882790bfa29840d4848520c62a82041c05500ae008c010819f01c2038c08580830776109c36e835f03f62c0413f90631162055a5a8c7090656067c96680dd01c2042c0b883bb16621b741b281fb0d7a4d6c8318b5116d609025a8c38311622d2e878817322a5277e384832b033e00cc00f92cd0112042c1dd86dd06ca0d7c11f827f0e2e1af49ad8a4f08be176c0ab88f3916207fc14e4157a3ca47e483d915323ee23cc49c81568e2f293c59840678fc24a344ef929100ce0f0c38b4b3da532060488d4b35811602242e080e1003e05c4598cb3102e605ec88c4b31a17e06048c44b25a53206140c0817b2032446c739918a96072c0c9ee497b8d7a49440c091ba91bb18948cf43fb87f600ac4bd88dd1b012c7e31f9452962f1c2c7744b0f82361ab2586c499258e13f2578c5f126bd21fe257848f10ad0d3e1a792ec89734ea49ca84ff097221fc4834225936e08924bdc8dd12f5293e0b69409003e03849664a099412293a471c8e307b12bb658982c916c11ede58b8b13160e2c2c3db8b08880b007c2024aa195422a3454c8a87152648245454ad1885610a407190d48d871a7c3614ac1a1363d9421b909892bf443c7bf84372219245e78d81ca828b257c0a28723122d1bee6e4935f0df52aee3e7948a955f485425c921a941b00a495a49e7a21a10c488749e18c4a1b02485c2c91631238e260859a915b278416489e6910f0db4061426f93fa10c413747578d061d5a37bc6f70d010d2e1a5938a8eaf1b24380818e8a271d5c28946638d3e1c1c36045a58b4a198a2c1c3670b0504fe5fe813f155d21c6a938d068cd70d942c143238cd62782173c03305ce0c8a41cc98d11c51e56013930502d506761728387033a54ba3c9d41b09111d1636a86dd077d0e2e1b3838b077118361c988f88267183411a81328cd708d44f1417d8d460e4c0be4513a72e22b21fcc7952746316205cc0b907f228e21ccc09d12150e560158018869702ec1b494a10a26))) (q (ReplayFast.packedGroup 6 0x24b436886790cea19b433b864108120fdc1fa81151eee078c15a8085299a133a0f1c6cb27461e24036809d091a035c05a829901861f2c3ce84af020a0ae4267899b0aae1efc3f683c909f2078c6fc41578cea3464368811f0c82055c1599075084a035c72f80c3010a0db41398f2082af19042e784ab016a19d468c8157259a0f520abc11f27d2190433a8d1902ae02d414182eb0b9e128c977847508fe4f4c966879d1eee1e3c3ad847b0ff61e2419e84b1134911fea6881b1099d0bae2e784a305d613221eac75d0f05055e32085cf01da055c01a94db0945055e32085cf193e047c368815708fe4fa41ea83bb03ea166c57343d58b9e4fa40d7892d094611d41ea8ae701c21b24365848d0b0e16742cd8e4d03e6316c3fd879d0eb645e42f2878308f612c448f8b5888ff173c32084aa86871b2ca7e932a823f52841b4846d023e02ec32082e2831b0dcc05d818d0fa64c6ca3c93152a120d0a0c6d483058611b42fd818d136911ae94385272301102634285d90d9e1a02201c13d08110fe6a7a91e287a70f1424a84f9195602aa1a9c68b06a61852198c6a9005200ac1984083810610ec2298fc4876b00740188400873f21349be437b898a166a19cc241224e3aa202fc05f047d0ca6a8b81d2864f04b4a0d84e0863b008c18e86c90d96133ca16942528460bac061431d8d921b2ca09808701c64ce430743118d522924526430586ce1a1436487050e950ba69809314853b1a744f042978b56189434e93372b3d08f6195858284371a1476c420585ca29a449940e98b7a03a20ffc6410d0a4b9a0f2c6a50b56034c9be83fd2b3e36d40f241fb8baa29320fbc11b2b49048e21e8122839f242c5b341a98bf226840774161803a28520abc23d047600e209ac32d0d3e0cda091c32700f9020e4748fca80cf420c0fb85f306060ce2008c19f010605840338123026a073c0ab846928aa0224070801f03f605cc008816b20b50046091819f010605840338135039e055c2348089003e5154070816b002100b615c948a8023020c0338123026a073c0cf816102ae515407080e308d2022400f802303f605cc0d4803b002200b418e8b4b230a0ed424c8132835311a42b9816b084e15045a585dd035107ee091819f010605840338135039e055c23480890076008c00f945501c6038400882c3005a00148789115051612647298133222e15cc21385dd073e05ac2a04133886204ca0abc2f9166207ec18682970572522c3c2941527de1e940ab90a5030200120e7c13502460584041819f00aa4bc49668b3101c2038c188860f039e19a433d8026839f04d409192f1033e015496680e30c1e05840418b3106220c14070816b006639d434085c722bd04d6091801102c2020c016819f0b82014c2348461026a277c19b814b0066047c5f6915f2a5e0d942e6828114a504d609185c108d2019c0b082f9033e04d415c948b0f0a50549f787a502ae2804962415782020a2c24581fd059904d6091846108d210bc008806702c2020c016819f026a055c0ff8499039d07fe946922102f60c348c141cf808e344c3a08133100a1d3c9464157839e4b1209ad22325220c340bd918482671cec3f093d7078613f41f685dd10b5048e033865502ae004403382c3040a29340cf8a5d05d20eea008c06726b632a423380110caa2cf2008c0111952119c033816105f2067c09182b90caa47f455d90a68247020c654846726b6019c32a829d244d00460cf8057259a038c30780dd1952116c233935b00ce058404181b116ee004432a922680230ae432a92931e3a4a64008918b060a0c4408e83d310dd019e099806700ae4b34085812280cf04cc09a946d021605bc04592cd0436020c0b08b31061a0a5c0fd821300da00ec016819f03fe2cf42308067000a445c38e911880cf060485280910932019c39d834883ff18440ff952884374a340c0911483ff00a40ff848d0906428a0ffc5b9177a34245c541358266048e0919251030228048804133833e4d6c09a842f08d2117c099816f0362423c9269255249e483c08184b10bbe2c3427e81ff181e1faa099c13508be11a49ad808302c2067c09991fd20f647ac8fc91f728da12645a590f106920c3439d91df27ae177c27e413585fa170404580892202038400f817302d645a2099c45f08d210bc9ad808302c2067c0818135005204cc102c083005a0cda09ad28f252649548538813009e0f0ca368091223622340df8349061a1d0c39b9227026a4e3a099c46926b600b40cf81330bde297419482e9077651b4102821a85d31b542554205a6b600b40cf82a3040a0ba2194d25528da446c15189dc8267040c22f8469085e4d6c016819f02664a3c9499255214e204c1e1946d186e446c09e81390e8504ce9ad802d033e04cc36a86dd077651b40e9832913ba0012194c02d05d212645c542e9805a44540df8aa2826711a49ad8083005a067c2ed8132843700b40cf90a1040b16e45de41cf861a4202099c1cf0266423c6fa8df30435073e9268f151e26086a0b0c083005a0cca099c5b90932351a091d25102f645a2041c19f212e048c9ad92670092126404189c322160d2439d93d70fc204cc045808901c238ca099c42f08d2117c937926907861c5a041c5c100a611a4966926f021604ca016c02d0106048e091926b030228048854083805a) (q (ReplayFast.packedGroup 6 0x3ae40bd802722b5001e8db80e100f2133c111915b03b2001c90c85910012485400b87310e6a1de440287490366070c90b81e720fe127c56e41e7837e160a0e1c4af03cd002627b8670800f46dc111915b03b201e42678069000603c48e592150962070c084920d0012502c52b9207045a0f0404b8093242e46ac095800687830f04207d2110d2e487a1e0c079236e472c90a81c30212483425884cf00d2247c39580168447000c09394be81fb000c06e828305160a1c8ee92070446018c386827e80e3000c33e86730cfe3adc1418287067e481a00bcfdd001315cc7064003a43e01c490c80091fba46dc0c285731c1a03f483f8071243200247ee91b7030a1644084920d000603c439887792552005c9084349895e485a07ed1b700123f7401e80712432000c2b984f50e5a4fbc07e92130936121a07ec0091fba01c490c803d0ae613d439693ef01c2126460383490b05002600492150216483432a921f081e4872004c10720fe01c490c800301fa484c24d84b1236e041c83f8071243215cc070874f10021ffc9eb93ef069243dc1e08009082a13dc29343c1820e41fc24391b681fb46dc083907f01e21264024874f10021ffc9eb87e127de35fc4be80ab22b643dc0d98f6c80e3000c038921501fa41fc1e084c92426487c03784b1093213e4954921089f346dc085920d0122247c39b86550ae248720a3c053028d13269ad83c181fa01c490a8003236e070e83f8fdd096215cc07883c1019620040e192130b1e135424dc48d0926122e8199216890f03c407083490b0602aa0e1c1c31bf903f60018573020e04247ee920d019603f43959395000601c408380cb07ea484c8db8109241a3f7490a84b100de15cc32a921f243a118c23f92111ba217740c88f11242d11fe1b683a5123e03444b443f5820e3f7490a84b101e2038c73885dd0c9a487a065d1b709923f72038c00301c63adc75c80cb243a01c483f810900f7195490640719d723adc07180032396484c24c8071241a042c7ee807b243e0fd485986f50ca10fd69098499000615cc0788eb71d7217fc4dd9217095e13541a8c58725d101ee8db88010ffe502c9f7807b07e901c60018eb91d6e038c03880cb88ba17d46e44003a436000c2c691b680e3195490e4003a436000c90a807120fe46dc048806f096615cc07880e3019600343fe84868197487c259857308fe3f74085920d05760adc9089207091620043ff93d728ce4fbc06592170792124c6bc84f909fe46ac8ad8351128d032e078849b1a26477411092f705020a0c1a880cb015d126e2468499154e0f3c909448b8ae603c4071848789aa12342498487242d11fe259857301e20f04400849b09a90f0603c857301c2502c245417189aa1234a1a40718006485490d8071243e485c0838fdd243615cc1e0817124250f062598043091e31ca0b8d217079246dc0ee8109241a01bc259857301e205c49038a5727ae195420a921d09e64864231830882e3485c0838fdd02e252a47ee89ef23b905c6071872b272a31d40c84071896615cc07880710e561cd49ca880502e213541e083d7891a2a9c90f41718ae6487c25980f109aa123450e81071fba038c0708eb71d7210540ca84ff0bba456c5148bcf090a1a0401a86a302e101c60718487020e3f7424f83d68007486c001807125de485a065c1b7235501ee03c857301c201ec4b34071896615cc07081e710021ffca05946727de01c49068109021641fc8db8fdd09260d2423f896680f726343a340718ae60aec15b9211240e01ec83f8071242625840658fdc80e3375c6038549036601c48d5407b8ae6041c7ee91b701fa01ec3a38dc521ed0f5e10a921283cf15cc07884d50926123c83f9213021217549064003a436079c83f810702123f7490680030caa0f5c90f921d242e04bc43f921280073f7403491b7096615cc07887fd000628dc2ed8746800701a440087fd28160034001807c87af195490f87f32439079e90d84b30ae603c404883d722b601ac0f387f50ffa135424684930bcb120c90b43d787ae46da2f1ca370bb73c6c8d545d58caa487c097921c87af024490d84b30ae60f5c006806900023f74085920d0baa485c056828305160a1c8ee92f7240d17560348fdd0fee398c22f84610b2e293c90e887b005226f21ebc57301e2038c39587fd09aa12642499213242e3afc3fb921908b63f7401e83d68ae7038c21785732432111421c921319d248522e6c06b22b5160e20f90f68ae7038c2b985cd243a111c2c145cd8ae610bc578921e8b073afc9094573885e1c6c90a84311952484a2b8cd1325e247722a0c5cf1b4d107e0d981b7083e46aa293c98d22b5133e7ee91b701c211ea264c74702fe530487b448b92ce11ee3a3817f08f511fe3a3847b931a43da227d1ab084b3c6c8ad43f5869243da1ead1b71fba1d1c0bf871921ed0d167178e2d0dbd0b8605d82e08683184c074433da65e2fb4270430184d60d0422787c50cb221f437241d183a2099c1a242eb8d7a496a159c17f1c4d09ce12082d323dd08ee34e853a83c72a54595813913d9055e08f83c6822b114463940858cea047c320808501a6467c2e983f7022a4fa4a09879d0caa1d4a08ac6d1022a0c049cf4115822a536c25f84ce822b030c3b3949d0e4102163658157010a08ec14040858d96055c9d1811f035e) (ReplayFast.packedGroup 6 0x485c2478219029b504c83f41458206161c003922b0e621cd43bc88050412215c0d9848d15b903f607992130b0e001c26080fd22b605147ee812b242e1fdc299845d14ca3cc4014921c828b117c6ed412ba4564f1443f40fd898246dc081800d21ee484c0268001122206d49dd80ee81e7003487b9213243213b400389ec80f701ec90e4049800e10bc22d8fdd01fe03f405740178b260aa2006c14910e2161c00381b3002e41fc02c81c7236e46ac0eb80492426040c1048777281648ac0068fdc8093005c83f91b7038e46ac0eb81b310e2161c003810304121ddca05804901e63f7438d8e0c81e7012490a84b1236e21c42c380070366040c00081c3243210e40954049800201244d88fdc8093005c83f91b7038e46ac0eb88710b0e001c0d9810304121ddca0580491c1902be246849f06921352024c3cd002e41fc8db81c72356075c4388587000e06cc08182090ef207242178453243a338c4ff846d015d005e43881b30b0e028400b921300923f748db803d085e051438d86d5079a220c671403d81e6001c4b3803d0e62486c3bc85b0828b16742cd91cb0e3501268db8871002e484c0248001038648640d98587000e165c0329215087212c4095c1071076456a083c1d90ca613dc083877280cb116c6df4017802e012607a91b6802f06cc43885870002012490c812b00ca339490a842f0962005a095c1b3000e37f47ee4049800204ac8ad8049029a46ac4388587000e112c4b387310ef21fe48db40498256456c0d98145242a10cc24c8049000e0004090814d90763f720a2d1b70256456c02481b310e2161c0038145091a02ac39e87790412076c6e29210828b46dc04d8049036621c42c3800700020514055873d0ef208240ee81db243648440a3c557243d04ae02481b302561fbc39e8d7f015648542468145892a1792095c1b310e2161c00387790ca646da090c96701e637ea083d3952752105400a815e807b040c003803d12ce1cb49f780ab264e123424540fd95ae2002078c4c103de15f2068cfdd000e2b5a065d21f0b0243a2057c731000e00048ee8965000502b612c84a4800f001c8db4009850602b2003c001000e3f74004915b02e628c487b400d80024b32004cf1b000e3f74000800921ee06040069218808f0004006cdf126b6484c8d590f7036a52fc90d800d085e117c55781030b1a005c0cf907e801b00040454009800e3f74000883a800f01e4065817f21ee1d1c0038009029206cc07691ab2436047407d882d2426010ca8b8e4920fe455c25583d3090a485a004c07908f5001e03c8f1b0e8d000e16a920c8003037407080030ce646dc000907f020e3f7400481b3000e05fc1ea90f700b20512003c00120fe041c7ee806902124834003921b236e07742c684b3000615cc07880e1008e481c00682831c1a1e9c395873124221de41a7820d23560b1c51b404780d207742598a5728163832006c00120fe041c7ee806902124834003921b236e07742c684b3000619f4339867f01e23adc116827f067e0d348d5921101260e947d240098002002483f4001800e486c8db858d096615cc078809101a213543ff87fd10064fbc3bc80fd057e02ac0008047007a00348ee8fdd02de483416280ae81fb03f487b91b701c2107a068c49901a2484a07ec007243646dc2c684b30ae603c402281bf002e484c0688cfd01550346071848d092650d490b4071a92a394a00bc49919fa301a004c007243612cc00180f1020e04247ee920d236e01a4004831524220e9415d82bf0bc61dca004c007243646dc2c6810701e2456c3a386530eee502c00b4007800603c48db8223000e484c0688fdd099e48ac398877900e203f483f91b7025646ac0da90f70006048400482648257002400180e1197103f600491b7000603840db8cb92355034600491b70006041c83f80d1036e06fc8d590f70256051a068d21f2552041c83f80072426301c39e8779021648340048003236e088c33e867301e2038475b8eb9242203441d28ad3040e009c374915b02b22b0a004c0072426000c8db82230ae603c40d98009235603f40858107241a41fc8ab80490932301c991873d0ef2487c34b921101a20e9415d896b0416337c43585910962486422f921481fb06cc0039213000646dc11180f11fba133c91587310ef201c61a88208801306cc0039213000646dc111867d0ce619fc0788eb700123f742678069245637f4a05907f02120fd405880b3241a0cfc2419207242e12bc52b40098366001c9098003236e088c33e867301e2038475b8eb90216041c906907f0092126460380710e7a1de490f869724220e9415d820b0996009c2e68198800f46dc2b980f1000e3f74085810700ae483483f80092432472c232921500de12c407e814d038643dc0e5804500e202a439b847f081d070e23285c0829b46dc0038fdd00ae041c83f8009243203f42328573152103f60d981b7037e46ac0a690f68013001c7ee810720fe46dc07081e70012001c7ee810720fe000c8db82231aea1dec40280fd03860f341e79215242e124c3a740fd801246dc00182231aea1dd49f78591000e3f74083907f021648340788e61015603f424983cf242d088e0ed81d924220c548ad41c3820e41fc00186730cfe037475b8eb9008e01148ee90f702422512004d1b7000619f433980e11d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x483490f91dd0aae38a490887dd1c761c3c9038211053209ea01ec0010caa516490640158012485c04b800d21ee001c8e59213009a0f1408184af091e0054217845f08ba3f7490e812b245653a42c3872b0b72031c8ee80f10caa46ac906881b0226075c2b789f713b209b4903401589824b8c01180012396484c184808708923f72004c00d21ee46dc004801520fd002600492ef242900268db800d21ee001c03d91ab0126075c0da808d007a002402b809f000203bc0fa921113820aec9068299142e09ea01ec00d21ee46dc03d91ab036a075c049800900ae014401e809f000e00049c581cd06c6023407781f524224da44e0408d896201bc081858f19a901ee02b8001013e29b4004c051007a484c21884b1236e040c246800d21ee001c90d800903ba163410484d5036a20048d593d7028a25c202bc051007a484c21884b1236e040c246800d21ee001c25e921b001207742c6820909aa06cc0da87fd235612e4a76915a80a3269c8db8103001a43dc003921b03ba16344d48009807a484c00480070eee502c9158fdd00a2058c90a40518ee60144003803d24261ddca05922b1fba4f5c90d91b7001200344b881450972011e023915a80a300f4909842f08621fdc90a403d801a43dc01e805720fd00f6a1b84bf243d0026046907f00120144050803d2426127c22d8f0a807b02a4050808d20fe0024028807b243600f48d59219001a43dc0038001017e127c90984450b1213b405585310d5203cc07c81768157003487b8113000e205c9b880f919a50286046907f0012014403d921b2432003487b8001242a13cc05080bf091a127c9098971254625f2050c07b2436486490a84f30012003487b803d2356044c046907f000e06cc0af9213093e048c5ba8467243a287c393860914dd002603d921b08ea002203dc00d21ee00f48d58113011a41fc90c80a1093e484c03d8fdd01fe03e40c1407b8142023483f849f2426123490c800d21ee01ec90a897d0fc220040e1407b8142023483f80ab0176003487b9219093e484c276804d088a123401e91ab0226001c03d91dd0242334c56c875508c21f9c90e85b907e1048600690f701f306d48db407b8142023483f80ab017600049f489a300f502ae006808d20fe028424f9213000243dc01e91ab0226123405580a9017902ae00690f7243213b40268445000e014402d8fdd23ba48ac39687df26e20fc431d8142814312f46af80a12426023483f8001017e02a60d991b7001a43dc90c803d2356044c0eb8500814300f4046907f001a00049d5833b1d6900f604f8001007a486c25e8a6c807b486423a800d21ee001c2c48a25236e077408182090eee4edc40c895b22b607ac091803d013e000407740099fba03fc004408d801a43dc02bc015236d011600690f7002b06fc0014009a432485c00690f71fba00fc00384510b1212cc03e872b0e621cd49ca8807100a1354246803d002a002201ec589242e003487b80070976485427984eb0a5d005690c85891fba11442598007001a43dc01f807d0e6a20140b84009a426255c24192148007001c0e3800300c600247ee8015241a24fc14181e6802b00240e3808d05060054217871b079a09e4971401580123f740e3800d21ee01140038121091a124c90b83cf1416486c0cc91b68013071c0018063001a43dc01e811122b6044c8d581eb008a000442a921d010e10bc23291b72432164432a921f241a151490b800905a9000e00091dd002a0a0c1458002802b03e400690f7008a02a439d93d7015648740e380a100ae00f408991ab013600540038001010e10bc232845b236e486490a85911cc212c420b81db03ba1c9c9088557243502ae05081c700023972050c1b7039202367ee800d21ee00f4088915b022646ac0e380a1000e2144217871b079a10a49718f6b0d4a09e4753812506d2074a01ec007038e00f490c808d024602ac7ee88510506072403181d5241a079e14394a7240d075600082d483930a0c00082d5036d02ae0e38001136202340e383cf07ae485401e921901f2003487b804501561d0440281c38e9e46da091c439049e4852046c03d2432071c07c800d21ee01140038001242e124c055873b0ea205040918fdd038610bc04641c3838e001c00690f7008a486490b849302463f7407c80ab0e822014257800109aa142c93189b12429048e2288120807b03e400690f7008a001c0e48fdd007a485c56a9326807b07247ee81c701f2003487b80450142001c0e192150e36048c395872d018e4dc40a091b7001a43dc0e38199007a486c2c382770a9a252c8d541c9a6b6071e00690f7008a001c9098c070e761d440e384ef0281071e00690f70222044c22741c388ae1fda0dbcfdd23ba001c412920c8333003487b81bf0b1a00f20afc9570de6334a0a2c4ff084903ce00080f3136203cc1e681452a8e487a0a2cfdd01fe003487b803f000e10bc22c845700fa48743988779028a009400082af243d05162c3859701fb003487b800703e607bc8ad91b7235606d432940f38b0e003487b8007242603cc07e81d5028a3f7491580ff0e621de40af84b3243607bc8db91ab036a08220afc0071fba48ac39a88050b0e04ac90b8cfb10ad05160768001087d03f6909800d21ee13bc8db80f3001a43dc9098587000e03f490d84b303ba05147ee845f0fee) (q (ReplayFast.packedGroup 6 0x3dac0d64207907e1d120f9c18300f500960a48025111644420f3ce1b1c3a1b7a0f0c461081907766a1863f01a1076e0e9814883af1fdc25241d582b2021a0e9c19f075101364e6804d158a04f455841ad86be4bac0d6835883a3067c63382b48393457ca3141c78276278a0e1c3dd10e107063518ff6837f0c745e941bd95f2156c6a941b78aee166a0dac79113f5066e229844713e63e0a0ccd1491f8605d48714103966e046c45f40d381a623ba01ec5ab0c4a203c01e85d70206162c12e418586561c820c1c1e3027604f4544412f912610bc1f283e707d22b6c09c8c3280cf1b8c03385f3025d05ee2998e5882ef2a7c2ad8b9482e32c0c5034163885e0f6a095c70b0255057e52c88ee829b16cc48e41478b5623720a2c1ed069d050e3428a1a82831b7417f412f8d46265a095c0e1064904963128980802f189400b403d8c4a0a5c069803d265d0216366808482470d8c60f88a72b05048602087610059044e195866a82231c0434d860c820f1bbc7e941038d3a18942af85d681fb0fcc9ee40f9846a168c13594410f6220cc31c40f39a5e24ca078c44922410346a098ca90955032e5078bd1027a2ff2063d3c909e102fe31a8ab4815f1a8c1b081bc81571c1445d40a98a6621c2033c9a12a6a1d942bb83930dc5005e2fc869b1b2a236c34186c90b5633dc00b81e500ce26042af92fd06062292033cbed265e138497180672b3d005e67b85ab0bf21a6c6ca88db0e061afc34186c911ba190429e8ebf0abe0c1c033951b07a226ec00b84a6814305cc7d0409f85ca1e02049c5ad0bb102363939288810f2c8c5838235168d01f65138bbe80f70c8c4fa406b8c860b82034cadf13f10196a258a1080af27742da4051888e3e0a026c13b02723062024cc7d075101161b480bb03a20a6a01ec6410a7a39ec42980630e5d003e1b98a0c801b1164998400b85a60904007803d001a011402491a700160b245934049808a003401e800f0f5a2c12022c00d15020dac02282c9008f15345884045808a0034007803d165a469c5894045801e00f43468822801b0b4c0e7800d066e46e2006c00d039e0b4c19b89f5030206140bd90ff1ff228048b3400d839e00f4169800d0c5a0cdc924400d839e003c01e86b110d21f64006836b07560b4c2ee83372492491c319846308ba11a492192451ff2066c258908d0b5205fc0bc90ff0f8e459a006c1cf0482003201ec00f1e5200a430e8015968e27d42398b92801f039c1209127001b0b4c005c33723d100260f08c6a800f009404c809d219e003c498400385aa1d12000d1b7008a41fc005800100d208aa000c0030b1a040c0049217096e077404b800d21ee001c00081c119a9000601e9213001600048ad8047002a291490f40158016011483f9215002a504c38d40158012485c1e4940b27ae040c00690f7000e1d7c00a8a511fb9011e001858d0206077400690f7000e1ddc02882088003000c2c6810303ba001c0008047241a487c02493b70eee288a024c00d21ee044401e92130016000c0038048808f011c90f4049920e291490a4047801a43dc088803d2426000c2c6810303ba001c32a82c7243a08340978777242a4edc483403d8016011483f80030b1a002490b8007025608aa005c0030b1a040c0049217096e003487b8007085e011c90a800b242601341e2848f025613547ee880108be1f846b592188017011c90a842f008a41fc001858d03ba003487b800108ae116c90c8fdd0016012401e4047885e011483f80030b1a040c0ee8009242e001c00083c900ae484c023921909e61d7c3f793d70ef2200403d8d7480af002490b83c90006163408184b7000e123c09584d51fba200400a93d70ebd011e217804520fe000c2c6810303ba001c000846501a21ddc400807b041100f60d98eb4802b000c00684f3028a13fc0239218801700fc27a940d0e91000e0049217095e000c90d8015243e00f490881db0006486490d8009242e025c00690f70002002c7ee803f01f613d403e873113821de400d859101f9002e00690f72436487c000803d2422040c00580871382006c0f791ab036a044c0f9915b03b6000c90c80070b221404083921300ca4852005c0032432486c0049217001a43dc035800b00de456c90a8065242613b42478056810f486c90f84c5007a48440019219001a43dc000804520fe026404381b514da46aa043c1db0012485c04b87f50ee6001c6ba407d80d24e4427a407b836602bc75a40578012485c1e2800d21ee013400383eb0fc609a40a08051836606d4a7691aa807b486c000804520fe02640a34015a43210bc2228439242636fc90a4003a4360054001803d008a053438d403da4360c24001c03d0006003487b803d242601342178009242e005490a83c9096a001c2c38103091e04ac26a8fdd100211a49eb87e10e2e487201ec42f0012485c00a9215079212d40378097001a43dc003800108ca118c7ee921d020600fc03e802501a21cac3b593952752105c39385572422076c48f8c6b240e006c0f781f32356456c08981b50ade34b43de815c8007484c0049217002a485425a80070206000c2348fdd1ce217742bd921f0dea1bc40654003a426485490e8003235607bc01280011396487a001c0250012485c081800d21ee01341e484b500de025c0008113036a000c83f8655007a) (ReplayFast.packedGroup 6 0xe4c11140e786121a94a9c80e705a617dc922843d08623fe45b29242844725b411142699dce2fb40d881650d5509962bb85fc84a30a7436a8e7a82271b8408941ed83da07bca8d421b8d7a080a0e8cf81136e0a02088c1131756081c5d9821b002e27c45d681d102f610bc5d9851b040e086c30d8b63173a1464208811105a605bc1144111965e1c04364815502222a645ab813908364c541b687ab2a36158427d422985d649720e8cbb3040e086c0c0836d072627c45978bb316c62e3c5ab82df1ac607443e9816f074d086e5d9869b23221bac31289f1173a05ec2848b2f04362d0a103cb2f13e2081c0898baa840f2ecc0e1817b085e00f41148207168508a60bd8509173a086e16e869902b22e3c26b8d631022141c2088bac840f0cac1c681808227044c5c741d1955a1d5c1e341138226081c0e88bb2840f05ec30f8207074605bc0bd83e70c3e1e6c54085c2840f30f40748bf48227044c5b18b8f13f62cbc0e1850902f62a04201411396c62e3c5d9811313f62d0c0bd855307ce187c2db8ba91766070c34d817b085e1b2428b837907fe36a40ac8b9c83ff149420140678bf22684033417b9766081c132817b10e22cbc364870303fe0c240aa821b054e08c414f811b0d5a217c98d9441159a1574661421b8e061a143648259149a19f433785ad10da4a5c11441ff8e06190410d417b976605ec103826503fe2cbc4388251015e0062128c29f04a21874356885f28f24c6c4f4823104d22d5c98a8131008a0f1a134cbb30e0600640db8bb315ba0da444a89a10dc509463278d570ab60d2c57e41ff84a22cbc5d781ff16ae0a7c16f811b17561ab442e84e5171d094613480ab0d420b0c128426981560e247b487052b5e1bf4262811b058620fc47f87d5104509965d9817b1761081e5d9817b040e2ec212ed4f51281081e5d9820702f60c24005816f149a53d4128c6491759081e5d98b2f02f62ecc10383c7060a2932103cbb117562a044f4417b965e0c244fd8b8f027a154c5d48e4502f62eb45d5876d150207462ac855b17061d5c54c40a98152070a0c0c7010d361bfc173825f0dd105be4d58b1481eb365443840dd86c65442064c2ef090902de6b187b30ec62044405841280db2fa42e5828923d1014e7a68148800b00140cf836505fa0e143a282b4800b067c03680c9059e05bc1328247259a014c05b90ef221a00142dc849914722e1a05bc9fb149a190c05b8182819301b41b283bf0e8a0744382942304b901b612885dd13f6067c1b282830746471484f80f50302037407080e3059e081c1df9249056a1c1438581b100024a2403682b929ae0b3493f87a114fa03249424181833e427c12392cd24ee014c88881811a164a0c39d845f27ae13f493d425193f6067c14183a304d2471484f826b059e4b3400f8053222205cc1288d0b22fe1cf4a5f8779057e4a12135c26906ca0efc3a281d10e0a28a4944426983b20d9486f864104ca0efc0e8870514520972132c2cf02de091ca3f41d986ca236c38493df27c2070ca72866f0a1207641df83b9059e0db4134826b0d8e05bc8cf89fb126a184c132426b84fa467c1ed426986ca1c24a72893b27c2236c4fd864b0fe109965a48bc317462edc0ac890d0ace1984373425d8caa492a0ecc3650e12539449d917f05060e8c1df91c5059e076412e819f259a427c01d8053222205cc4c3425d86ca1c24a72893b0ac627ea12ccb1f149904ae34a9332803726843b7838d277e273c1af88c9003604ac579424f8176317a116c1310089029e59b8c37157e315c61180a717a108ae36e84a10a3e455a111c2e526a62b1c1ae86d710821482048c09104462c3c048822304560836014820c84570244347868d1291088e42f891326ca3b6a106c2570d610246048820d0aa2156c4ca420d91a2153446540918446024443842058d961a04193835683431a7c10240958c8214f2048c091012a3ab204bc7070b35025638380950a66099204ac92d17b61b2c140892d26a2025c04a8e3d1dba1ce40d08ede81231c1c04b8095012224b49ae8edd0342166a048c22d04560d8c47d80910a9a24f2048c091027a1534106895c8123024404a88991122225c94e87c308f23b52115c70711ca08ac47d8559049e224444e8ee904b1093e09e820d12462554774824e84b30974127c091012a04f4148820d12c508ae383868311ca093c494822b1306153c4ca424f8ab215344c58ee9083a26ba116c8710e16246434181c30a6608b412c8367145609a44948921112204f42a6820d12461564492841d049d09a604b809504ca1b2c496878f0f9654641a142658d0617840c7826512f226744cc89831d9e0f9430f951c84cb025c04a855912ea263c423899084b321c448c825904d208b413583790ab20992135c55b117109a60d7892c84cb156c462425990e224641168937114224a44658139041a2564365855d06f2260a116c22d11f508ae774899d04562662116c8e5038614cc2ad82830e1609644448367145608b42ac889d1dd20976457822b115509662ad82830122025409e8291027a15341068559049e230446a88c50d960d7c58b424f838614cc1b38a2b045a26bc1b3870b1dd2262a116c095125a4d743c7422b8122025476787972349088e4d9854d133d086629b81c2841b1f0494e420b8b6e0826354800a835b))) (q (ReplayFast.packedGroup 6 0x1a143418338825b192c7a841299b7a05e473c4117a24e383a080cdd502020c22089c6830d0a09041998e95224e021c03d802b172611cc5994101a5f631b42248f2a81bb1b2c06e402d8b424d9c52a82fb10ea21dc43c8101005a163c41788310f1a53ec9898805092e4aea087c2c91949039e0ac950d0f7629c2057c373103d029642188772a6e4c1a03bc9eb087601da033cb2b015e236c30885331726044c341870313f6043c5c684db00ce2e5c0be85a316820b7434c85bb103a15d2033c8db11fa17e4341870301ce1b241e3818f00ce2e040528b97066a138cadb410f8a66065a057cb9307462cac588824105a60b2411a91e8808f21c4023857721d9011e02383c706d2225406d89a10dc6006c35480ae81fb0da420283ff105a3cba023c0db041a219439280290036195c07e804702dd03f608783c701fa0d8c10680290e06006c36491a70c322d7c617854d1dd2045a07ec0fd021e083442f931b0052006c3708129262a0b7c096813702f630345fa852309ce1bb40038c0a826f006c014820d01fa043c094812d05be15345fd8137000e2fe209bc20d10be4d94014820f0a864fca096c6190a7e2d7a094c42d0c322d7c2a68cba822f0834014801b159233fa087c20d0052006c087854d0f9a309a087c13716bd03f600d820881ef253c40480e513a503d629d8a7e81cf1a8c06d869b01ce03d42a68c5681eb1a6c07386a301ea153465340f58d36039c07a854d1aed03d616e869b0d422f0453180e70d0e1b842a6817b1b26186c20885a481cf1a6c5cc86a301b7006c00c40d384360202064c203061101b65f4806d04024232062c14913f6060c88940a78d92191a052c6c9019102861b383e0803721c400d83c70d52228c05080a515f615dc41f80ab0dc502961c7822681430f1c4518a4d014202941c4847d15f602cc0a840a58d520f1c00d822681431c141c794b10199006e1e389cf071a4efc43888a31212006c4d0883f149a0d9ca5882d50b9202cca428274813f20fc16785791095026e1b3870511e9020e4318ab7027630ca01cc9fb00720c2203bcf8508a644a2025d34d0b4618da016c6910c26168441388291cce00b42f340498c4a1a7437540398f22020c229843b01423e12003c077149a001c0f286a50092026c35483370d5200e4025409b813654e203bc6a50b56012434283610c8200a4526811f10e21d3403b8b73182e045c1b086cb05ca1a04102944501b6027c09694a902ca12a203bc11f05ca1b2c34286810052050c096944906da4ad45b94049809201dc2d5820d10ca1c9442f931b0052293431f8a47288208c42ec8871014e02940628b8516c503162a6861916bd02960248a4d023e011c05240a7a6364c54098947906ce2c5c62f849f110e207a052c049149a047c58a404980ee01240534085810a0292053cb55152a1544106885f26364c5409c8a5a8093156c2a68a98800f001c05385ab04b2189ca7a807700921b2c172833d1151026e172838706be03ca024c20d10be4c6c118944101361e2c024409ba88232dc2ac8cb48093083442f931b046200a45f682f128c627ec32d9563046251044fd82f7138e2b2c1b38049039a3c6c3c8400780ee083442f931b0b560964118944129ea001c08b82d0800f095c31380290d4a19040b887530b5603f404d80070d0a220435b92d311e200a43a986a9066e27ec38980a50a71029e00383a30df102461c28ca90bb101de43880a701220314313807706da00a453d40c5814e16ac35280290d5207ec062807701ce034cacf83070a764a0a073c091014e031403b836d00524cd441a40c58122029c1b6802929ea4ad441a40a78b2a0244106885d256200a4138811f135a5694a7982c3121205bc2b48aec812302440e085950c7e1a9c14681a9016609c2048c38d0e061b24048827102aa2c1204dcd1914990246014882b0d621864612854d184d01be0488db080b702446d6401381222bfa004c09125fd001e31386a501ea001c014825c800f189ca7a85ab0d0a1a94787801300de053462c800904a229dc5038347233e0fcc36e896d000e18043918881025a1e7c0a09583222203143c980a7187204fa004c5ab0c4e01bc62c81b124f6016c004846e80df189c00994f5090649fc2d5806f08ae174c93b86d5091e0a745c5406f8c4e004c941887b174e2e6428889fa8027016c07385ab04b2189c62c927b0026002631381b1201e1744004927f097e0fe2004c0ff0962189c037842f0bba3d143f793d725be03dc17288d913260c4c04d922f24de00248d640f78c4e3c3c2d586850d4a22a44528f0f05f2043c094812d0f3e45fc8d6911103be05d40ae40e78c4e016ca7a84230842180c0008257085e16dc17c928308ae117c93b900f090a010c93f83c5091e1ac41f688650fca1f9c392933d0e6a275c32b405b8c4e4a22025c6a50b560b943658685148500e6352953905ca4c2c2fb863305a60c2401c805b04d100e63198a4d0c7e1a9c31980e7149a012c1fe85ed06221b2c17286a526161a0412d8039025a1bdc1c88a4d07fa18fc111825b05ca048cac186d710e2144c2cd405b8b6e17dc12d930b0d4a54e417286cb17da4f0ca4d81b102ca08fc4af803b00b62b0407b826b115903de07b9005200e0f0c277849d038a1c441f7426b82fe2712134d3c304d1088e36582e51152) (q (ReplayFast.packedGroup 6 0x1434286db0db2014c02b8db30caa4afc6ea8dd90f1a18cc00985f1297610bc15a806f9b8e3d1427e88ec80af013c341804300a6177400286850db61b6407f80570caa3b2c7668633002617c421782b51d82390c3959395032213f476288d71d79015e027868300a601042ee8685257e1e143ac93ef0e5635542178f79025a18cc02b8215111e3caa029c5dd008636bc7458a730caa3a7c75485f11d55004e02785dd0d0a1a0c319842f0c22010c00280131b723a4475980ff04aa0e0489340138c2217740098daf1d163aac53985f11d3d004e08286850d06449c023807d256a31a415d84b303d2004c6d9804100dd002602780430cce1994303860b0012195434186850486001436c8e91224e011c526861d29ae128c04e84571de50026021804f000a17743428dd51dee3b2c754813701fe4afc023941500fa4ad463484b30011013e02180050d0a1a0c31690df1baa3bdc76580ff05723d44080842f009e40047a080531d52048472182f90e660cbc3d483a3059a0a0c08940538d0a0904a5482831bfe2584a4a830e809f1a0c34290df0c5a3d4407f86db0da61b64770804f042e014c118809917822ef473388370f6a02e417c8c79007e07241a240b98d062ce40028ef7065e0e8ca2083bc8133011c3254053809e001477b86850db61a0c36c8ea9055a08e4893812100160be40154043800a1a1436d86830db2092c021862d21be4eb402780531d520ab48938b1b06a62c62029c0050d0a1b6c36c821f00a5013e34282830482001477b8ea9050a3b82021c09901720264094812d00860474027412d8d0a1a0c217863325f5047634282410bba04742f98f37026e3aa42588047149a010403e848d1d061ca4639411d86121a0c34282410bba199c332860508c63aac7a58041224e047479d850f1d0504769878b2a809f1a1409480430482047404c812d0be6013a096d2fb14bd013e02785dd0d0a199c33286830c0a18cc2178f3b02763cb2094c0990bee180c7a840438132010c05ccdd50be63762021c09900863cdc2f98f3a8087047404c85dd000a1b6c36c80430be64bec184846f01720ad475488d7008235540948f40808704742ee86850cce199434186050c6610bc0968f2d008604ee27e94bb0e6a3552096c0050db61b6405c82b511ae3aac7a180411aaa04a67498190823b001404c8ef70be63be204cc0050caa36e422983090c223be4301847101f61a0c0028333066e14e401483071212026207dc0050caa3b9205cc06311cd027634286831185015e75480051dee1f246ff404f80ae370c0278dae81332e642ad815c80f70cc44bf405394320902017c8ef25c500160178053000a1a1434182fd04863752029c00501321fdc36c807b00a6220a03dc02f000a1a141ff807a81330014985800506121a0c04c8f37088214ec7a34099800a0c243418455088614ec799407b800a0c24341850d0a763c9c2268f4680af010c0208e9a80a7223c251402fa6160016002801d013a00bc04c919d219d001636d83c703a60f1c03d8053000a36bc4fd8e6f00ae05f2002c005078e27ec5268129017203ec08e41298da61a0c0b2411d8d0a254207dc0cf261e1534ac040cf9656153459740b9849a52847408dcf017205e4725405380a627ea03dc6db267e3142029c05300f502e636d8f1b0349014e6de8e790db61b4c36c812902fe07ac0f3811d00a501ee73c86db0da61b646de812902fe26340f34005800a01ec08d8f0c80f701ec0028683066600a474280cf0d060cdc1d78f1d06660be434286db0da61b64186816b131a3b2c00f915f068a0b0497a8ea91baa03ec159407b800a1a0c16186850db61b4c36c947101720ccc014820d10ca1c9403d8149068a537c449407b8d060ccc0148e850db601ec7a681eb019f393c09f89fa80f71a0c19980291d0a1a14526915f0346059c4878ea91c9e04fc03d40b9808e1b6c3698f0d077200a40fa859b0299015e737868306661b6c0bf81411c1e07ac0b38052800b04b409d947113f6033c36d86d305aa015c00283b903e204a202bc14300ae0524341834b1281015e3428683173227ec794813d0db6382c702883d109e4b3412383a900ae02e4710849902a1050e34183330db607ac0b38f4d098d04ee34189fb0db61b4c36c8e851e1a04fc1998e4f03d6059c7a6814913ba0d12096c68313f6033c3428143224e03bc16c813b0666273c0ba90df025905d606786d30d06108caaa837b129904ee34186850cce199436d86d31e1a001473c83b921be36f4094842329aa04ea0a1c68313f61b4c0a181658a12167414a4143819e1b6c077814328d631441e341438d0a1b4c3418ea91d4a437c29c842306f65552067c6830d0a1b4c07080e3021604240678165059e050c0ba89fb224e39bc6d7817d828205fc4c68e0e82eb1a0c34286d9008e2934255817500fa01ec77a885f263605f47948029261e04f4835808682fb1b6c36986d91baa3a140bf8179068a0b5c72741758d063aa474a817180520cca0b2c10b01c227ec34183371cf222dc0bf8129131a23320a6c6db0da60ee40fa814d1e1105763418aa282a31a0c5c5414d8d0a1a0c1fd41438d0a41bc41f824082831a140bf81791c0a072471c41298252390209fc6db0da61b640bc81731baa51b41a2413b8db61b4c36c817f02f2079c38c8e40826f) (ReplayFast.packedGroup 6 0x6c042885f2636011443883670e16046c6cf404591260114835854a810b3bd448d407d800a08ac28e406b8a9a00b202bca4d000a1c2c1b286430082093c0c780bb121e12045ed8245145d014e0158b32808b31048358c8a802300448df402d805a2d8c5c7855910e22e0c002804503860f1c28480570e12014c18482070dc201ac20e942f18a632846ab8d7314f2326416e9525027a056405b906a80d701ac1b3870901320e84042807c8133190c05d80fd0955021600283af27f224041d68815142501f648494b104f2161457d406b86ce1c24774811f12020e841d78279037d014e1e3804500ae014c03e870900d60674195838b10e20d9c3848ee9113e11f42f0808480d72eac00283c7008a015c029807d06561c241c5819d06ce01ac1df8af510e101f60c28a03011101ae120806b00a6011419583c70e120e2c0ce807d113e11f4042c109095901f602b84d1061101ae540804500a60cac74b819d078e1c241c583670142000c0a74057808a0264438405396c600b60168b2e8097186c184402d809600b4141805713f60e8c02285b7046a21c4383807d010a04f40ff82f706121ec4299882700a601ac34f8d95048205bc169861123da13a4a784085805a0d046ac407d808a00b411a89fb1c8a0c240ff8b8e80a7014ca99406b8b6e00b40b480e8805b21c458a802d0612012c1e38baf0c3e01ac2668b82805b011403e80850a661b0c72283c706d2015c016836d06e606845ab402d80fa0214022869f1b2a1844722842f00960be402b802d175902160428045013314cc7568044810b00140228707078e0da402b86e10746021404c818f083a185c1cd8a2b0eb502661848099099a320204cc05713f6039c6a485591a79021602b89fb1942039c6b9407d8b6e012a02bc0571765012e0428b15078e012c08f807c809721c40428c090096193c1e38369008a1c1c0c6804119ad0216438805717662eac0228707078e2e745c78693155a50bc0878b5680af21c4370804b8222011604e808517562ec404c8bb30d12015c0228019041a217c9b2811b017203640258c3481b3011459b40b9976202645d9868900ae011404e8019041a217c9b2882f02360f1c0fc8b368133011404e8bb100ae0064106885f26ca20bc08d83c70dc205ec59b809918a608c42d193ff0c420f7c31e8c34808b2ec40238baf00ae2ec400c820d10c20f1c04e836917661a2402280b9023656941658bab013a0f1c5d8811b17665694161868900ae0064106885d25621b941b694f302a607a4259828310be4d943d6823300964c1c4c48798817333fc6808cbb05ca0292022cbb117661a2402b83c7013a0da400c820d10be4d94a3c931b0236510498a80af046204c467f8d01008a012c673409d80ae05bc5d8804703ee2eca04cc10318a502161e3807f823e293203ecb830ab22e3a03dc02b005201ac52640579762006c5d9811b078e0d9c02b887080e30b0c1b6815280b750c442e92b10d121b940fb89b906fe0df402d406f86ce046c07580578e16367a02ac4cd0611014e3d592b1051e396a027c3e70611010e315869f1b290106002881c807f021456e403b9efe07845b289e68027008c97a4009a7aa1eaa002c0090d0a1b6c36c800500aa090473a822114a5001600281310076004c34189dd00121a0c0cf8c5f066d001600486db03b61b6400286db007e0ad401d86850d06045a01fc19f001100ee023803b0ac201040218c69007e2082021c0130d0605c2020c04100121b6c36c8a2b01a22b72020c041002600fc0a48e2b0d0a01ec020803f029238ac01d8561008e1b4c634859d113501060048469008200fc0a44041800a1b4c36c86db1c3219541a2403f80121b6c0e9403b90e21b4c2cd401380121a1400983090076111c21d8eff159e3c0201dc0130d0a1a0c5704013801203ec786846108d2119c7808f071dfe27ec38e819f1bdd002602180050d0a1a0c02785dd0012004c6dc8ed11d6603fc86087590e5600ec2178f790c663bda01dc0050d0a390c03f8e91007600fc8af814b1c31004e004804f0086014c009800501fe1b6436d86850482286410880210506457c2ee86d30caa015c02083a300de01fc01f814b1c260d147188a730be23892037c72b0e661d643d492bd059a0adc757404180ae1a0c36c80050db61a141208a19042200848af85dd00821cac3ac92bd066e000202bc6850d0610bc3198844808301fc01f814b1199004e00486d9000a1b6c34280530482286410882b10d06013c2ee80431b66195495e8dd51bb21e3431985f1297610bc0374009801252a41108e7500c600ec34282410506013c0218683002601046d08dc30caa394c24c8dd51bb204cc2f88dc68083177432a80411e563af47968a730be23c8a020c5dd042a1cac396939527de13f47298dff1c0217c46fb4013800a36e46f58eeb00e20852004c04f0bba010c00286850cce199436d86830db2014c6dc8e911d66010410980130c16002477b8283056a090c7bc897304721084395861d0b721d645cc8ba71dd6094c02e845701b2101c779848d0a160452009c00500a63a440218eb3042636e402080ff0d06013c2ee86850c2218cc009842f0506390c12a82390e561cb49ca87590efe094c11b92db076e0b742f88b991dda3a0c27e81950d32135c1e585ba80a71a0c021804f0bba)))) (q (q (ReplayFast.packedGroup 6 0x15e00d806f167500ae00c801b0746015c01b8905168a00ac5dc40578032006c1d18aa511662a2c015c11b00b5003e1ca806b008e015c0158a351a76018c6608d37001e2b7403d8b5e80c7011c69d8689041a2184015836105ca029469b405da62a2a3202bc02b0c86017405d80572942243c0d382e280af0e54106885f0056017402b94792636029c523405d8056190c1ca820d10be00a401685510a9a0a845774057872a00a4106885f166e00ac32182a08057082c015820d10ba4ac442f9365105e00a417c801b0746015c02e85a3117e289c3448c95260e1b9426981e9043a1c7c2a3802c80bb2c7402bc057041600ac106802910be16f400d8b3a80af082c015820d10ba4ac4a79856104162bec4384051815e4c8436b85610b3214242b6404985f227941b7401783860c2436e86cf00fa28ac00b403d87c60c2201dc871006f01fc02b40318a9a2e62013c5330385007632180a0802f1c1c2cd842f003a005c0408dbb2a2e00f44fd401d885e52fc01a80b0802f1af421780d31b76545c5c840059d5a14cc1848005002e034c00b8005004e3ab404b85770af214cc00e8dc91b76376c01b80232a2e00c401d403d8f22066c22984471f8500ee11f8125061206d44fd857503360662018cead012e14cc6dd95170af215dc6ed8067002f025c2bb85791d5a14cc0b08caf1d5a14cca09801d00621af497881e1002e0224036802104f5005e75680310d7a3ab42999413000a0c2400e80890b82279c00f8017120500c675685332826001401380970aee0c24284801d11b60e1401e80310112170400f8023007612140e5826f120621cc554403d9d5a14cc20640318062111c21890af24060a2c114403181e2012421d90ab05164802002cead0a6600c4a098004806300c40138ead0a6633b497e80178076072a002cead004e14cc1ff8031076a025c97e94bf19da15dc2bc801d0d361b2438380ef000a0b4c086805d01b2005c34d88f9028a073436e806715ed001675680270a660ffc0188ced0d361c1c62f803d047a137402e800480633ab404b8533004e4bf4a5f8ced23964d6c03440279d5a14cc6d580970aee15e40778027016600c4115828c806302cc25282a32a2e4b62013c02700623ab435e80970aee14cc184801d00c6014457880c480a309040a4810703e64f3a018cead0292025c2bb85330612018c02891cb006101460a4802f00a1018e9ad8089015a008ca6d40278c7e018c0138ead012e472c0a4853306120774018c02f00ed009e75680972396052429985c5004e024401840638c7e3ab404b853306120074039853d285637240694049a3fe0a2c854403b8d3607b447b896f035500be0c188c6803b3ab400e8533070a14cc01d851b0bf233a404a801d0a6600ec28d85f9005d00ee00e86c90d36044c2998309005a1c1c04e804906d20524069803b0b9e01dc2a681e280931b2400e8707013a1a6c089853306124f340314017802e0122031c0d300770ffc03184050c861e1a013c69b0d920cd44d08026803b00ec00e80e3021201e432182bd01d101e6756853300760074084810b01c6038403c851b19d21fdc9718ddb028e00d4a8b89530a660c240d580830d7a03da041c02d00a2224c097861f10ce27f405a40799d5a14cc184803b003a042c07086c90e0e034c1ff92fd105a05540b58069807200c618486bd279e0394463401d807600740e182d8803b00ec00e8707036d0076299830900d20074018816125c601e420080d280f303fc16c40698d3603bc04f947080cf1af45c8403b8e0e01a4155803b0b3615e4132403b8a0600ec034810c807701a4155869b0d921c1c01d80b7022d00ee29980890046038c03480d1090a0c2420685c1195203844a9801f035609bc2708079005a1a6c36486dd0c82043c05a80ab2b420cb4375803b00ce202409e808281a3190c068406780ce2d7a078d2590876495a05ac54f13a5014605a845300a102d60788f8c816336ec06940699d5a14cc184941307321a6c36487070162052407d80b501fe1c542cd857700d2055c37581a902c604440da40698e0e1af403481a9072e0602034c69b00d2047207dc3991d5a02c429994130e0e1c542cd857701f601741ff92fd0c8231ec0b586bd023b03944fd40fb8612034c6ed830901a6146c364869b01f6047406289850209031635e80c4823b0524184864d028e17c40da857513f6060c0cd90e2816314cca0986c90e0e0554058875707fe14cc34d87070e2a04742fc80ee823b0c2431786fb0101029ea209315046208b2002c005014d045e00281d0822b00144714113800a0892088c0050f29043e0028926820b00144704103800a1472013c005004d0406002841c81ff00141d940fd800a0c6a07dc00507b103ae00285e881d300143a640e7800a468a06dc005031d03660028e3481af001460d40b9800a1e7a05bc0051db10286002865c813b00141544085800a1b7a029c9c7159604f45594045808a0f1c43880050032036c526863f0a56147433b866d0cea19e420488eb01ae2bec4bb80c2808b0e5402283090632014c016854d1881014e023808510ba1ebc42f931b00a6028404e8c8b06422d7a050c08510ba4ac4516950d14810276023808510be4c6ca89831680a7011c04e40458612014c015801b008a02766568a8508e635a2022c02b0632) (q (ReplayFast.packedGroup 6 0x4e41685eb000e1acc2e280b8801f2cac0a489fb10e22b74000800702722d7c0fe80050e0e2e6c0478b5500820b4c49590dc800321c4003800100d6009c001c0551701000600380030386000435e80050b0e01ac007832b005a142438480171dd218fc1af801313f6138c5cd8b4116aa061c0dc812a802f001c0e180010d7a003c00e80070482009c001806b005a27ec5888b93046a00c400380270386000435e832b21ea512c2e08a328027001c0e180010d7a003ca88877102060d6c4fd800700020cac0168a8d15162a940098377006d0006022800700a6005c0a4803b005a27ec02e8051004e01940008073004a076488880790bbe443c88988bd098600d40af816d21de00a40ea90bc80f32a7c5db8515169101ce02e805113f6005c0a4803b00b6070c23491130ca203b4a0480e480a3014c00b81490076008c00a8f7f001a443c028817680bb001c00b81490076539402e802300d33dfc006804680cb00ec131400d801a017e033910c80a7014c5c640239952022c044910d01c6008c0398427221d014e00b8b7e8077005c21a8007002e00b442c803b00be4f84308805500ca013c2ad90f3150e014c5494065800e216401d801700aa017c5c08053000e005c0a484df005a090431d90ee80bf001c26f8017122900ee0018017157a00b200bc03b000e1c241b383bf265a001c02e801700be0ffc1b38709077e09e49b080c906524b8a02fc0070e120d9c1df801700ba4d842d3800709be001c1b38709077e09e402e807a802f001c0548017043100b60168594807b0144887402d800e070c384827106ce01744f185371456005c35e832b001e0194774807d005a00f44334017800e0d9c03880172a210176054800680b7001c002887080a7001c0a4837901a2017a023cf7f00d2443a01ec00716560d9c384804f007a2ccc7748b28805b00c45994013800e070c35e86b50a120cac54a8a8b15362a2416e80051b2a2a9454b869502b2135c6b187630f7220440c485350a0e1414546840b00ba15840238418801f001c0e186cb0d9200b402d85330af6014c0a480130fda3ddc3b4800f03262082009c00700a606bc33693df0d9e05240e1805b0cea5394232819f0ba612ac7048013288e4cec9d088b10375004e00386d10e12030c1dd80130911014e36881d3000e539402d86d100ca00b436481c30a6615ec38487ed0efa014c3c181730ed2545c03c80c3268e15fa03cc6d10d9e536c24480ed0976056c06b405b800e1b4436486cb29ca01fc040805b00f102060a4805e80ff001c38482fd15ca022a02fc02f0ed1016e00394e50cda4f7c02f86d11456016a02fc40b005a1b440e18ca923961fec3f684750a9215fc0618f7717b6511c01d805f0b7d016e3a9805b0f4501e603c875280f710ac064407194561c82037c0070d3a189414e855f1bd1014e02989431505014e2b4856514d5011600188708073125c248403784ce0ba2003c007005900a61248cbf006a008c1c1401ba02249e4037927c803316841494015a222016c886933100e2443a007c05313f5000e017870b0b3604c462f870b0006038c08480cd001e0014a10400f82620d9c0e68c5f0006042404d80e303de1612001c13106ce07341ee8c5f00f6000c29d8f1b033e27ec46f8d5b01aa00dc0f783330762006c994801f018221b4014800f002a03e409e801880070d9c62f870b004e28ac01c8721000500e6013836707ba28ac0e68f1b1146155c38583af06561af435a89010072098c07380450cf60454a694039947a372401c407b806e1c2c1b382da80070efc0428109054a000a03cc0710f7d01de29d823b0d8101ce218830880e310ec184406f886e0c22034c43d0611019e224830880c7114c184405d88860c2202dc4470611015e292830880a310441844047919206b2015c3630055011633c8104807f54dc31c40318c3e0c22015c2ed0231001e00380308053001c5de401b800e032a00cc007199500560038b38801f2f14003d527000d002e02e8a88800f0f1c00a800f0d5221c400380190016193c1b4820d10ba4ac4007864301d22efc34486e500e207da00cc00f000e21c400a802900360d9c3858d9f177d001e4388015000e00b43858367003600a42a68d9f1735001e03f8a4d002a011c00c88d306c60b9400394f507ee21b4294803f17da00ac1cf403f8c7e176404985af024500ae731802d05ca1b2c997833d047e529c2e395ad06aa1534325830b01fa4b642358b8c800f005400386a90c62005401482f501e9006600a820d10d21f642aa8015041a217c98d8019046251045a78b5b144207da00cc01510e2083400c88650e4a00a40158b8516dd00ae31f8015041a217401486a90d1200ac5a7946f16be139c693859f000e096406f402b859207da00cc20d10ba4ac442f9479263600a45858b2100a22c2200ac019005600fc00a887106ce006c354870b15c5005600c802b04e2005400d8aeb008a015c56e404586120114311823105e24d2c3da945f1699015e00d94f51496046c017931e802b003c00a403f80321aa402b8871007e016c00e8149066600bc70e405780760062015c0570506018c0d9802a80c7015c00c88710d96007456e405b801e11da02bc019001e015c438805b002b0054599405b86be1b2c58b8adc80af0064438800f00ae0054385942f1499) (ReplayFast.packedGroup 5 0x441b4807101b63502008c0010156001c040805301623b9c87f85c100263fe40339242801701f40548005000e02040358b2b00aa2e04008809900a602d431d91e8800b00a45bf8007000200bc0a4808101560014877802900fa142426b8915009e15642ad84f1152622c440680410f6a002a00ac00100f6022c04480e10042007c12f816b167e017418f400180020274a04816d15be00547b580011b4603b4093803517a6005c019818b015a49c200bc0eb0ca10056024800102da049c01a801f0066502407680e115be02747b5803b00f209843288249002e51141ab8363017a005200bc08d012e49c200ac001281203b40b68035007601e4124809d0ca200cc130944b1ed6253c0468a9e80232214120400190e200044fd4005870a150402f8f7e8003001c00881490002005c85e808100fa02a40028015003a1abc011910d009e2d1a011c0070102001403e83ff1b4e43bc0438041015900760ac802706ea06f200ac017000e0004040807d00ee00440a48005221600540429454802f0044017401580220392000c011005e001c00881490102008c00380110292000488580050102029421580468003001c008814901020014000801500463dfc0068005000e004400081490102008c0234001904201341ba809f0002071c0394011800e0204002807d002e504c17e808b26b60e140448a2b0b82166c0e582a3010a254c010836301aa09fc404806d003a00445024017800e1c84040800513f6005c03080591cee001c040807d04c62e4401580770bee20b40644059802e001c4fd87210102001402c8061815a400c051806300ce49bc009926680b3005c00280070102023c5c8822f2a2e1f5c00f806100b2028406484290986075c037857524f1005e00280168143001c0409517105a4b8c064405196360b24028405d85ca0172024c07d10e1007602480a11905001e00e88708003000405f4005800a001a021c043000d012600080488173037400340b780022bb205ac001125502ce0008134816300040e740af800209ca056c001141102ae331800681530a7400340a78002299a052c0012a45028600089e4813f000431a409d866a001a04dc5e1000d025e0008848812b00041b840939cf6001a048cd95000d023e00088d2810b00042b540839c8a001a040c533000d01fe35c800680fb1c1c003407b8d3e001a03cc69d000d01ce0008b5e80cb0004547405d80020e72029c00105a501460008b68808b1af4003403b8d82001a016c0070062184c016403780020cb2016ce45191900a60078a94804f00045b0402580022c9a00ecead000d005e00387070b3607d400095230b09))) (q (ReplayFast.packedGroup 4 0x4067813d0015000e00289028003033c000806b00e500060358001002a016c5c68b55014e1a4c004400190e2004c00a801700f6000403e80410122000a000c2e500f602d4006836300020db41d387d30fa24c6c9b292b105e6197c32d803f172d0036002800c803302d45c9863b006202ba00bc05b190a1a4c00b80190d5e02e403e801b0c7e14b200dc6af1916040432240198d5e1b2c03e8041013631fc6458c8f005a00e200bc09518ca00260049314802b016c51d401385f2001a000c0f30001004603f8000801f0114000400d801e2aaa005c05b1735001e01b8000800b00040a480b3006e00bc00289fb10e200a42ad8a89000e024404180430c222a7c00c8a9c800f00041418053059200a42ad8057220a0114883804b000e2a7c2d58add26fa18fc2af83fd264a024a003c0570506156c54e8a891162013c26c80c6800b01cc2ad80648003016c000887101561844003808113f6001400a862f0e42002c017809b00a6004409e8073162202d40064011804a2c14164800d937e01d2005c00110e2001c0408005002a1c84055862f0016003400995170852192c00d400d80a60004055800701023dfc87f800d00a200f405b400b80021c8443880ab000e020403e8155029201a2002c00713f6020403e80a9000a002c5c98b33027a) (q (ReplayFast.packedGroup 1 0x1c03d800510e202440048003003201f4588800b285e28fa005c07316aa24bc16f8301172d002600080cf027a28fc00080cf027a04c4a508028800b) (ReplayFast.packedGroup 0 0x43880010022003c2ce400193f6000402d80cf027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38830 : (runProg 6 (evenMask 217) (s38830,get4 s38830 0) p38830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h55 h56 h64 h76 h80 h84 h87 h90 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38830 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,Z6837,(R u1 Z3 1)⟩,⟨Z774,(R Z4770 u76 76),Z7544,Z774⟩,⟨(R Z1760 u106 106),(R (R Z5277 u107 107) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2657,(R Z6098 u55 55),Z2657,Z2657⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z3903 u20 20) u84 84),Z6962,(R Z166 u20 20)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z4887 u76 76),(R Z7763 u28 28),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1898,(R Z5456 u109 109),Z1898,Z1898⟩,⟨(R u121 Z2964 121),(R Z6334 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7119,(R u7 Z342 7)⟩,⟨Z1368,(R Z5034 u109 109),Z1368,Z1368⟩,⟨Z2209,(R (R Z5628 u109 109) u117 117),Z2209,Z2209⟩,⟨(R u126 Z3291 126),(R Z6542 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z559,Z4486,(R (R Z7256 u28 28) u55 55),Z559⟩,⟨Z1574,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1574,Z1574⟩,⟨(R Z2451 u109 109),(R Z5806 u107 107),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3495,Z6739,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3752,Z6863,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4797 u76 76) u90 90),Z7597,(R u65 Z843 65)⟩,⟨Z1794,(R (R Z5330 u90 90) u106 106),Z1794,Z1794⟩,⟨Z2680,Z6138,Z2680,Z2680⟩⟩,⟨⟨Z247,(R (R Z4011 u76 76) u106 106),Z7001,Z247⟩,⟨Z1114,(R (R (R Z4917 u20 20) u84 84) u117 117),Z7828,Z1114⟩,⟨Z1969,(R Z5482 u109 109),Z1969,Z1969⟩,⟨(R u121 Z3055 121),Z6376,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4191 u90 90),Z7150,(R u65 Z421 65)⟩,⟨Z1389,(R (R Z5072 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2255,(R (R Z5672 u107 107) u109 109),Z2255,Z2255⟩,⟨Z3328,(R Z6600 u55 55),Z3328,Z3328⟩⟩,⟨⟨Z625,(R (R Z4590 u107 107) u109 109),(R Z7298 u80 80),Z625⟩,⟨(R Z1605 u87 87),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u57 Z2509 57),Z5954,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6757,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,Z6890,(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4832 u76 76),(R Z7688 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,(R (R Z5376 u90 90) u106 106),Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z6194 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,Z4067,Z7046,Z296⟩,⟨(R u7 Z1146 7),(R Z4951 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z5532 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3119,Z6422,Z3119,Z3119⟩⟩,⟨⟨Z462,Z4316,(R Z7190 u80 80),Z462⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5092 u20 20) u84 84) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),(R Z5726 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3380,Z6666,Z3380,Z3380⟩⟩,⟨⟨(R u46 Z665 46),Z4686,(R (R Z7445 u28 28) u80 80),(R u46 Z665 46)⟩,⟨Z1659,(R (R Z5185 u20 20) u84 84),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z5996,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3593,(R (R Z6783 u28 28) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z6922 u28 28),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z4863 u76 76) u106 106),Z7727,(R Z967 u84 84)⟩,⟨Z1854,Z5419,Z1854,Z1854⟩,⟨(R u57 Z2947 57),Z6260,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4124 u20 20) u84 84),(R Z7073 u80 80),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),Z5006,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5588 u106 106),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3211,Z6486,Z3211,Z3211⟩⟩,⟨⟨Z517,Z4393,Z7227,Z517⟩,⟨(R u126 Z1535 126),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,(R Z5768 u106 106),Z2401,Z2401⟩,⟨Z3430,Z6719,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4751 u20 20) u76 76) u84 84),Z7501,(R u7 Z719 7)⟩,⟨Z1715,(R Z5227 u109 109),Z1715,Z1715⟩,⟨Z2629,Z6040,Z2629,Z2629⟩,⟨Z3635,Z6810,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R Z6842 u28 28),(R u1 Z7 1)⟩,⟨Z780,(R (R Z4775 u76 76) u107 107),Z7572,Z780⟩,⟨(R Z1764 u106 106),(R Z5286 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2662,Z6108,Z2662,Z2662⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3975 u76 76),Z6978,(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z7768 u28 28) u55 55),Z1082⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5466 u106 106),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3019 57),(R (R Z6348 u55 55) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4166 u20 20) u84 84),(R Z7127 u55 55),(R u71 Z363 71)⟩,⟨Z1373,(R (R Z5059 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2242,Z5646,Z2242,Z2242⟩,⟨(R u126 Z3303 126),(R Z6558 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4521 u109 109),Z7261,(R Z570 u28 28)⟩,⟨Z1583,(R (R Z5143 u20 20) u84 84),Z1583,Z1583⟩,⟨(R u40 Z2459 40),(R (R Z5819 u109 109) u117 117),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3503,Z6744,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,(R Z6868 u55 55),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z4805 u76 76) u109 109),Z7627,(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R Z5345 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2700,Z6148,Z2700,Z2700⟩⟩,⟨⟨Z268,(R Z4022 u76 76),Z7009,Z268⟩,⟨Z1121,Z4926,Z1121,Z1121⟩,⟨(R Z1975 u110 110),(R Z5487 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3071,Z6394,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4215 u106 106),Z7156,(R u65 Z428 65)⟩,⟨Z1393,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1393,Z1393⟩,⟨Z2259,(R Z5680 u109 109),Z2259,Z2259⟩,⟨Z3341,Z6620,Z3341,Z3341⟩⟩,⟨⟨Z646,(R Z4618 u107 107),(R Z7304 u80 80),Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),Z5964,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3550,Z6762,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z6894,(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4840 u76 76) u107 107),(R Z7695 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1831 40),(R (R Z5381 u90 90) u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6212,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4082 u106 106),(R Z7053 u80 80),(R u7 Z305 7)⟩,⟨(R u56 Z1197 56),Z4968,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5544 u106 106),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6440,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4335 u107 107),(R Z7194 u80 80),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1476,(R (R Z5097 u20 20) u84 84),Z1476,Z1476⟩,⟨Z2310,(R (R (R Z5753 u106 106) u107 107) u109 109),Z2310,Z2310⟩,⟨Z3386,Z6696,Z3386,Z3386⟩⟩,⟨⟨Z695,(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z7459 u80 80),Z695⟩,⟨(R u1 Z1672 1),(R Z5194 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6004,Z2596,Z2596⟩,⟨Z3609,(R Z6789 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,Z6928,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z7734 u28 28),Z1027⟩,⟨Z1864,Z5424,Z1864,Z1864⟩,⟨(R u121 Z2952 121),Z6284,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4130 u20 20) u84 84),(R Z7078 u80 80),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5014 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2147 46),Z5601,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6500,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4423,Z7239,(R Z540 u76 76)⟩,⟨(R u126 Z1546 126),(R (R Z5122 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2413,(R Z5778 u106 106),Z2413,Z2413⟩,⟨Z3443,Z6724,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z7512 u28 28),(R u7 Z725 7)⟩,⟨Z1729,(R Z5248 u106 106),Z1729,Z1729⟩,⟨Z2640,Z6056,Z2640,Z2640⟩,⟨Z3642,Z6815,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R (R Z6847 u28 28) u55 55),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4784 u76 76) u90 90),(R Z7588 u28 28),Z811⟩,⟨Z1773,(R Z5291 u109 109),Z1773,Z1773⟩,⟨Z2666,Z6116,Z2666,Z2666⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3983 u76 76),Z6985,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4909 u20 20) u84 84),Z7778,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 (R u40 Z1926 40) 46),(R Z5471 u106 106),(R u46 (R u40 Z1926 40) 46),(R u46 (R u40 Z1926 40) 46)⟩,⟨(R u57 Z3029 57),Z6358,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7135 u28 28),(R u1 Z389 1)⟩,⟨Z1377,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1377,Z1377⟩,⟨Z2246,(R Z5655 u109 109),Z2246,Z2246⟩,⟨Z3318,(R (R Z6568 u28 28) u55 55),Z3318,Z3318⟩⟩,⟨⟨Z606,(R Z4539 u117 117),Z7274,Z606⟩,⟨Z1591,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1591,Z1591⟩,⟨(R u40 Z2472 40),(R Z5827 u109 109),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3521,Z6748,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R Z6882 u55 55),(R u65 Z30 65)⟩,⟨Z864,(R Z4815 u76 76),Z7652,Z864⟩,⟨(R u40 Z1819 40),(R Z5356 u90 90),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6166 u55 55),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z287,(R Z4042 u76 76),(R Z7021 u55 55),Z287⟩,⟨Z1126,(R Z4937 u90 90),Z1126,Z1126⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5504 u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6404,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4248,Z7168,Z440⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2268,(R (R Z5709 u106 106) u109 109),Z2268,Z2268⟩,⟨Z3355,Z6632,Z3355,Z3355⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4636 u109 109) u117 117),Z7384,(R Z651 u109 109)⟩,⟨Z1639,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z5976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6768,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z6899,(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R Z4847 u76 76),Z7701,(R Z938 u20 20)⟩,⟨(R u40 Z1836 40),(R (R Z5390 u90 90) u109 109),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2876 u87 87) u120 120),Z6228,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4091 u109 109),Z7060,(R u7 Z311 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z4981 u106 106),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5552 u107 107),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 Z3199 126),Z6450,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z493,(R Z4356 u117 117),(R Z7200 u80 80),Z493⟩,⟨Z1487,(R (R Z5103 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5759 u106 106) u107 107),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3415,(R Z6710 u55 55),Z3415,Z3415⟩⟩,⟨⟨(R Z703 u110 110),(R Z4739 u76 76),(R Z7472 u80 80),(R Z703 u110 110)⟩,⟨(R u65 Z1694 65),(R Z5206 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z6016,Z2605,Z2605⟩,⟨Z3614,Z6795,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R Z6938 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z7740 u28 28) u55 55),Z1041⟩,⟨(R Z1869 u104 104),(R Z5433 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2956 121),(R Z6296 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R (R Z4136 u20 20) u84 84),Z7086,Z334⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5019 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R (R Z5613 u106 106) u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3245,Z6512,Z3245,Z3245⟩⟩,⟨⟨(R Z545 u107 107),Z4464,Z7245,(R Z545 u107 107)⟩,⟨Z1555,(R (R Z5127 u20 20) u84 84),Z1555,Z1555⟩,⟨Z2425,(R (R Z5789 u107 107) u109 109),Z2425,Z2425⟩,⟨Z3449,Z6731,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R Z7522 u28 28),(R u71 Z748 71)⟩,⟨Z1738,Z5261,Z1738,Z1738⟩,⟨Z2645,(R Z6064 u28 28),Z2645,Z2645⟩,⟨Z3649,Z6822,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,Z6854,(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7593 u28 28),(R u1 Z825 1)⟩,⟨Z1789,(R (R Z5317 u90 90) u106 106),Z1789,Z1789⟩,⟨(R u56 Z2671 56),Z6126,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3999 u76 76),(R Z6993 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R (R Z4913 u20 20) u84 84) u109 109),Z7792,Z1105⟩,⟨(R u40 Z1937 40),(R Z5475 u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3034 57),Z6368,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4183 u20 20) u84 84),Z7141,(R u1 Z401 1)⟩,⟨Z1384,(R (R Z5067 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2251,(R Z5665 u106 106),Z2251,Z2251⟩,⟨Z3322,Z6580,Z3322,Z3322⟩⟩,⟨⟨Z618,(R Z4567 u106 106),Z7288,Z618⟩,⟨(R Z1600 u87 87),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R Z2503 u80 80) u110 110),Z5842,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3528,Z6753,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R Z6886 u80 80),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z4825 u76 76),Z7663,(R Z887 u20 20)⟩,⟨(R u40 Z1823 40),(R Z5372 u90 90),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6178,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z292,Z4055,Z7041,Z292⟩,⟨(R u7 Z1135 7),(R Z4945 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5512 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3115,(R Z6412 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z452,(R (R Z4276 u90 90) u106 106),(R Z7178 u28 28),Z452⟩,⟨Z1447,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1447,Z1447⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5715 u106 106),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3373,Z6648,Z3373,Z3373⟩⟩,⟨⟨(R u46 Z656 46),(R Z4658 u117 117),(R (R Z7434 u28 28) u80 80),(R u46 Z656 46)⟩,⟨(R Z1655 u80 80),(R (R Z5177 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2576,Z5986,Z2576,Z2576⟩,⟨Z3574,Z6773,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3839,(R Z6907 u28 28),(R u65 Z66 65)⟩,⟨Z943,(R (R (R Z4859 u76 76) u106 106) u107 107),Z7710,Z943⟩,⟨Z1847,(R (R Z5396 u90 90) u109 109),Z1847,Z1847⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4116,(R Z7069 u80 80),(R u7 Z316 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z4992 u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),(R Z5565 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z6464,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z503,(R Z4383 u106 106),Z7213,Z503⟩,⟨Z1497,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1497,Z1497⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5763 u106 106) u109 109),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3424,Z6715,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R Z4745 u76 76),(R (R Z7485 u55 55) u80 80),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5215,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z6026 u55 55),Z2611,Z2611⟩,⟨Z3619,Z6804,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R Z6949 u28 28),Z141⟩,⟨Z1049,(R (R Z4877 u76 76) u109 109),(R (R Z7747 u28 28) u55 55),Z1049⟩,⟨Z1885,(R Z5439 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2960 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z4150 u20 20) u84 84) u106 106),Z7098,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1341,(R Z5028 u107 107),Z1341,Z1341⟩,⟨Z2200,(R Z5618 u107 107),Z2200,Z2200⟩,⟨Z3257,(R Z6530 u55 55),Z3257,Z3257⟩⟩,⟨⟨Z551,(R Z4475 u106 106),(R Z7250 u28 28),Z551⟩,⟨Z1568,(R (R Z5132 u20 20) u84 84),Z1568,Z1568⟩,⟨Z2437,(R (R Z5795 u107 107) u109 109),Z2437,Z2437⟩,⟨Z3472,Z6735,Z3472,Z3472⟩⟩,⟨⟨Z764,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z7532,Z764⟩,⟨Z1751,(R Z5272 u106 106),Z1751,Z1751⟩,⟨Z2651,Z6076,Z2651,Z2651⟩,⟨Z3665,(R Z6829 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R Z6839 u28 28),(R u1 Z4 1)⟩,⟨Z775,(R Z4772 u76 76),Z7550,Z775⟩,⟨Z1761,(R Z5278 u107 107),Z1761,Z1761⟩,⟨Z2658,(R Z6100 u55 55),Z2658,Z2658⟩⟩,⟨⟨Z180,(R Z3939 u107 107),(R Z6972 u28 28),Z180⟩,⟨Z1076,(R Z4888 u76 76),(R Z7764 u28 28),Z1076⟩,⟨(R Z1919 u109 109),Z5463,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6340 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7121,(R u40 (R u7 Z343 7) 40)⟩,⟨Z1369,(R Z5053 u117 117),Z1369,Z1369⟩,⟨Z2210,(R Z5630 u109 109),Z2210,Z2210⟩,⟨(R u126 Z3293 126),(R Z6544 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z561,(R Z4515 u106 106),Z7257,Z561⟩,⟨Z1578,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1578,Z1578⟩,⟨(R Z2452 u107 107),(R Z5810 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3498,Z6740,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3753,Z6865,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z4798 u76 76) u90 90),Z7598,(R u65 Z845 65)⟩,⟨Z1797,(R Z5338 u90 90),Z1797,Z1797⟩,⟨(R u56 Z2683 56),Z6140,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z262,(R (R Z4012 u76 76) u106 106),Z7003,Z262⟩,⟨Z1115,(R (R Z4919 u20 20) u84 84),(R Z7832 u55 55),Z1115⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5483 u109 109),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z3057 121),Z6380,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4199,Z7152,(R u65 Z422 65)⟩,⟨Z1390,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1390,Z1390⟩,⟨Z2256,(R Z5673 u107 107),Z2256,Z2256⟩,⟨Z3333,Z6602,Z3333,Z3333⟩⟩,⟨⟨Z626,(R Z4595 u107 107),(R Z7299 u80 80),Z626⟩,⟨Z1606,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z5956,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z6758,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,(R Z6891 u28 28),(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R Z4836 u76 76),(R Z7689 u28 28),(R Z913 u84 84)⟩,⟨Z1828,(R (R Z5377 u90 90) u106 106),Z1828,Z1828⟩,⟨(R u126 Z2818 126),Z6200,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,Z4076,Z7047,Z297⟩,⟨Z1182,Z4953,Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R Z5534 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3120,Z6424,Z3120,Z3120⟩⟩,⟨⟨Z464,Z4322,(R Z7191 u80 80),Z464⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),(R Z5730 u109 109),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3382,(R Z6670 u55 55),Z3382,Z3382⟩⟩,⟨⟨(R u46 Z667 46),Z4704,(R (R Z7446 u28 28) u80 80),(R u46 Z667 46)⟩,⟨(R u1 Z1663 1),(R (R Z5186 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5998,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3594,(R Z6785 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z6923,(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z4864 u76 76) u106 106) u117 117),(R Z7729 u55 55),(R (R Z968 u84 84) u87 87)⟩,⟨Z1858,Z5420,Z1858,Z1858⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6264,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7074 u80 80),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z5008 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,(R Z5590 u109 109),Z2140,Z2140⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z6492 u55 55),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4399,Z7232,Z518⟩,⟨(R u126 Z1536 126),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2402,(R (R Z5770 u106 106) u117 117),Z2402,Z2402⟩,⟨Z3433,Z6720,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z7502 u28 28),(R u7 Z720 7)⟩,⟨Z1723,(R Z5231 u117 117),Z1723,Z1723⟩,⟨Z2633,(R Z6044 u80 80),Z2633,Z2633⟩,⟨Z3637,Z6811,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R Z6844 u28 28),(R u1 Z9 1)⟩,⟨Z782,(R Z4777 u76 76),(R Z7577 u55 55),Z782⟩,⟨Z1765,(R Z5287 u109 109),Z1765,Z1765⟩,⟨Z2663,(R Z6110 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3976 u76 76),Z6980,(R (R Z192 u76 76) u84 84)⟩,⟨Z1088,(R (R Z4906 u20 20) u84 84),Z7769,Z1088⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5467 u106 106),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3020 57),Z6350,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4168 u20 20) u84 84),(R Z7128 u28 28),(R u71 Z366 71)⟩,⟨Z1374,(R (R Z5060 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2243,(R Z5648 u117 117),Z2243,Z2243⟩,⟨(R u126 Z3306 126),(R Z6560 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4523 u109 109),Z7263,(R Z571 u28 28)⟩,⟨Z1585,(R (R Z5146 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2461,(R Z5821 u109 109),Z2461,Z2461⟩,⟨Z3505,Z6745,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z6871,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4806 u76 76),(R Z7633 u28 28),(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),(R (R Z5353 u90 90) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2706,Z6154,Z2706,Z2706⟩⟩,⟨⟨Z269,(R Z4027 u76 76),Z7014,Z269⟩,⟨Z1123,(R Z4927 u106 106),Z1123,Z1123⟩,⟨(R (R Z1976 u104 104) u110 110),Z5493,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6398 u55 55),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4216 u106 106),(R Z7157 u55 55),(R u65 Z430 65)⟩,⟨Z1427,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1427,Z1427⟩,⟨Z2261,(R (R Z5683 u109 109) u117 117),Z2261,Z2261⟩,⟨Z3351,Z6622,Z3351,Z3351⟩⟩,⟨⟨(R Z647 u109 109),(R Z4622 u109 109),(R Z7322 u28 28),(R Z647 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5166 u20 20) u84 84) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z5968,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z6764 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,Z6895,(R u1 Z43 1)⟩,⟨Z917,(R Z4842 u76 76),(R (R Z7696 u28 28) u55 55),Z917⟩,⟨Z1833,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1833,Z1833⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z6218,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4083 u106 106),Z7056,(R u7 Z306 7)⟩,⟨(R u56 Z1202 56),(R Z4969 u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5549 u106 106),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6442,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4340 u109 109),(R Z7195 u80 80),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1481,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5754 u106 106) u107 107),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3388,(R Z6698 u55 55),Z3388,Z3388⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4734 u76 76),(R Z7461 u80 80),(R (R Z700 u80 80) u110 110)⟩,⟨(R u1 Z1675 1),(R (R Z5198 u90 90) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2598,Z6006,Z2598,Z2598⟩,⟨Z3610,(R Z6791 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R Z6934 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R Z4869 u76 76) u107 107),(R Z7737 u28 28),Z1032⟩,⟨(R Z1865 u104 104),Z5426,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2953 121),Z6288,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4131 u20 20) u84 84),(R Z7080 u80 80),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z5015 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2149 46),Z5607,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3242,Z6502,Z3242,Z3242⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4425,Z7241,(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1547 u90 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2415,(R (R Z5784 u106 106) u117 117),Z2415,Z2415⟩,⟨Z3445,Z6725,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4757 u20 20) u76 76) u84 84),Z7513,(R u71 Z742 71)⟩,⟨Z1734,(R Z5249 u107 107),Z1734,Z1734⟩,⟨Z2642,Z6058,Z2642,Z2642⟩,⟨Z3644,(R Z6817 u55 55),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z6849,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z4785 u76 76) u90 90),(R Z7589 u28 28),(R u1 Z814 1)⟩,⟨Z1782,Z5296,Z1782,Z1782⟩,⟨(R u56 Z2667 56),Z6118,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3986 u76 76) u90 90),Z6988,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4910 u20 20) u84 84),Z7780,(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 Z1928 40),(R Z5472 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3030 57),Z6360,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7136 u28 28) u55 55),(R u1 Z392 1)⟩,⟨Z1378,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1378,Z1378⟩,⟨Z2248,Z5656,Z2248,Z2248⟩,⟨Z3319,Z6570,Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4556 u106 106) u107 107),Z7276,Z609⟩,⟨Z1592,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1592,Z1592⟩,⟨Z2486,(R (R Z5833 u109 109) u117 117),Z2486,Z2486⟩,⟨Z3522,Z6750,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R Z6883 u55 55),(R u65 Z31 65)⟩,⟨Z873,(R (R Z4816 u76 76) u106 106),Z7653,Z873⟩,⟨Z1820,(R (R Z5363 u90 90) u106 106),Z1820,Z1820⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6168 u55 55),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z288,(R (R Z4049 u20 20) u84 84),Z7031,Z288⟩,⟨Z1127,(R Z4938 u90 90),Z1127,Z1127⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5505 u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3105,Z6406,Z3105,Z3105⟩⟩,⟨⟨Z443,(R Z4266 u90 90),Z7170,Z443⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2285,(R Z5710 u106 106),Z2285,Z2285⟩,⟨Z3357,Z6638,Z3357,Z3357⟩⟩,⟨⟨Z652,(R Z4643 u109 109),Z7392,Z652⟩,⟨Z1643,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z5978,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z6769 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R Z6900 u55 55),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R Z4849 u76 76) u106 106),Z7702,(R Z940 u20 20)⟩,⟨(R u40 Z1837 40),(R (R Z5391 u90 90) u109 109),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6232 u55 55),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4092 u109 109),Z7061,(R u7 Z312 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z4982 u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5558 u107 107),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u126 Z3200 126),Z6452,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z496,Z4364,Z7206,Z496⟩,⟨Z1490,(R (R Z5104 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5760 u106 106) u107 107),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3417,(R Z6712 u55 55),Z3417,Z3417⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4740 u76 76),(R (R Z7473 u55 55) u80 80),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5207 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2607,Z6020,Z2607,Z2607⟩,⟨Z3615,(R Z6796 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R Z6939 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R (R Z4874 u76 76) u107 107),(R Z7741 u28 28),Z1044⟩,⟨(R Z1870 u104 104),(R Z5435 u109 109),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2957 121),(R Z6300 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4140 u20 20) u84 84),Z7088,(R u7 Z335 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5020 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2194,(R Z5615 u106 106),Z2194,Z2194⟩,⟨Z3246,Z6518,Z3246,Z3246⟩⟩,⟨⟨Z547,Z4469,Z7246,Z547⟩,⟨Z1557,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1557,Z1557⟩,⟨Z2426,(R (R Z5790 u107 107) u109 109),Z2426,Z2426⟩,⟨Z3469,Z6732,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z7524 u28 28),(R u71 Z749 71)⟩,⟨Z1741,(R (R Z5268 u106 106) u107 107),Z1741,Z1741⟩,⟨Z2646,Z6066,Z2646,Z2646⟩,⟨Z3651,Z6823,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R Z6855 u55 55),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R Z4792 u76 76) u90 90),(R Z7594 u28 28),(R u1 Z827 1)⟩,⟨Z1790,(R (R Z5319 u90 90) u109 109),Z1790,Z1790⟩,⟨(R u56 Z2672 56),(R Z6130 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4002 u76 76),(R Z6994 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R (R Z4914 u20 20) u84 84),Z7794,Z1106⟩,⟨(R u46 (R u40 Z1939 40) 46),(R Z5479 u107 107),(R u46 (R u40 Z1939 40) 46),(R u46 (R u40 Z1939 40) 46)⟩,⟨(R u121 Z3045 121),Z6370,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4184 u20 20) u84 84),Z7143,(R u1 Z402 1)⟩,⟨Z1386,(R (R Z5068 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2252,(R (R Z5668 u106 106) u117 117),Z2252,Z2252⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩,⟨⟨Z620,(R Z4570 u106 106),Z7290,Z620⟩,⟨(R Z1601 u87 87),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z5852,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3530,(R Z6754 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z35,Z3787,Z6887,Z35⟩,⟨Z897,(R (R Z4828 u76 76) u106 106),Z7669,Z897⟩,⟨(R u40 Z1824 40),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6184,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z293,(R Z4058 u90 90),Z7042,Z293⟩,⟨(R u7 Z1137 7),(R Z4946 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5513 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3116,Z6416,Z3116,Z3116⟩⟩,⟨⟨Z453,(R (R Z4278 u90 90) u107 107),Z7179,Z453⟩,⟨Z1458,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1458,Z1458⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5716 u106 106),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3375,(R Z6650 u55 55),Z3375,Z3375⟩⟩,⟨⟨Z657,(R Z4660 u117 117),(R Z7435 u80 80),Z657⟩,⟨(R Z1656 u80 80),(R (R Z5178 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5988,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3575,(R Z6778 u55 55),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z6908,(R u65 Z67 65)⟩,⟨Z958,(R (R (R Z4860 u76 76) u106 106) u109 109),Z7714,Z958⟩,⟨Z1848,(R Z5401 u90 90),Z1848,Z1848⟩,⟨(R u57 Z2941 57),Z6248,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4121 u20 20) u84 84),(R Z7070 u80 80),(R u7 Z317 7)⟩,⟨Z1235,(R Z5002 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z5580,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),Z6468,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z509,(R Z4384 u106 106),(R Z7217 u28 28),Z509⟩,⟨Z1498,(R (R Z5114 u20 20) u84 84),Z1498,Z1498⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R (R Z5764 u106 106) u109 109) u117 117),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3425,(R Z6716 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z4746 u76 76),(R (R Z7488 u55 55) u80 80),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5221,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2612,(R Z6028 u55 55),Z2612,Z2612⟩,⟨Z3620,Z6806,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3885,Z6950,(R Z162 u20 20)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z7752 u28 28),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1888,(R Z5444 u106 106),Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z6316 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4151 u20 20) u84 84) u106 106),Z7100,(R u7 Z339 7)⟩,⟨Z1358,(R Z5029 u109 109),Z1358,Z1358⟩,⟨Z2204,(R Z5623 u107 107),Z2204,Z2204⟩,⟨Z3258,(R Z6532 u55 55),Z3258,Z3258⟩⟩,⟨⟨Z553,(R Z4476 u106 106),(R Z7251 u28 28),Z553⟩,⟨Z1569,(R (R Z5133 u20 20) u84 84),Z1569,Z1569⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z5796 u107 107),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3475,Z6736,Z3475,Z3475⟩⟩,⟨⟨Z769,(R (R (R Z4766 u20 20) u76 76) u84 84),Z7535,Z769⟩,⟨Z1754,(R (R Z5273 u106 106) u117 117),Z1754,Z1754⟩,⟨Z2652,Z6080,Z2652,Z2652⟩,⟨Z3670,Z6830,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R Z6840 u28 28),(R u1 Z5 1)⟩,⟨Z777,(R Z4773 u76 76),Z7561,Z777⟩,⟨(R Z1762 u106 106),(R Z5283 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,Z6102,Z2660,Z2660⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3966,Z6973,(R (R Z188 u76 76) u84 84)⟩,⟨Z1077,(R Z4893 u76 76),(R Z7766 u28 28),Z1077⟩,⟨(R Z1920 u117 117),(R (R Z5464 u106 106) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6342 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4161 u20 20) u84 84),Z7124,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1370,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1370,Z1370⟩,⟨Z2212,(R Z5631 u109 109),Z2212,Z2212⟩,⟨(R u126 Z3294 126),(R Z6548 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z564,(R Z4516 u106 106),Z7258,Z564⟩,⟨Z1579,(R (R Z5141 u20 20) u84 84),Z1579,Z1579⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z5816 u107 107),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3500,Z6741,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,Z6866,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R Z4803 u76 76) u106 106),Z7601,(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),(R (R Z5342 u90 90) u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2694,Z6142,Z2694,Z2694⟩⟩,⟨⟨Z265,(R (R Z4014 u76 76) u107 107),Z7005,Z265⟩,⟨Z1118,(R (R Z4920 u20 20) u84 84),Z7838,Z1118⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5484 u109 109) u117 117),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z3059 121),Z6386,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4211,Z7154,(R u65 Z424 65)⟩,⟨Z1391,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1391,Z1391⟩,⟨Z2257,(R (R Z5676 u107 107) u117 117),Z2257,Z2257⟩,⟨Z3335,Z6604,Z3335,Z3335⟩⟩,⟨⟨Z628,(R Z4598 u107 107),(R Z7300 u80 80),Z628⟩,⟨Z1614,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z5958,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6760,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,Z6892,(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4838 u76 76),(R Z7690 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1829 40),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6206,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z298,Z4079,Z7049,Z298⟩,⟨Z1184,(R Z4956 u106 106),Z1184,Z1184⟩,⟨(R u71 Z2023 71),Z5541,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3121,Z6426,Z3121,Z3121⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4328,(R (R Z7192 u28 28) u80 80),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5095 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),(R Z5731 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3384,(R Z6672 u55 55),Z3384,Z3384⟩⟩,⟨⟨(R u46 Z670 46),Z4708,(R (R Z7451 u28 28) u80 80),(R u46 Z670 46)⟩,⟨(R u1 Z1666 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,Z6000,Z2589,Z2589⟩,⟨Z3596,(R Z6786 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z87,Z3862,Z6924,Z87⟩,⟨(R Z969 u87 87),(R (R Z4866 u76 76) u106 106),(R Z7732 u55 55),(R Z969 u87 87)⟩,⟨Z1859,(R Z5421 u106 106),Z1859,Z1859⟩,⟨(R u121 Z2949 121),Z6268,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7075 u80 80),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R (R Z5012 u106 106) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2141 46),(R Z5598 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z6494 u28 28),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z519,(R Z4408 u117 117),Z7236,Z519⟩,⟨(R u126 Z1541 126),(R (R Z5120 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,(R Z5772 u106 106),Z2404,Z2404⟩,⟨Z3437,(R Z6721 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4754 u20 20) u76 76) u84 84),Z7503,(R u7 Z722 7)⟩,⟨Z1724,(R Z5237 u106 106),Z1724,Z1724⟩,⟨(R Z2634 u55 55),Z6048,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3639,Z6812,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z6845 u28 28),(R u1 Z12 1)⟩,⟨Z783,(R (R Z4780 u76 76) u117 117),(R Z7578 u28 28),Z783⟩,⟨Z1767,(R (R Z5288 u109 109) u117 117),Z1767,Z1767⟩,⟨Z2664,(R Z6112 u80 80),Z2664,Z2664⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6982 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4907 u20 20) u84 84),Z7772,(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,(R Z5468 u106 106),Z1924,Z1924⟩,⟨(R u57 Z3021 57),Z6352,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4170 u20 20) u84 84),(R Z7129 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨Z1375,(R (R Z5061 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2244,(R Z5649 u117 117),Z2244,Z2244⟩,⟨(R Z3315 u120 120),(R Z6562 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z599,(R Z4524 u109 109),Z7265,Z599⟩,⟨Z1586,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1586,Z1586⟩,⟨(R u40 Z2463 40),(R Z5822 u109 109),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3506,Z6746,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,Z6878,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4807 u76 76),Z7641,(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),(R (R Z5354 u90 90) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6162,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R Z4030 u76 76),Z7016,Z270⟩,⟨Z1124,(R Z4929 u109 109),Z1124,Z1124⟩,⟨Z1977,Z5498,Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6400 u55 55),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4218 u107 107),Z7159,(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2262,(R Z5686 u109 109),Z2262,Z2262⟩,⟨Z3352,(R Z6626 u55 55),Z3352,Z3352⟩⟩,⟨⟨(R Z649 u109 109),(R Z4624 u109 109),(R Z7360 u28 28),(R Z649 u109 109)⟩,⟨Z1633,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1633,Z1633⟩,⟨(R u121 Z2541 121),(R Z5972 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6766,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,Z6897,(R u1 Z44 1)⟩,⟨Z932,(R Z4843 u76 76),Z7697,Z932⟩,⟨Z1834,(R (R Z5383 u90 90) u107 107),Z1834,Z1834⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6224,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4084 u106 106),(R Z7058 u28 28),(R u7 Z308 7)⟩,⟨(R Z1203 u20 20),(R Z4971 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5550 u106 106),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3195 126),(R Z6446 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4342,(R Z7198 u80 80),(R (R Z491 u90 90) u106 106)⟩,⟨Z1484,(R (R Z5101 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5755 u106 106) u107 107),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3390,(R Z6700 u55 55),Z3390,Z3390⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4736 u76 76),(R Z7466 u80 80),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5200 u90 90) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z6008,Z2599,Z2599⟩,⟨Z3611,Z6793,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R (R Z6936 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,(R (R Z4870 u76 76) u107 107),(R Z7738 u28 28),Z1034⟩,⟨(R Z1866 u104 104),(R Z5427 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6292 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4132 u20 20) u84 84),(R (R Z7081 u55 55) u80 80),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5016 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R (R Z5608 u106 106) u107 107),Z2151,Z2151⟩,⟨Z3243,Z6506,Z3243,Z3243⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4434 u107 107),Z7242,(R (R Z543 u76 76) u107 107)⟩,⟨Z1553,(R (R Z5125 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2418,(R (R Z5785 u106 106) u117 117),Z2418,Z2418⟩,⟨Z3446,Z6729,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z7518,(R u71 Z745 71)⟩,⟨Z1735,(R Z5250 u109 109),Z1735,Z1735⟩,⟨Z2643,Z6060,Z2643,Z2643⟩,⟨Z3645,Z6818,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,Z6850,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z4788 u76 76) u90 90),(R Z7590 u28 28),(R u1 Z817 1)⟩,⟨Z1787,Z5297,Z1787,Z1787⟩,⟨Z2668,Z6120,Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3988 u76 76) u90 90),Z6990,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R (R Z4911 u20 20) u84 84) u106 106),Z7783,Z1103⟩,⟨Z1931,(R (R Z5473 u107 107) u109 109),Z1931,Z1931⟩,⟨(R u57 Z3031 57),(R Z6362 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7137,(R u1 Z396 1)⟩,⟨Z1379,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1379,Z1379⟩,⟨Z2249,(R (R Z5663 u106 106) u107 107),Z2249,Z2249⟩,⟨Z3320,Z6572,Z3320,Z3320⟩⟩,⟨⟨Z612,(R (R Z4559 u106 106) u109 109),Z7281,Z612⟩,⟨Z1595,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1595,Z1595⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z5834 u109 109) u117 117),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3524,Z6751,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,Z6884,(R u65 Z32 65)⟩,⟨Z882,(R (R Z4817 u76 76) u107 107),Z7654,Z882⟩,⟨Z1821,(R (R Z5365 u90 90) u109 109),Z1821,Z1821⟩,⟨Z2738,Z6172,Z2738,Z2738⟩⟩,⟨⟨Z289,(R (R Z4050 u20 20) u84 84),Z7037,Z289⟩,⟨Z1128,(R Z4939 u90 90),Z1128,Z1128⟩,⟨(R u7 Z1990 7),Z5510,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z6408,Z3107,Z3107⟩⟩,⟨⟨Z444,(R (R Z4274 u90 90) u106 106),(R Z7173 u80 80),Z444⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5711 u106 106),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3359,Z6644,Z3359,Z3359⟩⟩,⟨⟨Z653,(R Z4644 u109 109),(R Z7409 u80 80),Z653⟩,⟨Z1650,(R (R Z5172 u20 20) u84 84),Z1650,Z1650⟩,⟨(R Z2556 u117 117),Z5980,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,Z6770,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R Z6902 u80 80),(R u65 Z64 65)⟩,⟨(R Z941 u20 20),(R Z4852 u76 76),Z7703,(R Z941 u20 20)⟩,⟨Z1838,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1838,Z1838⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6236 u80 80),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4099,Z7064,(R u7 Z314 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z4983 u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u40 Z2052 40),(R Z5559 u109 109),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3201 126),(R Z6456 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z499,Z4379,Z7208,Z499⟩,⟨Z1495,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1495,Z1495⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5761 u106 106) u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3420,Z6713,Z3420,Z3420⟩⟩,⟨⟨Z705,(R (R Z4741 u76 76) u106 106),(R Z7483 u80 80),Z705⟩,⟨(R u65 Z1698 65),(R Z5212 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6022,Z2608,Z2608⟩,⟨Z3616,Z6797,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R Z6940 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z4875 u76 76) u107 107),(R Z7742 u28 28),Z1046⟩,⟨Z1871,Z5436,Z1871,Z1871⟩,⟨(R u121 Z2958 121),(R Z6304 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4143 u20 20) u84 84),Z7093,(R u7 Z336 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5021 u107 107) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2196,(R Z5616 u106 106),Z2196,Z2196⟩,⟨Z3254,Z6524,Z3254,Z3254⟩⟩,⟨⟨Z548,Z4471,(R Z7248 u28 28),Z548⟩,⟨Z1560,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1560,Z1560⟩,⟨Z2427,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2427,Z2427⟩,⟨Z3470,(R Z6733 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z7529 u28 28),(R u71 Z751 71)⟩,⟨Z1744,(R (R Z5269 u106 106) u109 109),Z1744,Z1744⟩,⟨Z2647,Z6068,Z2647,Z2647⟩,⟨Z3661,Z6826,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,Z6856,(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R (R Z4793 u76 76) u90 90),(R Z7595 u28 28),(R u1 Z828 1)⟩,⟨Z1791,(R Z5320 u90 90),Z1791,Z1791⟩,⟨(R u56 Z2677 56),(R Z6132 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4007 u76 76),(R Z6995 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z4915 u20 20) u84 84),Z7801,Z1108⟩,⟨(R u46 Z1942 46),(R Z5480 u107 107),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3046 121),Z6372,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4186 u20 20) u84 84),Z7145,(R u65 Z415 65)⟩,⟨Z1387,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1387,Z1387⟩,⟨Z2253,(R Z5670 u106 106),Z2253,Z2253⟩,⟨Z3326,Z6594,Z3326,Z3326⟩⟩,⟨⟨Z621,(R (R Z4575 u106 106) u117 117),(R Z7295 u80 80),Z621⟩,⟨(R Z1603 u87 87),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z5868,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3531,Z6755,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,Z6888,(R u1 Z36 1)⟩,⟨Z909,(R (R Z4829 u76 76) u107 107),(R Z7672 u55 55),Z909⟩,⟨(R u40 Z1825 40),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6188,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4060 u90 90),(R Z7043 u28 28),Z294⟩,⟨(R u7 Z1141 7),(R Z4947 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5516,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3117,Z6418,Z3117,Z3117⟩⟩,⟨⟨Z456,(R (R Z4283 u90 90) u109 109),Z7182,Z456⟩,⟨Z1461,(R (R Z5088 u20 20) u84 84),Z1461,Z1461⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5717 u107 107) u109 109),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3376,(R Z6652 u55 55),Z3376,Z3376⟩⟩,⟨⟨(R u46 Z661 46),Z4665,(R Z7437 u80 80),(R u46 Z661 46)⟩,⟨(R Z1657 u80 80),(R (R Z5181 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5990 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3589,(R Z6780 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z6915,(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4861 u76 76) u106 106),Z7716,(R (R Z964 u84 84) u87 87)⟩,⟨Z1852,(R Z5402 u90 90),Z1852,Z1852⟩,⟨(R u57 Z2945 57),Z6252,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4122 u20 20) u84 84),(R Z7071 u80 80),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R Z5004 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),(R Z5583 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),Z6472,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z514,(R Z4391 u109 109),Z7218,Z514⟩,⟨Z1499,(R (R Z5116 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5766 u106 106) u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3427,Z6717,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4749 u76 76),(R Z7491 u28 28),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5222,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6030,Z2613,Z2613⟩,⟨Z3632,(R Z6808 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z163,Z3886,Z6957,Z163⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z4881 u76 76) u109 109),(R (R Z7753 u28 28) u55 55),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1893,(R Z5446 u109 109),Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R Z6324 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7111,(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R Z5030 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2206,(R Z5625 u109 109),Z2206,Z2206⟩,⟨Z3259,(R Z6536 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z555,(R Z4478 u107 107),(R Z7254 u28 28),Z555⟩,⟨Z1571,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1571,Z1571⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5800 u107 107),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3488,Z6737,Z3488,Z3488⟩⟩,⟨⟨Z770,(R (R (R Z4767 u20 20) u76 76) u84 84),Z7537,Z770⟩,⟨Z1757,(R Z5275 u106 106),Z1757,Z1757⟩,⟨Z2655,Z6092,Z2655,Z2655⟩,⟨Z3689,Z6832,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3703,(R Z6841 u28 28),(R u1 Z6 1)⟩,⟨Z779,(R (R Z4774 u76 76) u106 106),(R Z7568 u28 28),Z779⟩,⟨(R Z1763 u106 106),(R Z5285 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,Z6104,Z2661,Z2661⟩⟩,⟨⟨(R Z190 u84 84),(R Z3974 u76 76),Z6976,(R Z190 u84 84)⟩,⟨Z1079,(R (R Z4904 u20 20) u84 84),(R (R Z7767 u28 28) u55 55),Z1079⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5465 u106 106) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3018,(R Z6344 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4162 u20 20) u84 84),Z7126,(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5058 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2213,Z5637,Z2213,Z2213⟩,⟨(R u126 Z3302 126),(R Z6554 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4518 u107 107),Z7259,(R Z569 u28 28)⟩,⟨Z1580,(R (R Z5142 u20 20) u84 84),Z1580,Z1580⟩,⟨Z2454,(R Z5817 u109 109),Z2454,Z2454⟩,⟨Z3501,Z6742,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,Z6867,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4804 u76 76) u107 107),Z7603,(R u65 Z849 65)⟩,⟨Z1814,(R (R Z5344 u90 90) u109 109),Z1814,Z1814⟩,⟨Z2695,Z6144,Z2695,Z2695⟩⟩,⟨⟨Z267,(R (R Z4018 u76 76) u109 109),Z7007,Z267⟩,⟨Z1119,(R Z4921 u90 90),Z7849,Z1119⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5486 u109 109),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z3069 u107 107),Z6392,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4213 u106 106),Z7155,(R u65 Z427 65)⟩,⟨Z1392,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1392,Z1392⟩,⟨Z2258,(R Z5678 u107 107),Z2258,Z2258⟩,⟨Z3337,Z6614,Z3337,Z3337⟩⟩,⟨⟨Z631,(R Z4614 u107 107),(R Z7303 u80 80),Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z5960,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3548,Z6761,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,Z6893,(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R (R Z4839 u76 76) u106 106),(R Z7693 u28 28),(R Z915 u90 90)⟩,⟨(R u40 Z1830 40),(R (R Z5380 u90 90) u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2868,Z6208,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z304 7),Z4080,Z7051,(R u7 Z304 7)⟩,⟨(R u56 Z1191 56),Z4960,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2024 u104 104),(R (R Z5542 u106 106) u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3123,Z6428,Z3123,Z3123⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4332 u106 106),(R Z7193 u80 80),(R (R Z488 u76 76) u106 106)⟩,⟨Z1475,(R (R Z5096 u20 20) u84 84),Z1475,Z1475⟩,⟨Z2306,Z5741,Z2306,Z2306⟩,⟨Z3385,Z6694,Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z4716 u117 117),(R (R (R Z7452 u28 28) u55 55) u80 80),Z683⟩,⟨(R u1 Z1668 1),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2590,Z6002,Z2590,Z2590⟩,⟨Z3608,(R Z6787 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z6925,Z88⟩,⟨Z1023,(R (R Z4867 u76 76) u106 106),(R Z7733 u28 28),Z1023⟩,⟨Z1860,(R Z5423 u109 109),Z1860,Z1860⟩,⟨(R u121 Z2951 121),Z6272,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7076 u80 80),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R (R Z5013 u106 106) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2143 46),(R Z5600 u109 109),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6496 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4416,(R Z7238 u28 28),Z531⟩,⟨(R u126 Z1542 126),(R (R Z5121 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,(R Z5773 u106 106),Z2407,Z2407⟩,⟨Z3441,Z6722,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4755 u20 20) u76 76) u84 84),Z7510,(R u7 Z723 7)⟩,⟨Z1726,(R Z5239 u109 109),Z1726,Z1726⟩,⟨(R Z2635 u55 55),Z6052,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3641,Z6814,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R Z6846 u28 28),(R u1 Z13 1)⟩,⟨Z784,(R Z4782 u76 76),Z7579,Z784⟩,⟨Z1770,(R Z5290 u109 109),Z1770,Z1770⟩,⟨Z2665,Z6114,Z2665,Z2665⟩⟩,⟨⟨Z194,(R (R (R Z3980 u20 20) u76 76) u84 84),Z6983,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4908 u20 20) u84 84),Z7774,(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 Z1925 40),(R (R Z5469 u106 106) u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3022 57),Z6356,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R (R Z4172 u20 20) u84 84),(R Z7130 u28 28),Z387⟩,⟨Z1376,(R (R Z5062 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2245,(R Z5653 u106 106),Z2245,Z2245⟩,⟨Z3317,(R Z6564 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z602,Z4531,Z7270,Z602⟩,⟨Z1589,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z1589,Z1589⟩,⟨(R u46 (R u40 Z2469 40) 46),(R (R Z5824 u109 109) u117 117),(R u46 (R u40 Z2469 40) 46),(R u46 (R u40 Z2469 40) 46)⟩,⟨Z3519,(R Z6747 u55 55),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,Z6879,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4811 u76 76),(R Z7650 u28 28),(R u65 Z856 65)⟩,⟨Z1818,(R (R Z5355 u90 90) u109 109),Z1818,Z1818⟩,⟨(R (R Z2715 u84 84) u120 120),Z6164,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z271,(R (R Z4035 u76 76) u117 117),Z7020,Z271⟩,⟨Z1125,Z4935,Z1125,Z1125⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5502,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6402,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4232,Z7167,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2264,Z5691,Z2264,Z2264⟩,⟨Z3353,(R Z6628 u55 55),Z3353,Z3353⟩⟩,⟨⟨(R Z650 u109 109),(R Z4627 u109 109),Z7381,(R Z650 u109 109)⟩,⟨Z1637,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z5974,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z6767,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,Z6898,(R u1 Z45 1)⟩,⟨Z935,(R (R Z4845 u76 76) u117 117),Z7698,Z935⟩,⟨(R u40 Z1835 40),(R (R Z5389 u90 90) u107 107),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),Z6226,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4086 u107 107),Z7059,(R u7 Z309 7)⟩,⟨Z1222,(R Z4975 u117 117),Z1222,Z1222⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5551 u107 107) u109 109),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 Z3197 126),(R Z6448 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4352,(R Z7199 u80 80),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1485,(R (R Z5102 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3413,(R Z6708 u55 55),Z3413,Z3413⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4737 u76 76),(R Z7468 u80 80),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5201 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6014,Z2602,Z2602⟩,⟨Z3613,Z6794,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R Z6937 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R (R Z4871 u76 76) u107 107),(R Z7739 u28 28),Z1038⟩,⟨(R Z1867 u104 104),Z5432,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6294 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4134 u20 20) u84 84),(R Z7085 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1282 u90 90),(R (R Z5017 u106 106) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2154 46),(R (R Z5609 u106 106) u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3244,Z6508,Z3244,Z3244⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4452,Z7244,(R (R Z544 u76 76) u107 107)⟩,⟨Z1554,(R (R Z5126 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2423,(R Z5788 u106 106),Z2423,Z2423⟩,⟨Z3447,(R Z6730 u55 55),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z7520,(R u71 Z746 71)⟩,⟨Z1737,(R Z5258 u106 106),Z1737,Z1737⟩,⟨Z2644,(R Z6062 u28 28),Z2644,Z2644⟩,⟨Z3647,Z6820,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,Z6852,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z7591 u28 28),(R u1 Z823 1)⟩,⟨Z1788,(R Z5308 u117 117),Z1788,Z1788⟩,⟨Z2669,Z6124,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3995 u76 76),(R Z6992 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,(R (R (R Z4912 u20 20) u84 84) u107 107),Z7791,Z1104⟩,⟨(R u46 (R u40 Z1935 40) 46),(R Z5474 u107 107),(R u46 (R u40 Z1935 40) 46),(R u46 (R u40 Z1935 40) 46)⟩,⟨(R u57 Z3032 57),(R Z6364 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4182 u20 20) u84 84),Z7138,(R u1 Z398 1)⟩,⟨Z1381,(R (R Z5066 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2250,(R (R Z5664 u106 106) u109 109),Z2250,Z2250⟩,⟨Z3321,Z6576,Z3321,Z3321⟩⟩,⟨⟨Z615,(R Z4562 u106 106),Z7287,Z615⟩,⟨Z1598,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1598,Z1598⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z5837 u109 109),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3527,Z6752,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,Z6885,(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R Z4819 u76 76),(R Z7659 u55 55),(R Z885 u20 20)⟩,⟨Z1822,(R Z5371 u90 90),Z1822,Z1822⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6176 u80 80),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z291,(R (R Z4052 u20 20) u84 84),(R Z7038 u80 80),Z291⟩,⟨(R u7 Z1132 7),(R Z4941 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z5511 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3114,(R Z6410 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z446,(R (R Z4275 u90 90) u106 106),Z7177,Z446⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5713 u106 106) u117 117),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3372,Z6646,Z3372,Z3372⟩⟩,⟨⟨Z654,Z4654,(R (R Z7413 u28 28) u80 80),Z654⟩,⟨(R Z1653 u80 80),(R (R Z5173 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2560,Z5984,Z2560,Z2560⟩,⟨Z3572,Z6772,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,Z6906,(R u65 Z65 65)⟩,⟨(R Z942 u20 20),(R Z4857 u76 76),Z7705,(R Z942 u20 20)⟩,⟨Z1846,(R (R Z5395 u90 90) u109 109),Z1846,Z1846⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z6240,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4104,(R Z7067 u55 55),(R u7 Z315 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z4987 u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2086 57),(R Z5560 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),Z6460,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z500,Z4380,Z7211,Z500⟩,⟨Z1496,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1496,Z1496⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5762 u106 106) u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3422,Z6714,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R Z4744 u76 76),(R Z7484 u80 80),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5214 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6024,Z2610,Z2610⟩,⟨Z3617,Z6799,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R Z6942 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R (R Z4876 u76 76) u109 109),(R Z7746 u28 28),Z1047⟩,⟨Z1879,Z5438,Z1879,Z1879⟩,⟨(R u121 Z2959 121),(R Z6308 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4146 u20 20) u84 84),(R Z7097 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5022 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2198,(R (R Z5617 u107 107) u109 109),Z2198,Z2198⟩,⟨Z3255,Z6526,Z3255,Z3255⟩⟩,⟨⟨Z550,(R Z4474 u106 106),(R Z7249 u28 28),Z550⟩,⟨Z1566,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1566,Z1566⟩,⟨Z2435,(R (R Z5794 u107 107) u109 109),Z2435,Z2435⟩,⟨Z3471,Z6734,Z3471,Z3471⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4763 u20 20) u76 76) u84 84),Z7531,(R Z754 u80 80)⟩,⟨Z1750,(R Z5270 u106 106),Z1750,Z1750⟩,⟨Z2649,Z6074,Z2649,Z2649⟩,⟨Z3663,Z6827,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,Z6861,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z4794 u76 76) u90 90),(R (R Z7596 u28 28) u55 55),(R u65 Z840 65)⟩,⟨Z1792,(R Z5326 u90 90),Z1792,Z1792⟩,⟨(R u56 Z2678 56),Z6136,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4010 u76 76) u106 106),(R Z6999 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R (R Z4916 u20 20) u84 84),Z7819,Z1113⟩,⟨Z1957,(R Z5481 u109 109),Z1957,Z1957⟩,⟨(R u121 Z3048 121),Z6374,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4188 u20 20) u84 84),Z7146,(R u65 Z418 65)⟩,⟨Z1388,(R (R Z5071 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2254,(R Z5671 u106 106),Z2254,Z2254⟩,⟨Z3327,Z6596,Z3327,Z3327⟩⟩,⟨⟨Z623,(R Z4583 u106 106),(R (R Z7297 u28 28) u80 80),Z623⟩,⟨(R Z1604 u87 87),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2507,(R Z5871 u117 117),Z2507,Z2507⟩,⟨Z3534,Z6756,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,Z6889,(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4831 u76 76),Z7674,(R (R Z911 u84 84) u90 90)⟩,⟨Z1826,(R (R Z5375 u90 90) u106 106),Z1826,Z1826⟩,⟨(R u126 Z2815 126),Z6192,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,Z4064,Z7044,Z295⟩,⟨(R u7 Z1143 7),(R Z4950 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5520,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3118,Z6420,Z3118,Z3118⟩⟩,⟨⟨Z459,(R Z4294 u90 90),Z7186,Z459⟩,⟨Z1464,(R (R Z5089 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u46 Z2297 46),(R Z5725 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3378,Z6664,Z3378,Z3378⟩⟩,⟨⟨Z663,Z4666,(R (R Z7444 u28 28) u80 80),Z663⟩,⟨(R Z1658 u80 80),(R (R Z5182 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2584 u58 58),(R Z5992 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3591,(R Z6782 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z6920,(R u65 Z69 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4862 u76 76) u106 106),Z7719,(R (R Z966 u84 84) u87 87)⟩,⟨Z1853,(R (R Z5413 u90 90) u117 117),Z1853,Z1853⟩,⟨(R u57 Z2946 57),(R Z6256 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4123 u20 20) u84 84),(R (R Z7072 u28 28) u80 80),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),Z5005,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2105,Z5587,Z2105,Z2105⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6484,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z515,(R Z4392 u109 109),Z7220,Z515⟩,⟨(R u126 Z1530 126),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2370 46),(R (R Z5767 u106 106) u109 109),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3428,Z6718,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4750 u76 76),Z7492,(R u7 Z716 7)⟩,⟨Z1712,(R Z5225 u106 106),Z1712,Z1712⟩,⟨Z2623,Z6032,Z2623,Z2623⟩,⟨Z3633,Z6809,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3895 u76 76),(R Z6961 u28 28),(R Z164 u20 20)⟩,⟨(R Z1074 u117 117),(R (R Z4882 u76 76) u109 109),(R Z7757 u28 28),(R Z1074 u117 117)⟩,⟨Z1897,(R Z5454 u106 106),Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z6328 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7118 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1365 u28 28),(R (R Z5032 u109 109) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z5626 u109 109),Z2207,Z2207⟩,⟨Z3260,(R Z6538 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z557,(R Z4482 u109 109),(R Z7255 u28 28),Z557⟩,⟨Z1572,(R (R Z5136 u20 20) u84 84),Z1572,Z1572⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z5801 u107 107),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3489,(R Z6738 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z771,(R (R Z4768 u76 76) u90 90),Z7539,Z771⟩,⟨(R Z1759 u106 106),(R Z5276 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2656,Z6094,Z2656,Z2656⟩,⟨Z3690,Z6835,Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38830 ok38830)
