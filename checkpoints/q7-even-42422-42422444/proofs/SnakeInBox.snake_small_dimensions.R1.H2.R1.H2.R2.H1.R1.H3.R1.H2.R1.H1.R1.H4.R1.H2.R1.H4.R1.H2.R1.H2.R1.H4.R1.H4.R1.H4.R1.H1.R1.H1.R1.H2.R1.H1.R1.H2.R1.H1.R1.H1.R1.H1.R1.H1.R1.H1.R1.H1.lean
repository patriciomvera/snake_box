import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138794) (lf 127554489745446) (lf 90117)) (node (lf 1035923583015338118) (lf 8486511165991677591580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 1117018059967332410) (lf 16040845519) (lf 16040845519)) (node (lf 141303956299961) (lf 2056376) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1400971) (lf 117656804786262) (lf 8560226109981379395658) (lf 1400971)) (node (lf 864788446912544912) (lf 123158724870216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321755) (lf 1008918474234003532) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 8191237149027105013768) (lf 3293463) (lf 3293463))) (node (node (lf 12013756563) (lf 963875879145439256) (lf 12013756563) (lf 12013756563)) (node (lf 141300197695665) (lf 8486367059599694495788) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930162520133) (lf 138002668888144) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375445) (lf 127552744914956) (lf 3375445) (lf 3375445))) (node (node (lf 6375596055) (lf 8486276978811053899804) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874249) (lf 112157702848566) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194637) (lf 1130496975293464602) (lf 7584194637) (lf 7584194637)) (node (lf 3408255) (lf 7010483408616565243930) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597575) (lf 1116987274916986924) (lf 7453340386469849055280) (lf 1597575)) (node (lf 33538393350187) (lf 117659287601196) (lf 33538393350187) (lf 33538393350187)) (node (lf 1008921229322190992) (lf 1008911876761583680) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105581) (lf 138002668585030) (lf 2105581) (lf 2105581))) (node (node (lf 7527046286980775231620) (lf 85765531074584) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503578662) (lf 14227816532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008927826794610844) (lf 116555749474388) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227943) (lf 747674506507747340) (lf 3227943) (lf 3227943))) (node (node (lf 86871553228934) (lf 112157702848536) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161633475) (lf 9150539918246993887276) (lf 14161633475) (lf 14161633475)) (node (lf 1062975421309026468) (lf 9127763976) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375457) (lf 936836688792256532) (lf 3375457) (lf 3375457))) (node (node (lf 53330676293661) (lf 918820090991296540) (lf 53330676293661) (lf 53330676293661)) (node (lf 113813212455107) (lf 1026943867054456886) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454063665) (lf 1130507970812559392) (lf 62129454063665) (lf 62129454063665)) (node (lf 9328607256) (lf 909811792090808346) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 4630683653) (lf 112159514787898) (lf 15570763880) (lf 4630683653)) (node (lf 130303739076749) (lf 15301640246) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509879364) (lf 963880278936961096) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3318163) (lf 1949813) (lf 3318163) (lf 3318163))) (node (node (lf 1695919) (lf 13690830872) (lf 1695919) (lf 1695919)) (node (lf 4094124061) (lf 15435874394) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 1117010363385987158) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 6125039685380314759180) (lf 3391803) (lf 3391803))) (node (node (lf 85232590957989897477251082) (lf 1035951066443415576) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747322053) (lf 1116987273641803820) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 16845471756) (lf 1908841) (lf 1908841)) (node (lf 3506539) (lf 13959299092) (lf 3506539) (lf 3506539))) (node (node (lf 1008911880453079184) (lf 9150449837458353291292) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827939107644646129676) (lf 105560632983610) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 1130507971215212582) (lf 2023651) (lf 2023651)) (node (lf 918820095219302428) (lf 12349341728) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1122313) (lf 109960491778120) (lf 1044942872669372484) (lf 1122313)) (node (lf 16040468655) (lf 16643981370) (lf 16040468655) (lf 16040468655)) (node (lf 135254830145746) (lf 1117002666804592712) (lf 135254830145746) (lf 135254830145746)) (node (lf 3260685) (lf 84671522357256) (lf 3260685) (lf 3260685))) (node (node (lf 14026940557) (lf 94565516541976) (lf 14026940557) (lf 14026940557)) (node (lf 105565935485086) (lf 917610) (lf 105565935485086) (lf 105565935485086)) (node (lf 1013431976714698912) (lf 123152819372128) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162439) (lf 1071950179198124044) (lf 3162439) (lf 3162439))) (node (node (lf 85837127663781805736280076) (lf 10469720092) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 105559156588598) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093924) (lf 1130488178931875862) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424633) (lf 12349259798) (lf 3424633) (lf 3424633))) (node (node (lf 1351717) (lf 954848888949997596) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 963886874261880890) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147479) (lf 1130525563669954602) (lf 8121147479) (lf 8121147479)) (node (lf 12886040640) (lf 93469494558756) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 8560081977201117233194) (lf 286739)) (node (lf 58827831877675) (lf 1026906484061798428) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 7896107289032050409536) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153058410315186360) (lf 1130514569895690302) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 80999653353768227677749252) (lf 9329000538) (lf 122059750096976) (lf 80999653353768227677749252)) (node (lf 105564995960976) (lf 13422690376) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321749) (lf 9150611993433217990732) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 1044909887320539144) (lf 3293467) (lf 3293467))) (node (node (lf 10182728842672787832836) (lf 105560230330392) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1153027620231119024) (lf 8412616112101741101100) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678058756990325784612) (lf 1130485978969063432) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490133) (lf 10066509844) (lf 3490133) (lf 3490133))) (node (node (lf 12819112095) (lf 85765799723036) (lf 12819112095) (lf 12819112095)) (node (lf 128106595131529) (lf 116555346772022) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 1130511268944838682) (lf 7315497005) (lf 7315497005)) (node (lf 3539327) (lf 747682205236772890) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335443) (lf 112159514787894) (lf 11811733552) (lf 1335443)) (node (lf 33538393350181) (lf 126455380754476) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107603027) (lf 8412634141893413404744) (lf 6107603027) (lf 6107603027)) (node (lf 7986733119) (lf 16846274630) (lf 7986733119) (lf 7986733119))) (node (node (lf 1187975) (lf 954848888546885656) (lf 1187975) (lf 1187975)) (node (lf 34638710399019) (lf 14227947604) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510338135) (lf 9150593983432754987092) (lf 6510338135) (lf 6510338135)) (node (lf 3244331) (lf 909804095509004300) (lf 3244331) (lf 3244331))) (node (node (lf 18143619768341) (lf 116555346771992) (lf 18143619768341) (lf 18143619768341)) (node (lf 46734412161093) (lf 1026915279752085548) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 138004682309640) (lf 65427854647335) (lf 65427854647335)) (node (lf 3514795) (lf 792726996127137812) (lf 3514795) (lf 3514795))) (node (node (lf 87046200935750735069642768) (lf 85769020981276) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112163810721930) (lf 125351842578486) (lf 112163810721930) (lf 112163810721930)) (node (lf 13577312604388730732592) (lf 10738376736) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 117656804573208) (lf 114359544709146) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 13221568645) (lf 7114014731) (lf 1071964476204941374) (lf 13221568645)) (node (lf 1062944631225090188) (lf 16643981366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120960574963908) (lf 109958277054536) (lf 120960574963908) (lf 120960574963908)) (node (lf 3514795) (lf 630578715964833800) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 15033171992) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 123152416637018) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522875) (lf 7453205258689818394636) (lf 3522875) (lf 3522875))) (node (node (lf 711654513434574986) (lf 125351842578456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571875973) (lf 116553870164022) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 137999044263956) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408241) (lf 130856782643220) (lf 3408241) (lf 3408241))) (node (node (lf 2885984291) (lf 8265042150715703230492) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082829) (lf 963880277192015930) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 1130517866820010022) (lf 2056403) (lf 2056403)) (node (lf 11543085063) (lf 8560172043696106668064) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 9740205143287027277830) (lf 1008918473160097803) (lf 114362363281476) (lf 9740205143287027277830)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (node (lf 135254830145686) (lf 954875278302806092) (lf 135254830145686) (lf 135254830145686)) (node (lf 3211535) (lf 8191075019440519381000) (lf 3211535) (lf 3211535))) (node (node (lf 11879587985) (lf 109955995058200) (lf 11879587985) (lf 11879587985)) (node (lf 35738356162593) (lf 1008900880973873196) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214430625952) (lf 125351842627684) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3293511) (lf 12349177868) (lf 3293511) (lf 3293511))) (node (node (lf 120957017759898) (lf 10469851164) (lf 120957017759898) (lf 120957017759898)) (node (lf 98531217821735768226848774) (lf 105560230330422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930564976683) (lf 138001058545686) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539321) (lf 8560172038198548529174) (lf 3539321) (lf 3539321))) (node (node (lf 11611185315) (lf 954848890426392604) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 116555749425210) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 855780694075883568) (lf 974903) (lf 974903)) (node (lf 14362001415) (lf 8560081973902582349860) (lf 14362001415) (lf 14362001415))))) (node (node (node (node (lf 1106053) (lf 94561892663307) (lf 11409080362) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 1116978477548781596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298454544) (lf 8265060184905422045248) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958525) (lf 1130531062570352702) (lf 958525) (lf 958525))) (node (node (lf 112711552868493) (lf 123154631311456) (lf 127558247841886) (lf 112711552868493)) (node (lf 1466531) (lf 13690945612) (lf 1466531) (lf 1466531)) (node (lf 6241820701) (lf 1117004865827848268) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 114358336749576) (lf 3178785) (lf 3178785))) (node (node (lf 1237015) (lf 963880277192015896) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 7822338316140471222316) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 1130494775062216712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 855768595756695572) (lf 3359067) (lf 3359067))) (node (node (lf 14966579355) (lf 954848888547098652) (lf 14966579355) (lf 14966579355)) (node (lf 1044949476249731208) (lf 1008923970718318646) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307430383788) (lf 16845586458) (lf 130307430383788) (lf 130307430383788)) (node (lf 85771235328024) (lf 792718201510559770) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1089541) (lf 9329000502) (lf 15973351472) (lf 1089541)) (node (lf 97318390292645) (lf 475190) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586579) (lf 8265096218100487585864) (lf 6107586579) (lf 6107586579)) (node (lf 25636356158) (lf 138004682850378) (lf 25636356158) (lf 25636356158))) (node (node (lf 1302667) (lf 85769020735512) (lf 1302667) (lf 1302667)) (node (lf 32439015923739) (lf 123159664394326) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 117655261102166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 82472767504396) (lf 3178801) (lf 3178801))) (node (node (lf 1261025489527685140) (lf 1008923970718318616) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 97926090784102505085681668) (lf 1008900882047959084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 1130493675819008012) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457381) (lf 909831583300042772) (lf 3457381) (lf 3457381))) (node (node (lf 123708011454623) (lf 7527136358968959959068) (lf 123708011454623) (lf 123708011454623)) (node (lf 51132727140427) (lf 918839882200645690) (lf 51132727140427) (lf 51132727140427)) (node (lf 974947) (lf 1130496975964553252) (lf 974947) (lf 974947)) (node (lf 9329000472) (lf 6494001599448057430048) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 1105927) (lf 963875882433953856) (lf 114361960628286) (lf 1105927)) (node (lf 3288719399) (lf 14227767354) (lf 3288719399) (lf 3288719399)) (node (lf 14765695172) (lf 1008916275210747976) (lf 14765695172) (lf 14765695172)) (node (lf 3211529) (lf 693629111150739464) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 917528) (lf 3288473609) (lf 3288473609)) (node (lf 34638576148527) (lf 136354475212896) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212113) (lf 125351842578522) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408193) (lf 90169349013516) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 125351036928054) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227529) (lf 138000118136852) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539313) (lf 693636810684973078) (lf 3539313) (lf 3539313))) (node (node (lf 12013838499) (lf 9150485866255372320796) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 109958276907066) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 1130500274902138922) (lf 1728691) (lf 1728691)) (node (lf 1105974) (lf 114359947362336) (lf 1105974) (lf 1105974)))) (node (node (node (lf 109960357789828) (lf 1117004867103031372) (lf 127556503011396) (lf 109960357789828)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 963882477960216652) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326223) (lf 96766150443016) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 109955995090968) (lf 1543675923) (lf 1543675923)) (node (lf 1441187618913386528) (lf 918828887084318764) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7181492323) (lf 1117019159479058534) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 8560145011103226118156) (lf 3195211) (lf 3195211))) (node (node (lf 2214846491) (lf 774704901707366428) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 109957203165238) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630362445917274154) (lf 1130517865746268182) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3391869) (lf 111060741341206) (lf 3391869) (lf 3391869))) (node (node (lf 15369347237) (lf 963856089681149980) (lf 15369347237) (lf 15369347237)) (node (lf 5302214727) (lf 123151745499194) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 1130514568956166192) (lf 16712130791) (lf 16712130791)) (node (lf 737291) (lf 11006427172) (lf 737291) (lf 737291))))) (node (node (node (node (lf 1597573) (lf 963864887317676076) (lf 15973302314) (lf 1597573)) (node (lf 94569476931722) (lf 105564659515436) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085524113) (lf 1026926274868363328) (lf 123709085524113) (lf 123709085524113)) (node (lf 1711431637323710524) (lf 16845930564) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6346382602072256233604) (lf 136348770959466) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1507506) (lf 13691076684) (lf 1507506) (lf 1507506)) (node (lf 15101304989) (lf 963886876006727764) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 127552476479496) (lf 3195173) (lf 3195173))) (node (node (lf 84023517438318590189256710) (lf 109958679560216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 918828889500385324) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 1130507969201946632) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 765699900402040852) (lf 3490139) (lf 3490139))) (node (node (lf 1318945) (lf 85769423601692) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 125351037190198) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040706222) (lf 1130494776672829472) (lf 16040706222) (lf 16040706222)) (node (lf 94567060045848) (lf 882790194058133530) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 4630585349) (lf 105557411708939) (lf 13154844740) (lf 4630585349)) (node (lf 130303739125901) (lf 14227767350) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 9150539933640156676168) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 138004682899536) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 442392) (lf 1433735) (lf 1433735)) (node (lf 11584825526706189451290) (lf 14362214486) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123160269340830) (lf 9150593984532266614870) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408183) (lf 693631313126834188) (lf 3408183) (lf 3408183))) (node (node (lf 50031738740763) (lf 123151745499160) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571876035) (lf 9150611975841031946284) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071984270166999206) (lf 1130507969470382092) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359083) (lf 114354578571284) (lf 3359083) (lf 3359083))) (node (node (lf 864779649745649808) (lf 8412580074508629049372) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 59928820162629) (lf 1008911876090232890) (lf 59928820162629) (lf 59928820162629)) (node (lf 811059) (lf 1130525563267301412) (lf 811059) (lf 811059)) (node (lf 10469212171) (lf 8191147090228696973344) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 581639) (lf 105560230330379) (lf 15973466174) (lf 581639)) (node (lf 4228243495) (lf 15301640250) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 9150611991234194735176) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 82472499068936) (lf 3326217) (lf 3326217))) (node (node (lf 5436219409) (lf 900814488306286616) (lf 5436219409) (lf 5436219409)) (node (lf 96111964126363120197550110) (lf 136354743648356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490593) (lf 136347495825498) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522881) (lf 7453250294686092181516) (lf 3522881) (lf 3522881))) (node (node (lf 18143888187405) (lf 109961632350236) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670170696942895236) (lf 900825483422728246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608659657) (lf 138002668584980) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506547) (lf 738672806958759958) (lf 3506547) (lf 3506547))) (node (node (lf 15235080355) (lf 8412634117704157593628) (lf 15235080355) (lf 15235080355)) (node (lf 121509793800333) (lf 963882476215304250) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 138000118366250) (lf 958549) (lf 958549)) (node (lf 475147) (lf 1071978767843049504) (lf 475147) (lf 475147)))) (node (node (node (lf 352267) (lf 1008923973335646294) (lf 1044949469739221062) (lf 352267)) (node (lf 11215908654132681342992) (lf 112163608428616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765570287955625000986) (lf 112157300310092) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162391) (lf 882780298453483528) (lf 3162391) (lf 3162391))) (node (node (lf 5570256915) (lf 7114014744) (lf 5570256915) (lf 5570256915)) (node (lf 106115691323553) (lf 94565114003500) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 137999045009434) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 111060070252556) (lf 3457357) (lf 3457357))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 954875276826345526) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742821) (lf 138004682424342) (lf 7315742821) (lf 7315742821)) (node (lf 3506557) (lf 127553416003606) (lf 3506557) (lf 3506557))) (node (node (lf 10846928735012479320070) (lf 85769021243420) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966989007) (lf 123152819290170) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 138004682637360) (lf 2039929) (lf 2039929)) (node (lf 15301959780) (lf 8560145025396877279270) (lf 15301959780) (lf 15301959780)))))) (node (node (node (node (node (lf 155653) (lf 1106032) (lf 15973269542) (lf 155653)) (node (lf 126455045701766) (lf 1008892085552283676) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 7517061178) (lf 1712209) (lf 1712209)) (node (lf 136905775456441) (lf 1130511271360757822) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1663115) (lf 1117010364392734806) (lf 127556905664586) (lf 1663115)) (node (lf 105564995961004) (lf 125357748158536) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869909) (lf 9150593979034708475980) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 8560172030501967134728) (lf 3490073) (lf 3490073))) (node (node (lf 14161240211) (lf 105559156588568) (lf 14161240211) (lf 14161240211)) (node (lf 141300197695649) (lf 864785693971841068) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731139018789) (lf 16846274677) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 15973056524) (lf 3391829) (lf 3391829))) (node (node (lf 6375858207) (lf 774704904928591900) (lf 6375858207) (lf 6375858207)) (node (lf 12101532530700077023300) (lf 1117004865827602486) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7584194605) (lf 1130500273828397082) (lf 7584194605) (lf 7584194605)) (node (lf 3441023) (lf 720660607472500762) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1204363) (lf 3892756491) (lf 104465416306736) (lf 1204363)) (node (lf 26941055131661) (lf 11543461932) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 1008911877164236864) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105565) (lf 2056262) (lf 2105565) (lf 2105565))) (node (node (lf 139275) (lf 864776894657298456) (lf 139275) (lf 139275)) (node (lf 11437512784544503578646) (lf 123159530176596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 1117009263874228308) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 765688905285664780) (lf 3309863) (lf 3309863))) (node (node (lf 963857191810515078) (lf 1117004865827602456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235375299) (lf 8412679162496524402732) (lf 15235375299) (lf 15235375299)) (node (lf 1062977070777794724) (lf 16845438984) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3408225) (lf 10737680404) (lf 3408225) (lf 3408225))) (node (node (lf 53328528744465) (lf 963856087936090140) (lf 53328528744465) (lf 53328528744465)) (node (lf 927853687049044106) (lf 123152819290166) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657386792527921232) (lf 137999447277600) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 105562176487448) (lf 936833390257684506) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 4630814725) (lf 117653516009483) (lf 1949880) (lf 4630814725)) (node (lf 792728653582860428) (lf 15435874358) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308438262509879316) (lf 9150548940839411433544) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3350935) (lf 2056430) (lf 3350935) (lf 3350935))) (node (node (lf 7600842271574581133446) (lf 14227767320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362575917) (lf 868442) (lf 4362575917) (lf 4362575917)) (node (lf 53332690051153) (lf 1117010363386036310) (lf 53332690051153) (lf 53332690051153)) (node (lf 3440955) (lf 6272613637970259607564) (lf 3440955) (lf 3440955))) (node (node (lf 85232590957989897410068490) (lf 123152416636952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 1116987273641852972) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 999876090942701580) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539307) (lf 1044949469739221012) (lf 3539307) (lf 3539307))) (node (node (lf 1008911880453062800) (lf 7527172387765978988572) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100344827939109294114897932) (lf 1116998268757737530) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023635) (lf 1130511269750145062) (lf 2023635) (lf 2023635)) (node (lf 1026906486276390940) (lf 7453340377673756033056) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 9739988966106397196292) (lf 963882479503720524) (lf 7674755369545411149892) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (node (lf 122060220809366) (lf 1117002666804641864) (lf 122060220809366) (lf 122060220809366)) (node (lf 3293453) (lf 8559982879317617229832) (lf 3293453) (lf 3293453))) (node (node (lf 10805715081) (lf 1116987273641295896) (lf 10805715081) (lf 10805715081)) (node (lf 105565935485086) (lf 16643981418) (lf 105565935485086) (lf 105565935485086)) (node (lf 1153045214564941984) (lf 1117015860944175200) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211591) (lf 7010555458514021908492) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397517) (lf 123155772080156) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 1008911876090232886) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541542600) (lf 1130491477466808342) (lf 128108541542600) (lf 128108541542600)) (node (lf 3449251) (lf 104463671476246) (lf 3449251) (lf 3449251))) (node (node (lf 1315075282931302404) (lf 8265096193911231774748) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8707854109071898132620) (lf 116554273030202) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 1130531061228175402) (lf 8121147447) (lf 8121147447)) (node (lf 13422878792) (lf 8560054952304818077732) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 548883) (lf 16644137080) (lf 12349423658) (lf 548883)) (node (lf 58827831894059) (lf 1026906484464451612) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 8412616123096857378880) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754200477880) (lf 1130517868430622782) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 81000833945388945089052676) (lf 7516930059) (lf 127557308317776) (lf 81000833945388945089052676)) (node (lf 105564995944592) (lf 136352864600136) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321741) (lf 1035940071595622476) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 7674755336560062316552) (lf 3375389) (lf 3375389))) (node (node (lf 83418980732527781374738436) (lf 105560632983576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1153027620231119008) (lf 900814490588217388) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 107598678076773038304034852) (lf 1130488177992351752) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359063) (lf 720660604922314772) (lf 3359063) (lf 3359063))) (node (node (lf 14966595743) (lf 864776894657511452) (lf 14966595743) (lf 14966595743)) (node (lf 128107132035209) (lf 116555749425206) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676941) (lf 137999044624410) (lf 15906676941) (lf 15906676941)) (node (lf 9059893259) (lf 7010528444612839030810) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1597587) (lf 6040240139) (lf 114361021104176) (lf 1597587)) (node (lf 26941055082509) (lf 11543593004) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933443) (lf 918844282663174216) (lf 5704933443) (lf 5704933443)) (node (lf 25636552798) (lf 1130517869235929162) (lf 25636552798) (lf 25636552798))) (node (node (lf 1302673) (lf 963856087935844376) (lf 1302673) (lf 1302673)) (node (lf 33539064422427) (lf 14227996756) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087639) (lf 9150611997831264501844) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 9395404812) (lf 3309867) (lf 3309867))) (node (node (lf 13745439023113) (lf 116555749425176) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530505183301) (lf 94565114265644) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238713586335814) (lf 137998104690700) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3375461) (lf 11811553300) (lf 3375461) (lf 3375461))) (node (node (lf 87046201075363972919820304) (lf 85769423634460) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113263322349706) (lf 1117018059967332406) (lf 113263322349706) (lf 113263322349706)) (node (lf 958563) (lf 1130525562998865952) (lf 958563) (lf 958563)) (node (lf 123154362794008) (lf 8560226083593100328986) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 11074117765) (lf 9329000506) (lf 12751257662) (lf 11074117765)) (node (lf 1062946280693858444) (lf 12885426234) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14765695186) (lf 109958679707720) (lf 14765695186) (lf 14765695186)) (node (lf 3547567) (lf 5682227753418909384712) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 15301640216) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 126458870415456) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348640) (lf 123152819290202) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277119) (lf 7674566187574735667212) (lf 3277119) (lf 3277119))) (node (node (lf 86871888846986) (lf 1117018059967332376) (lf 86871888846986) (lf 86871888846986)) (node (lf 125908377247941) (lf 117653516009526) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243913) (lf 137999446966292) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441009) (lf 130857453813780) (lf 3441009) (lf 3441009))) (node (node (lf 2886000675) (lf 8412616103305648078876) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871749) (lf 109957203165242) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056371) (lf 16845684774) (lf 2056371) (lf 2056371)) (node (lf 11543830572) (lf 909815090625691680) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 79174032212100) (lf 112157300195339) (lf 8191291225207982391364) (lf 79174032212100)) (node (lf 16040452263) (lf 12885639232) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 954875278705459276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 90169080578056) (lf 3244303) (lf 3244303))) (node (node (lf 14027071633) (lf 6040240152) (lf 14027071633) (lf 14027071633)) (node (lf 1441187619047702576) (lf 1116987273641377836) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1859683) (lf 1117018059967381604) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 999900281742016524) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489084556) (lf 10469900316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 1116998268757737526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 1130507970141470742) (lf 58830516477995) (lf 58830516477995)) (node (lf 3187075) (lf 936831191234428950) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565667) (lf 9150539909450900865052) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1117009263874179130) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 1130507971886301232) (lf 7986798679) (lf 7986798679)) (node (lf 14362402902) (lf 855774093852000292) (lf 14362402902) (lf 14362402902))))) (node (node (node (node (lf 1138821) (lf 864785690750451723) (lf 111062083518506) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 1116978477548830748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461164236816) (lf 918839884616663104) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 893021) (lf 138004682752062) (lf 893021) (lf 893021))) (node (node (lf 95118293049477) (lf 123152819290123) (lf 15973728350) (lf 95118293049477)) (node (lf 1466515) (lf 123158993305676) (lf 1466515) (lf 1466515)) (node (lf 6241755165) (lf 1117004865827897420) (lf 6241755165) (lf 6241755165)) (node (lf 3211553) (lf 8191291192222633558024) (lf 3211553) (lf 3211553))) (node (node (lf 47830836387863) (lf 1008916274136809496) (lf 47830836387863) (lf 47830836387863)) (node (lf 4765294659) (lf 918828888023990316) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1130496974085505032) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391835) (lf 84667093172244) (lf 3391835) (lf 3391835))) (node (node (lf 12819095703) (lf 85767947206684) (lf 12819095703) (lf 12819095703)) (node (lf 127556839309448) (lf 1035945568885194806) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040902862) (lf 1130525562596212762) (lf 16040902862) (lf 16040902862)) (node (lf 1105944) (lf 101165405093914) (lf 1105944) (lf 1105944)))) (node (node (node (lf 872488965) (lf 9060614198) (lf 12752191550) (lf 872488965)) (node (lf 97318390292621) (lf 12885426230) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 8412670170690432434248) (lf 14430150867) (lf 14430150867)) (node (lf 17249018081) (lf 13959602256) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433739) (lf 85769423388696) (lf 1433739) (lf 1433739)) (node (lf 11584834534455804051498) (lf 125358687682646) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025162911) (lf 1117010363385856086) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211569) (lf 6125012663782550487052) (lf 3211569) (lf 3211569))) (node (node (lf 1261025489527668744) (lf 1026938369496236056) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 97926681079912863791333380) (lf 9150593961442522431532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 1130494775330652172) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506533) (lf 12751192084) (lf 3506533) (lf 3506533))) (node (node (lf 106113677893777) (lf 7896071240443822080028) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388921869) (lf 954868679756480570) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 1130500274499485732) (lf 974931) (lf 974931)) (node (lf 9060614168) (lf 8191120068630932701216) (lf 9060614168) (lf 9060614168)))) (node (node (node (lf 73735) (lf 963875879145439243) (lf 8560226103384309628990) (lf 73735)) (node (lf 4228259887) (lf 14362001466) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 9150593976835685220424) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 720650709317615624) (lf 3227913) (lf 3227913))) (node (node (lf 5435957257) (lf 16643981336) (lf 5435957257) (lf 5435957257)) (node (lf 4228341815) (lf 126459138850916) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212065) (lf 1117018059967332442) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440961) (lf 8560027917512914272268) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236565) (lf 10469425180) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167502018) (lf 126450682773558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 138001460477972) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 6493974572352735019030) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 7822338307344378200092) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 109958679560250) (lf 130306155323589) (lf 130306155323589)) (node (lf 1126035161941164210) (lf 138001058709546) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 442379) (lf 1071971071261540384) (lf 442379) (lf 442379)))) (node (node (node (lf 109960827576454) (lf 963886877550231636) (lf 8560289157077627813956) (lf 109960827576454)) (node (lf 62125695688749) (lf 12885770304) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232909905947) (lf 9150548943038434689100) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 855785093397463048) (lf 3195157) (lf 3195157))) (node (node (lf 1812111379) (lf 112155286781976) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389105) (lf 963864884029112364) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 136347495825514) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 1071961174314565644) (lf 3342667) (lf 3342667))) (node (node (lf 2214846487) (lf 7084324429206577840156) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 1026930672914726966) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355929156955920744490) (lf 10067288086) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3416479) (lf 114359276273686) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 9150548916650155622428) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 7114276922) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 1130517867491098672) (lf 16712130775) (lf 16712130775)) (node (lf 1138778) (lf 114360215797796) (lf 1138778) (lf 1138778))))) (node (node (node (node (lf 1138823) (lf 94564040146955) (lf 855785096081817648) (lf 1138823)) (node (lf 95668988559498) (lf 109962706092076) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008921229322191048) (lf 105560633196608) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105595) (lf 1130525565414785092) (lf 2105595) (lf 2105595))) (node (node (lf 7526974222789667537028) (lf 136348502524016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1458340) (lf 13691125836) (lf 1458340) (lf 1458340)) (node (lf 14832804045) (lf 9150548947436481200212) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 15973023752) (lf 3227941) (lf 3227941))) (node (node (lf 84023517546408279848181766) (lf 1117002666804314136) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13624713411) (lf 9150503889449974857772) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040516) (lf 137997836664840) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211615) (lf 855771894291628052) (lf 3211615) (lf 3211615))) (node (node (lf 35736342732825) (lf 1116978477548355612) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979639883) (lf 7114276918) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 1130496975696117792) (lf 131407076245678) (lf 131407076245678)) (node (lf 94560952975371) (lf 7674728324857902694426) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1409392645) (lf 105562444922938) (lf 1507398) (lf 1409392645)) (node (lf 97318390243469) (lf 14362001462) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 963880277460566088) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 16846143582) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 475160) (lf 1695879) (lf 1695879)) (node (lf 11584834533905444192282) (lf 136353804124246) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123160269275294) (lf 1026938370301657174) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 7453178237092054122508) (lf 3424567) (lf 3424567))) (node (node (lf 50031738707987) (lf 7516930072) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 1035922479409578028) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108013067185963174) (lf 137998105100300) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391851) (lf 573460) (lf 3391851) (lf 3391851))) (node (node (lf 1008894837821505680) (lf 8486367050803601473564) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388872717) (lf 1026926274868150330) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 138004682539044) (lf 679987) (lf 679987)) (node (lf 10470121500) (lf 8560081971703559094304) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1122439) (lf 105560632983563) (lf 1071984267414536254) (lf 1122439)) (node (lf 11879702699) (lf 15435874362) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672326) (lf 1035937872975020104) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178765) (lf 5903651732698609958920) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 918828887084204056) (lf 9731940489) (lf 9731940489)) (node (lf 105565935485086) (lf 15435907174) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709890896033) (lf 1026943867457142880) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 93467883945996) (lf 3547567) (lf 3547567))) (node (node (lf 33537319477269) (lf 112160655638556) (lf 33537319477269) (lf 33537319477269)) (node (lf 8412670172895966150788) (lf 918839882200645686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 2056212) (lf 136904835915977) (lf 136904835915977)) (node (lf 3252619) (lf 96767089967126) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 918820093004709916) (lf 12013887651) (lf 12013887651)) (node (lf 130305886822541) (lf 112156226453562) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 1130514568553513002) (lf 2023543) (lf 2023543)) (node (lf 1138746) (lf 1071984265401270304) (lf 1138746) (lf 1138746)))) (node (node (node (lf 614411) (lf 1008923970718318603) (lf 14898937926) (lf 614411)) (node (lf 11216124835161333678096) (lf 116561655005256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12765570287955624935450) (lf 112157702963276) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211543) (lf 7453367386077380771848) (lf 3211543) (lf 3211543))) (node (node (lf 10403111059) (lf 7516667928) (lf 10403111059) (lf 10403111059)) (node (lf 141300197744817) (lf 1116987273641410604) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 137999447662624) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 1071967771384430604) (lf 3490125) (lf 3490125))) (node (node (lf 4228112411) (lf 7895981168451274506268) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874309) (lf 112156226453558) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 1130491477735243802) (lf 7315742797) (lf 7315742797)) (node (lf 3539325) (lf 15973138454) (lf 3539325) (lf 3539325))) (node (node (lf 10847144907794593103878) (lf 85769423896604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 1117015860944044090) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583272) (lf 104465953628222) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 15436144742) (lf 1071961176059396134) (lf 15436144742) (lf 15436144742)))))) (node (node (node (node (node (lf 286725) (lf 1138800) (lf 7010555475006696325162) (lf 286725)) (node (lf 126455515504774) (lf 1008892085954936860) (lf 126455515504774) (lf 126455515504774)) (node (lf 53331750395977) (lf 7527172407557188288576) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956185273) (lf 138001460543550) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1155085) (lf 123151745499147) (lf 1071978770661621834) (lf 1155085)) (node (lf 97318457409680) (lf 126457259802696) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241869901) (lf 1026932872340865100) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 936823494653034504) (lf 3195163) (lf 3195163))) (node (node (lf 945853788618670227) (lf 1026926274868150296) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 141300197630113) (lf 7527172396562072010796) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678076773038304280644) (lf 1130480481410842632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424597) (lf 1071978766500872204) (lf 3424597) (lf 3424597))) (node (node (lf 10805829787) (lf 774704905331245084) (lf 10805829787) (lf 10805829787)) (node (lf 128107132035269) (lf 1008922871206674486) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693645) (lf 138001058578458) (lf 7315693645) (lf 7315693645)) (node (lf 3473791) (lf 87971265249306) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1335435) (lf 105557411676171) (lf 8191210149419573297200) (lf 1335435)) (node (lf 33538124898341) (lf 123156845821996) (lf 33538124898341) (lf 33538124898341)) (node (lf 1008921229187940496) (lf 7822338331533634011208) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941725) (lf 138003608223814) (lf 1941725) (lf 1941725))) (node (node (lf 81605370723245044590002182) (lf 900805692213133336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711688377) (lf 125358553464916) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 8412724220483030745172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 855760899175251980) (lf 3162411) (lf 3162411))) (node (node (lf 117657878806662) (lf 1008922871206674456) (lf 117657878806662) (lf 117657878806662)) (node (lf 1017928978064244931) (lf 963864885371519020) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1892455) (lf 1130525561388253192) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 765702099425329172) (lf 3440993) (lf 3440993))) (node (node (lf 53330676293657) (lf 85767947239452) (lf 53330676293657) (lf 53330676293657)) (node (lf 927853687049044106) (lf 1117015860944044086) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657386792527921200) (lf 1130514567882424352) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 112159246352408) (lf 10335338522) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 9463472261) (lf 9328869434) (lf 107764890763326) (lf 9463472261)) (node (lf 1062946280693907620) (lf 868406) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308438262509764628) (lf 1008916274136957000) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3449251) (lf 138004683014238) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 14362001432) (lf 1187857) (lf 1187857)) (node (lf 4362575901) (lf 917594) (lf 4362575901) (lf 4362575901)) (node (lf 53332690051105) (lf 1026943867054456922) (lf 53332690051105) (lf 53332690051105)) (node (lf 3473723) (lf 7010483400919983849484) (lf 3473723) (lf 3473723))) (node (node (lf 87421711769747) (lf 123152819290136) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377215173) (lf 109955995090998) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 1130525561656688652) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 14898937876) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 7822320292945868685340) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 918844280247222330) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 137999849930790) (lf 2023603) (lf 2023603)) (node (lf 85771235967004) (lf 104464342564896) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 79791760533807327459983364) (lf 112156226453515) (lf 111063828348996) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 112163071557696) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951382) (lf 954875277229064268) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326221) (lf 7453205256490795139080) (lf 3326221) (lf 3326221))) (node (node (lf 11879456905) (lf 3892756504) (lf 11879456905) (lf 11879456905)) (node (lf 12819218590) (lf 16643981424) (lf 12819218590) (lf 12819218590)) (node (lf 9445746397716005126304) (lf 1035953266137808996) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227975) (lf 96766418878476) (lf 3227975) (lf 3227975))) (node (node (lf 121506840682637) (lf 125354795368476) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 1026926274868150326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093896) (lf 1130494776001740822) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473785) (lf 882787995034877974) (lf 3473785) (lf 3473785))) (node (node (lf 10773348923200854310916) (lf 8412670146501176623132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854107422429315212) (lf 1008922871206674490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974951) (lf 138004682588202) (lf 974951) (lf 974951)) (node (lf 13691314252) (lf 7010555471708161441828) (lf 13691314252) (lf 13691314252))))) (node (node (node (node (lf 548899) (lf 94561624227851) (lf 7453340383171314171946) (lf 548899)) (node (lf 90067113590792198824411146) (lf 9150611967044938924060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750363153) (lf 900825486107148352) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905708339384) (lf 16845881406) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 81000834017446539126980612) (lf 136348770959450) (lf 15973613648) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 1035940071998275660) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 111059801817096) (lf 3440925) (lf 3440925))) (node (node (lf 10182981044251920580612) (lf 918844280247222296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1153027620231053472) (lf 900814490990870572) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 128108474425541) (lf 1130491476527284232) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424599) (lf 747682203089190932) (lf 3424599) (lf 3424599))) (node (node (lf 10671579287) (lf 900805692213346332) (lf 10671579287) (lf 10671579287)) (node (lf 127557309112516) (lf 1117009263874179126) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906676909) (lf 1130514567479771162) (lf 15906676909) (lf 15906676909)) (node (lf 117656804573195) (lf 93468823470106) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1597603) (lf 123154362794038) (lf 122057602613296) (lf 1597603)) (node (lf 33538124849165) (lf 11543642156) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107619411) (lf 9150503904843137646664) (lf 6107619411) (lf 6107619411)) (node (lf 25636552766) (lf 16845979722) (lf 25636552766) (lf 25636552766))) (node (node (lf 1433745) (lf 1026906483658555416) (lf 1433745) (lf 1433745)) (node (lf 34638576115755) (lf 136353669906516) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087631) (lf 116555749605460) (lf 6376087631) (lf 6376087631)) (node (lf 3375405) (lf 5682272791614206427148) (lf 3375405) (lf 3375405))) (node (node (lf 18143619768329) (lf 1117009263874179096) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042054213) (lf 94565516918828) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 1130488178260787212) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3391845) (lf 104465953177620) (lf 3391845) (lf 3391845))) (node (node (lf 87046201075363972919787536) (lf 1116978477548388380) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1679437) (lf 1117019159478976566) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 138004682506272) (lf 958547) (lf 958547)) (node (lf 125353654517784) (lf 127553684439066) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 13221601413) (lf 7516667915) (lf 130854634963006) (lf 13221601413)) (node (lf 1433647) (lf 13422362682) (lf 1433647) (lf 1433647)) (node (lf 14295908548) (lf 1117002666804461640) (lf 14295908548) (lf 14295908548)) (node (lf 3383707) (lf 5903588682303826657288) (lf 3383707) (lf 3383707))) (node (node (lf 5435957261) (lf 15435874328) (lf 5435957261) (lf 5435957261)) (node (lf 4362592315) (lf 15033253984) (lf 4362592315) (lf 4362592315)) (node (lf 12986944728738600452128) (lf 1117015860944044122) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 87970325725196) (lf 3350935) (lf 3350935))) (node (node (lf 85772310036618) (lf 7517061144) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747289221) (lf 6040272950) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 137999715434516) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457393) (lf 5903651740395191353366) (lf 3457393) (lf 3457393))) (node (node (lf 11208532131) (lf 900805694495195164) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 1008916274136809530) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 1130525563401519142) (lf 1859795) (lf 1859795)) (node (lf 11543085067) (lf 10737991712) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 900799099506311300) (lf 112159515033676) (lf 8560226106682844512324) (lf 900799099506311300)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (node (lf 52233044189259) (lf 9150539935839179931724) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260687) (lf 91268592222216) (lf 3260687) (lf 3260687))) (node (node (lf 14027202705) (lf 136347495350296) (lf 14027202705) (lf 14027202705)) (node (lf 1441187619047702560) (lf 864785690750566444) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6913040483) (lf 1117018059967430756) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 7453340366678639755276) (lf 3490121) (lf 3490121))) (node (node (lf 120956816408716) (lf 136349911810076) (lf 120956816408716) (lf 120956816408716)) (node (lf 1646665) (lf 918844280247222326) (lf 1646665) (lf 1646665)) (node (lf 1630362445917470794) (lf 137998776188950) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3219847) (lf 10066903062) (lf 3219847) (lf 3219847))) (node (node (lf 15369281699) (lf 8265105201110486532124) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 117653784674362) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 1130511270421233712) (lf 7986798647) (lf 7986798647)) (node (lf 737287) (lf 104464611000356) (lf 737287) (lf 737287))))) (node (node (node (node (lf 1204357) (lf 900814492802809900) (lf 114360618450986) (lf 1204357)) (node (lf 783720904639398026) (lf 11543167020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573321) (lf 963875879414054976) (lf 123709085573321) (lf 123709085573321)) (node (lf 892989) (lf 138001863196740) (lf 892989) (lf 892989))) (node (node (lf 112710479093893) (lf 125351842578443) (lf 15973810280) (lf 112710479093893)) (node (lf 12416606373) (lf 125358016593996) (lf 12416606373) (lf 12416606373)) (node (lf 15101305045) (lf 8265105231896812109908) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 8560226073697495678984) (lf 3244321) (lf 3244321))) (node (node (lf 47832447000599) (lf 1026930672914726936) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 8412634126500250615852) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 1130500272620437512) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440987) (lf 10334978068) (lf 3440987) (lf 3440987))) (node (node (lf 14966579351) (lf 1026906483658768412) (lf 14966579351) (lf 14966579351)) (node (lf 127557309112456) (lf 117655261069366) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040902830) (lf 1130531060154433562) (lf 16040902830) (lf 16040902830)) (node (lf 196619) (lf 12349292570) (lf 196619) (lf 196619)))) (node (node (node (lf 1409359877) (lf 7516635147) (lf 999903583229689918) (lf 1409359877)) (node (lf 95119232770189) (lf 13422362678) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 954873079279550536) (lf 14295916739) (lf 14295916739)) (node (lf 17249018049) (lf 1130525566220091472) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695883) (lf 1116978477548142616) (lf 1695883) (lf 1695883)) (node (lf 11584834534455804051482) (lf 126458199326806) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123160269340878) (lf 8412724221582542372950) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244337) (lf 6272586616372495335436) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 117654858416152) (lf 1269787) (lf 1269787)) (node (lf 112713432342723) (lf 1026915280154820652) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365787996386) (lf 1130496974353940492) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3359079) (lf 936856480001851412) (lf 3359079) (lf 3359079))) (node (node (lf 123708011454621) (lf 864776896402423836) (lf 123708011454621) (lf 123708011454621)) (node (lf 51132458688581) (lf 963875879145439290) (lf 51132458688581) (lf 51132458688581)) (node (lf 974899) (lf 1130507971080994852) (lf 974899) (lf 974899)) (node (lf 136348770959384) (lf 792721500045443104) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 188423) (lf 105559156588555) (lf 122058542137406) (lf 188423)) (node (lf 3154468903) (lf 737338) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 8486529204579442917448) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 9126969352) (lf 3260681) (lf 3260681))) (node (node (lf 3288604689) (lf 94561892663320) (lf 3288604689) (lf 3288604689)) (node (lf 4228341807) (lf 15301689444) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490641) (lf 7517061210) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473729) (lf 7010528436916257636364) (lf 3473729) (lf 3473729))) (node (node (lf 18143888236557) (lf 10469457948) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 7114014774) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 16844898324) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391859) (lf 720658408449245206) (lf 3391859) (lf 3391859))) (node (node (lf 11476983971) (lf 918820091930968092) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 1117002666804314170) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 1130507971483648042) (lf 991349) (lf 991349)) (node (lf 1138742) (lf 122056528871456) (lf 1138742) (lf 1138742)))) (node (node (node (lf 106507) (lf 116557293158484) (lf 13556596806) (lf 106507)) (node (lf 62126769446957) (lf 12885819456) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909840411) (lf 1008918473160212556) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 12349145096) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 6040272920) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389089) (lf 94564040261676) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 137997837049864) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 107761535320076) (lf 3375437) (lf 3375437))) (node (node (lf 4228128799) (lf 7379472334386467536924) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874311) (lf 109958679560246) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 16845553686) (lf 1941613) (lf 1941613)) (node (lf 3441021) (lf 8560226081394077073430) (lf 3441021) (lf 3441021))) (node (node (lf 15369281669) (lf 1008892084881145884) (lf 15369281669) (lf 15369281669)) (node (lf 6375989319) (lf 7516930106) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 16845766704) (lf 16577781975) (lf 16577781975)) (node (lf 15033491552) (lf 127554355527716) (lf 15033491552) (lf 15033491552))))) (node (node (node (node (lf 1204359) (lf 1008900880973791243) (lf 12349472816) (lf 1204359)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 8265082710607389065360) (lf 8412724209487914467392) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056429) (lf 138004682801220) (lf 2056429) (lf 2056429))) (node (node (lf 7527046280383705464964) (lf 10469212184) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1507492) (lf 136353133035596) (lf 1507492) (lf 1507492)) (node (lf 14832803997) (lf 1008922871206723668) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 8560289124092278980616) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 1008918473160097816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 954857686116761644) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070778040484) (lf 1130514566271811592) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277151) (lf 87965628104724) (lf 3277151) (lf 3277151))) (node (node (lf 53328528777241) (lf 864776894657544220) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979607107) (lf 7516930102) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 1130500274231050272) (lf 131407076245678) (lf 131407076245678)) (node (lf 9328574488) (lf 107762474844186) (lf 9328574488) (lf 9328574488)))) (node (node (node (lf 2483134469) (lf 109960491499578) (lf 13960151120) (lf 2483134469)) (node (lf 130304007577765) (lf 737334) (lf 130304007577765) (lf 130304007577765)) (node (lf 963886882651390098) (lf 8265105225299742343240) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3195139) (lf 15570215016) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 12885426200) (lf 1433759) (lf 1433759)) (node (lf 4362575931) (lf 15033172058) (lf 4362575931) (lf 4362575931)) (node (lf 1008928926440472734) (lf 9150611998930776129622) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522871) (lf 84671790792716) (lf 3522871) (lf 3522871))) (node (node (lf 85231410240267290920763402) (lf 136347495645208) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 1035922479812231212) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365787996326) (lf 1130514566540247052) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3441003) (lf 127550328717332) (lf 3441003) (lf 3441003))) (node (node (lf 1008911880453079196) (lf 864776897476165660) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 100344827939109294114947140) (lf 1035933474257109050) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13651122103079349665842) (lf 1130496976098770982) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 864776894657298439) (lf 1071953479075233824) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 1237127) (lf 918844284475113544) (lf 936856480001867844) (lf 1237127)) (node (lf 11879702695) (lf 868410) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 9150620998433449492552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 7231817306008113594376) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 1008900880973791256) (lf 10805715085) (lf 10805715085)) (node (lf 12886466734) (lf 15435956326) (lf 12886466734) (lf 12886466734)) (node (lf 141302345375905) (lf 1026943867859796064) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178821) (lf 8191120057635816423436) (lf 3178821) (lf 3178821))) (node (node (lf 33537050976269) (lf 116558702215196) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172896167501956) (lf 954868679756480566) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835899593) (lf 138003608223764) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375481) (lf 8560081966206000955414) (lf 3375481) (lf 3375481))) (node (node (lf 15235113123) (lf 918820093407363100) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132676) (lf 112157300195386) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 991351) (lf 1130517867088445482) (lf 991351) (lf 991351)) (node (lf 12886007872) (lf 7010528450110397169700) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 1155211) (lf 1026938371845161046) (lf 15570108486) (lf 1155211)) (node (lf 106114751783085) (lf 117661166649416) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765561280206010400794) (lf 1117004865827717196) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227927) (lf 7674728314962298044424) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 136347495383064) (lf 12013723795) (lf 12013723795)) (node (lf 141300197744801) (lf 7527136367765052981292) (lf 141300197744801) (lf 141300197744801)) (node (lf 1035953273856082082) (lf 138001460928574) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 114358605185036) (lf 3178833) (lf 3178833))) (node (node (lf 6375596059) (lf 8264916049926136627228) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 1008918473160097846) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 1130493676758532122) (lf 7315742765) (lf 7315742765)) (node (lf 3359103) (lf 6125039693076896153626) (lf 3359103) (lf 3359103))) (node (node (lf 88859811120685952352403462) (lf 1116978477548650524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 125351439925306) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 138001461477438) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1106026) (lf 11140644902) (lf 1106026) (lf 1106026)))))) (node (node (node (node (node (lf 548869) (lf 16644104312) (lf 96768432144426) (lf 548869)) (node (lf 1400875) (lf 9150593952646429409308) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 7822320312737077985344) (lf 62127843418185) (lf 62127843418185)) (node (lf 140754200477928) (lf 909831586185822270) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 42334217805837) (lf 7114276875) (lf 1071984268219842634) (lf 42334217805837)) (node (lf 864788446912544912) (lf 13422641224) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869853) (lf 1026932872743518284) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 9127378952) (lf 3277083) (lf 3277083))) (node (node (lf 46731190542357) (lf 1035933474257109016) (lf 46731190542357) (lf 46731190542357)) (node (lf 869299194036617376) (lf 7822320301741961707564) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 107598678076773038304280612) (lf 137997836255240) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473749) (lf 693636807732150292) (lf 3473749) (lf 3473749))) (node (node (lf 10805829783) (lf 9150359765465805717532) (lf 10805829783) (lf 10805829783)) (node (lf 114912455598217) (lf 1026937269984591926) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 1130507970409906202) (lf 7315693613) (lf 7315693613)) (node (lf 3506559) (lf 6272640667264605274138) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597579) (lf 109960491499574) (lf 107763951239216) (lf 1597579)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 918844281186779208) (lf 5839167571) (lf 5839167571)) (node (lf 140754267504860) (lf 138004279394374) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1187979) (lf 918820090991050776) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 126458065109076) (lf 16644571321) (lf 16644571321)) (node (lf 6510338139) (lf 1008922871877861460) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 76970511728652) (lf 3195179) (lf 3195179))) (node (node (lf 117658348609670) (lf 1026937269984591896) (lf 117658348609670) (lf 117658348609670)) (node (lf 1613893) (lf 9150548925446248644652) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1130531058946473992) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490145) (lf 792723697592205332) (lf 3490145) (lf 3490145))) (node (node (lf 87045020344130017658339344) (lf 1026906483658801180) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 113263389532298) (lf 1035953265466703926) (lf 113263389532298) (lf 113263389532298)) (node (lf 1657386792527724592) (lf 1130517866417356832) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 116557292929048) (lf 111061009776666) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 11074084997) (lf 123151745236999) (lf 8560172060188781084734) (lf 11074084997)) (node (lf 1062946280693907596) (lf 917558) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330785989) (lf 1026930672914874440) (lf 121510330785989) (lf 121510330785989)) (node (lf 3482023) (lf 138004683096168) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 737304) (lf 1140957193) (lf 1140957193)) (node (lf 4094009373) (lf 16643981402) (lf 4094009373) (lf 4094009373)) (node (lf 53332689952801) (lf 1035951066443415642) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 720652910891106316) (lf 3506491) (lf 3506491))) (node (node (lf 711654513434574986) (lf 125351439925272) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111478853765) (lf 112155286782006) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 138004682342412) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375473) (lf 15570108436) (lf 3375473) (lf 3375473))) (node (node (lf 2617548835) (lf 900805693421453340) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323595) (lf 954873077803057210) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056419) (lf 1130514568285077542) (lf 2056419) (lf 2056419)) (node (lf 1116978478823964700) (lf 107762877497376) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 9740205138888510980100) (lf 112159514902604) (lf 8560199085085080240196) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (node (lf 135254360342678) (lf 8265096220299510841420) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162383) (lf 87970057289736) (lf 3162383) (lf 3162383))) (node (node (lf 14026940553) (lf 105557411676184) (lf 14026940553) (lf 14026940553)) (node (lf 1581121) (lf 900814488306368556) (lf 1581121) (lf 1581121)) (node (lf 1153045214564843680) (lf 9150621013826612281444) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260743) (lf 8560081960708442816524) (lf 3260743) (lf 3260743))) (node (node (lf 87971467575436) (lf 126454307012636) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217785703672605851654) (lf 1035933474257109046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 1130496975025029142) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506553) (lf 107762206408726) (lf 3506553) (lf 3506553))) (node (node (lf 1315106069256880132) (lf 954848890023739420) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8707854109071898083468) (lf 116555346772026) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974935) (lf 101166881873968) (lf 974935) (lf 974935)) (node (lf 14228185172) (lf 96768029491236) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561892663303) (lf 8191210146121038413866) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 85769424027676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 918839883140268096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140754200363192) (lf 1130525565012131902) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 95118293082253) (lf 123152416636939) (lf 8560289163674697580624) (lf 95118293082253)) (node (lf 3959873587) (lf 117661435084876) (lf 3959873587) (lf 3959873587)) (node (lf 6241820749) (lf 112157703094348) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 8560199052099731406856) (lf 3490077) (lf 3490077))) (node (node (lf 10182981046451145187332) (lf 954873077803057176) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1153027619828400288) (lf 9150485875051465343020) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108474425509) (lf 1130493675550572552) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490135) (lf 765696601867108372) (lf 3490135) (lf 3490135))) (node (node (lf 12819095707) (lf 918820090991263772) (lf 12819095707) (lf 12819095707)) (node (lf 114362699776136) (lf 117653784674358) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906480301) (lf 1130517866014703642) (lf 15906480301) (lf 15906480301)) (node (lf 85770966892568) (lf 7010555466210603302938) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 7158066364012550996100) (lf 123151745204235) (lf 127555160834096) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 136350985551916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839151123) (lf 954873078205808712) (lf 5839151123) (lf 5839151123)) (node (lf 210014640521278) (lf 1130525565817438282) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1695889) (lf 1035913683047514136) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 14362034262) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087583) (lf 1117009263874408532) (lf 6376087583) (lf 6376087583)) (node (lf 3457325) (lf 6272568601973985820684) (lf 3457325) (lf 3457325))) (node (node (lf 18143619751945) (lf 117653784674328) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042086981) (lf 1008900881645305900) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 1130491476795719692) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424613) (lf 1507348) (lf 3424613) (lf 3424613))) (node (node (lf 87046201075363972785569808) (lf 7379562406379015110684) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 44535388921925) (lf 900825483422728250) (lf 44535388921925) (lf 44535388921925)) (node (lf 958515) (lf 1130494776941264932) (lf 958515) (lf 958515)) (node (lf 126452897726488) (lf 1071984264998617114) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 13221798021) (lf 136348770959418) (lf 1071967774739873854) (lf 13221798021)) (node (lf 3288719403) (lf 13690830906) (lf 3288719403) (lf 3288719403)) (node (lf 120960574963908) (lf 8412724213885960978504) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178761) (lf 76974940848136) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 868376) (lf 2214731785) (lf 2214731785)) (node (lf 4362592311) (lf 15033303136) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323032608) (lf 1035953265466703962) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375425) (lf 7010501415318493364236) (lf 3375425) (lf 3375425))) (node (node (lf 86871821664394) (lf 136347495825432) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311429) (lf 123151745237046) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 137999849668628) (lf 66528037642341) (lf 66528037642341)) (node (lf 3482023) (lf 6272586621870053474326) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 900805694897848348) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871693) (lf 1026930672914726970) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 138004682555430) (lf 1859763) (lf 1859763)) (node (lf 11543863340) (lf 999887084515278880) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 900799099506311300) (lf 112159246647372) (lf 122058944790596) (lf 900799099506311300)) (node (lf 8781505959783715651750) (lf 125357211287616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52233044189211) (lf 8265105227498765598796) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293455) (lf 93467615510536) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 105557411708952) (lf 1204243) (lf 1204243)) (node (lf 1441187619047604256) (lf 900814488306401324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181475939) (lf 126451354255462) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 104463000387596) (lf 3162443) (lf 3162443))) (node (node (lf 120957017759884) (lf 774704901438930972) (lf 120957017759884) (lf 120957017759884)) (node (lf 44535120453701) (lf 954873077803057206) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630362445917470762) (lf 1130514567211335702) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3375485) (lf 999881586957139990) (lf 3375485) (lf 3375485))) (node (node (lf 11611185285) (lf 963856089278496796) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 1117010363385823290) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 138000521019440) (lf 7986667575) (lf 7986667575)) (node (lf 1106010) (lf 8560145024297365651492) (lf 1106010) (lf 1106010))))) (node (node (node (node (lf 1335429) (lf 954857688062918700) (lf 127554758180906) (lf 1335429)) (node (lf 95669055742090) (lf 11543199788) (lf 95669055742090) (lf 95669055742090)) (node (lf 123709085556937) (lf 1008911876090445888) (lf 123709085556937) (lf 123709085556937)) (node (lf 761917) (lf 1130517868833275972) (lf 761917) (lf 761917))) (node (node (lf 112711552966797) (lf 7517061131) (lf 1071984269562019934) (lf 112711552966797)) (node (lf 12349489316) (lf 126457528238156) (lf 12349489316) (lf 12349489316)) (node (lf 15101305037) (lf 8412679184486756958292) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 122054918258696) (lf 3277089) (lf 3277089))) (node (node (lf 84022336846697872777953286) (lf 109958276907032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570601027) (lf 918828889097732140) (lf 5570601027) (lf 5570601027)) (node (lf 128108474179749) (lf 138001058430984) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473755) (lf 747685501624123412) (lf 3473755) (lf 3473755))) (node (node (lf 14966841503) (lf 85769020948508) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1117010363385823286) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 138004682457114) (lf 131407076245678) (lf 131407076245678)) (node (lf 1138712) (lf 7453340374375221149722) (lf 1138712) (lf 1138712)))) (node (node (node (lf 2483101701) (lf 105557411708935) (lf 1044939579503476798) (lf 2483101701)) (node (lf 130303739125925) (lf 13690830902) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 954873079682203720) (lf 14295916691) (lf 14295916691)) (node (lf 17248821441) (lf 1130531063778312272) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302663) (lf 11543085080) (lf 1302663) (lf 1302663)) (node (lf 11584834534455803985946) (lf 14362165334) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1008928926440472734) (lf 1008923971792142422) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359031) (lf 7010456379322219577356) (lf 3359031) (lf 3359031))) (node (node (lf 50031738724379) (lf 1117010363385823256) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853827) (lf 1026915280557473836) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870068535266394278) (lf 1130500272888872972) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457383) (lf 13153894420) (lf 3457383) (lf 3457383))) (node (node (lf 123708011454609) (lf 8265006121918684200988) (lf 123708011454609) (lf 123708011454609)) (node (lf 42336231399437) (lf 105559156588602) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091)) (node (lf 10470088732) (lf 96767761055776) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 319495) (lf 1008911876090232843) (lf 127556100358206) (lf 319495)) (node (lf 4228243499) (lf 15033172026) (lf 4228243499) (lf 4228243499)) (node (lf 65427317907527) (lf 1026930673720262728) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293449) (lf 1044909887320129544) (lf 3293449) (lf 3293449))) (node (node (lf 5436088337) (lf 864785690750451736) (lf 5436088337) (lf 5436088337)) (node (lf 4228309039) (lf 15301738596) (lf 4228309039) (lf 4228309039)) (node (lf 123710025113761) (lf 136347495776346) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506497) (lf 765688907164893196) (lf 3506497) (lf 3506497))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 136347495383094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 138002265882644) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424627) (lf 87970996813846) (lf 3424627) (lf 3424627))) (node (node (lf 12013854883) (lf 8265060165114212745244) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 954875276826345530) (lf 130306155323533) (lf 130306155323533)) (node (lf 958565) (lf 1130511270018580522) (lf 958565) (lf 958565)) (node (lf 1105978) (lf 127554087092256) (lf 1105978) (lf 1105978)))) (node (node (node (lf 221195) (lf 117656804606038) (lf 13959299142) (lf 221195)) (node (lf 62125695672337) (lf 136352327729216) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765570287955625001034) (lf 1035940071327088716) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277077) (lf 104462731952136) (lf 3277077) (lf 3277077))) (node (node (lf 3422773267) (lf 123151745237016) (lf 3422773267) (lf 3422773267)) (node (lf 141300197744825) (lf 1008900880973905964) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 137998105485324) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 9395814412) (lf 3391821) (lf 3391821))) (node (node (lf 6375612447) (lf 7527046286976412385308) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 1117002666804314166) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194667) (lf 1130525562327777302) (lf 7584194667) (lf 7584194667)) (node (lf 3473789) (lf 122055857782806) (lf 3473789) (lf 3473789))) (node (node (lf 1026915284114751620) (lf 1026906483659063324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 123152416636986) (lf 14027448523) (lf 14027448523)) (node (lf 136356019618006) (lf 1130525564072607792) (lf 136356019618006) (lf 136356019618006)) (node (lf 15301927012) (lf 15973253156) (lf 15301927012) (lf 15301927012))))) (node (node (node (node (lf 1335431) (lf 1026915282100977708) (lf 1044936280431722544) (lf 1335431)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 941365585509941392) (lf 8486511185782886891584) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056413) (lf 138002265882694) (lf 2056413) (lf 2056413))) (node (node (lf 7527046286980976582794) (lf 774704900767711256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 116555346821204) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 1071984263790657544) (lf 3211559) (lf 3211559))) (node (node (lf 118208171532435) (lf 112157300195352) (lf 118208171532435) (lf 118208171532435)) (node (lf 15235326147) (lf 954857686519414828) (lf 15235326147) (lf 15235326147)) (node (lf 1044961022799544484) (lf 1130517864806744072) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3318163) (lf 909815090625380372) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777233) (lf 900805692213379100) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 136347495645238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722695729) (lf 138001058627616) (lf 62129722695729) (lf 62129722695729)) (node (lf 3892510731) (lf 8560172040397571784730) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 4630618117) (lf 112155286781959) (lf 14899675230) (lf 4630618117)) (node (lf 130304007577741) (lf 15033172022) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 8412679177889687191624) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 16846225512) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 13422362648) (lf 1695903) (lf 1695903)) (node (lf 4094124077) (lf 15301640282) (lf 4094124077) (lf 4094124077)) (node (lf 122609909481630) (lf 9150621006130030886998) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359035) (lf 1071941383104970764) (lf 3359035) (lf 3359035))) (node (node (lf 85232590831888008332066826) (lf 1026943867054456856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 94565517049900) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 1130517865075179532) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 13556596756) (lf 3457387) (lf 3457387))) (node (node (lf 8265006124671624773776) (lf 864776897878818844) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 100344827939109294114947084) (lf 105560230330426) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056439) (lf 1130500274633703462) (lf 2056439) (lf 2056439)) (node (lf 900805696709787676) (lf 855785095008075808) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1368199) (lf 109960491647048) (lf 13153910852) (lf 1368199)) (node (lf 12819243183) (lf 917562) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 109958679838792) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244301) (lf 7674539163777948139528) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 94565113888792) (lf 11879456909) (lf 11879456909)) (node (lf 12886466718) (lf 136354877866086) (lf 12886466718) (lf 12886466718)) (node (lf 1153045214564942032) (lf 9150612004428334268512) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195205) (lf 8560054939110678544396) (lf 3195205) (lf 3195205))) (node (node (lf 85837127663781805736280084) (lf 117658213859356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 963875879145439286) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 16846274580) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408249) (lf 855785094336987158) (lf 3408249) (lf 3408249))) (node (node (lf 8338730055520019054755) (lf 9150503880653881835548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8117504253868195217548) (lf 112157702848570) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147495) (lf 16845717546) (lf 8121147495) (lf 8121147495)) (node (lf 12885426187) (lf 765702101304426532) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 1269899) (lf 117657073172566) (lf 130857453813830) (lf 1269899)) (node (lf 106114751766673) (lf 13422510152) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810525) (lf 1008918473831350348) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 107761266884616) (lf 3277079) (lf 3277079))) (node (node (lf 14161207443) (lf 900825483422728216) (lf 14161207443) (lf 14161207443)) (node (lf 106115288670369) (lf 8265006130714777223212) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 16845283398) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 122055186694156) (lf 3244369) (lf 3244369))) (node (node (lf 4228112407) (lf 8412490002516081475612) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 1026932871938015286) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194661) (lf 1130494776270176282) (lf 7584194661) (lf 7584194661)) (node (lf 3383707) (lf 6272613645666841002010) (lf 3383707) (lf 3383707))) (node (node (lf 95668720124038) (lf 8412724189696705167388) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040714443) (lf 125351842578490) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 138002669437008) (lf 206716307161204) (lf 206716307161204)) (node (lf 868363) (lf 114360350015526) (lf 868363) (lf 868363)))))))
set_option maxRecDepth 524288 in
private def p30708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c350921ba37248662928592a42f179c254862ea42b01fc10c8217005202f485c5213830a46528b5c18d22d5484601a8d52a41f0a3c16982b4a41b0a94571520b87f61662339c6730eda19428fec04723f9134e2698d0aa41310042cc520787f6030a902c319001d480e8fa82e4a4030fd46e251ff81b646a26a4c26d0b3134ae8ff8d491a56054c6964d4982b205546a451ff9a9635ec0ab8d2ea3fb016c03580af0b3147ee02e8193024147e61f48598a3ef390c8f9c26d23e647d605f8598a3e7390c8c4c26d05c936c605291890d4d34c66d88d311a6947c623384bea3df359c6a88d1323db04ac08b51eb81a2032c6824db18456088c6d851e9802a42e28f3c69523cb1d6c32951d180ae47428f1c0db00d5478609681a6a3bf015405291ab0239477606c80a4a3b71dfc35f51d981a2032c8d286431a09475e05f82e4a3ab020c1d38d3b079238828e9c0d501a23432698c21f1a61474601a8062a39f1db432e50cf8b7a18648678752a39b18bc3bec619219e1df28e5d0b30e55472628391778b7a45dc39551c781c21a7e0258098841f01e402b81cb2372083c34f876d0d4d47160b881552387029404591c18cce1dac32d51a980fa011404c51758c3e01140b6464387ee45d2320c6eb014a190c338463b8d3a1a8c31d86410c9e1ba48d4463f8c7e19ac05251bf814a199c335863b0c7e193c37291a9a352019a8dec0a506ce19ac3ad86e4a377015c02c8dc4a373072c0fd517580fa45d28dbc31908b20daa8dac029043546ce8ca8d9ca363018c0018116a1e3011c8784d4d80d6011c6a651af811209e432e876d0d6546b68d580a4a213442405251ab8cfa1d6c33551098cda442408b51a9800e0d9a8d3c07700f236028d2c0d901a2347a8d1c76b0cf14686031919f814a459e8b3864ea33b09a48cdc05f03fd1a1e3a28686a3330bcc16e519782f2045a8cac1632305464e3b5869ca3231db4342518f849646360e7821aa1c70eb41e683c91c52387471c805907da0c4c1b7918b1c8a0ff425d84bf0982114c87146e18ed61b828c5c3ed00b205f405286670cd618ec31f86fd0dca103c2528364a3131db433451878312097c17c82e0a30b1a440d4518380fe052a8c0c18f217145fe08b806322fb19e43b5864ea2f71a4c8bcc76d0ce545de3bf8752a2eb0f241d351038106440a8b9c04500d545c63b9873aa2df1a8c05286410cdd45ae03f916aa2db072c0fc516b81f6053a8b4c279014a1ac48b3c76b0ccd459606c82790d6218ec33380a507da38a28b1c3f51c51458605b80b905c9457e51685491451457605580ad05c9456e02f826922b307340ff407180b601c28abc7850e9b1694323c6470e9945562ee862d216a17ea8a9c04921b14546071806aa29f100c1ee50b980fe053a16fc5dd21710b7616f80bd05b945361a086bd89361122325c64b0d7907660eb81d90ba5452e2ad8606a293110c38485ff0c9319243b35147891a067426551338d9e0bb20afc13702bd19363ae864d0efa177431744cd8c3213348998770a28b16cc31751438e4e192436b82eca2831b3c326877d227944fe219844aa27b17a4317513b886644e624e844aa26f1b3c89ac77f0d6d44ce3b98722a26317542ff512f822a0a8a3abc7570b791a3634687058ec61c12896c1010ba51a0e3248682a2571c6439486c68e231dfc38846458c8a1aec151473588f216f438a87630ead1c2e3bf870a8a5b17bc218c11508b90c5e2e390d0808718643b787750c9a191438887350e5e11dc28285070b660c5c021852d038e10c2894c2630429449e24d858b06960f72892c6330c0d10c621484310662003c36e876b0c71448e31585a30efa1dfc3a351218bf6447e26484258ec21d8c392441b883602bc212511d8a361894224511b8bb2109c2205119802a00ac1aa511784ca085288ac05b2227039403551119d220dd4743510f8c66183a886c0ab015e12ea885c0af017e06ea884c7450cfd441e2eb850b220b186439787630ee907460e881d30ba5440e1fe83aaa20317cc25a50ff8802030a87ec49707c512de0c584b6a1f717c430650f9894e133287bc0e3030e06ea87ac0e321e7016c03541c3892e0f9a0dec1c3015606f2878c05b071601ba877c58f0c4d43b626b83f9084543ae2b385630be2182c30d85d2a1d3016c1c4806ea1cf03a4872c2ff0511438e1b2840f0dc211a63b586fc88c711a42e18462a1c3137426d862689ab13542688626a1bf108c05584ba89a7347423a8d248973062c0dc81bb0c6e134c31343a381060c6c1d144b5897202fc25a50dd8316135c86dc3f90975436602d80e7070e01b21d1c3c507ee0e8a86bc61905d61dc43b986d0a1ab07d40f6802ea1a7163c2e490d1893e189a867c77f0edd43361338216a19715ec1cc8570a19317542fe8507218f1d7c396c7730e5943162e490c38b1e430624b8626a17f12141cc847ca17b120423c50bb820605a220cc4150832030a85cc5fd216f18b485ac75d21671dfc3be50b18baa17842ff414982060522857c5cd0b8614ec29a90ad84d607fa855c5d52153178c2ff50a7858a0b1c58150a5937e0b0c4c250a3886a10dc017509fa13e42862be8ae0a13f07c4516509d8b0609d42d4509b851e0b2c15e82b2870710141c143bd8b02122c1de45fb8baa17ea84cc4070816320a1c1c3630705) (ReplayFast.packedGroup 6 0x9ac130824d018202cc23a817d00ee04e493883a707560eb4188831b243246fa93cc37324e74a8c05251bf82fa01dc9398df31c42385c06883f506e646fa939c17d00ee014c06983ef255a49cc6e2527180a638ac6e380d307de072c902d21922dd04ee2cc813b08ea499c1ff82e51c1104ee905813aa317020410d801f24f104ee95e813904ae49c423a817d003601dc02992971c5603d406983ef014a199c334866b0ed61db43ad86fd0d0a1a9c372813d0b3238ac1f780d3016a02ec0578e1f06ee48148c5820c827311d40be8077027204ec04183ff00420eaa938d20b24e14aae69e82472553088c93b52798c3a020410b821b0186073c95d527180ba006c09d8257257a166403b84751c56034c0be805307de0294335875b0dca19a43b686a70d0a199c3b586fd00ba499c05a80af1c3e0ddc902820d231604f4077800b06ca49462298122a40b014c0e2800d03960d9c9288dc6a317054430f861d043a462c04c809f009a0f728c5ce2b07de34f404384a7081d04ee23a817d00ee04e495c8dd925564aa209cce2b07de4a9c70f401b827204ec00d918b04da4814707518ba4ce48141728e0e803704dc09c807700a6006c8c58403256a0934130826d04ce49e46ea92711bd6031c019822308d20222945c0210185462e00d80770c3e1874945808307fe0e9c1d583ad06220c6c1f38085256a093413692792316381295ad2bd2517006c23a92672312382200dc475055e4ad400f801b004202e405d821b2515481603b82af1bc2020413182672572086c6e68e2f038a073c12c8db9006e48149058e34a40b014c06983eb014a19a43b6863d240a389295ec3ff0b314ad623a82af256a376495c8e1ea577038412552b98102099c10d802d07fe0eaa95bc52522dd4ad61578475026e04e403b926700a60fd495492ab080603ac1fd92b11bb64a6404183a7018e00cc06183ad0116093423452ab87ea11d403b92670c3e1874953808307fe0e9c1d583ad005a0c4418d83e72556037495680c304ce3772953c0531bb638ac040826304ce034c95352a987ea11d403b80532552100c1fd92b11bb6366c94c8083074e033c01983ad238a4ace1268598a5630fec957c2670b314aa61fa847500ee499c30f861d2552020c1ff83a707560eb4016831106360f9c04292ab255a4a64133821aa55b01dc8c5c0d306ee462a955c24d04a6030c10d80df1ba14aa60298da51bb638ac067808104c6099c953c21b06ee371c0e782591b6e4a960528037254719ac8f28066a54348fc6f24e3b88ea38ea94fce4508b235e294ecd470c8638e294dc4751c8949e67078e0b1a7211d493c52999bc234d46ee84750c86376a338c67101494a5e6bb84751add4a566cd81531aa14a4e0958118a52302f4142528f802e0802946c2571bc94a2e1d58dda8823131c208528982aa267a943c2c7219d4a1612b82af001600340a1839d04254a0e1bc91bf80a646fa940c33d0a4149fe22c91dea4fb38a41f88e30a4f7199c05252798c86382293bc2e9055e2bb293ad25504a63752939c1cb22dd49c61fa8e049c27373c12c8e12a2df45bc0fd47558ee61d542de526f859a28c2936c1cb055e0874106526b859e2d2a927c2cf249d49a65b082d3176d499e05f80bd24cb16647214e01a332380292fc05324bd0b6615782d8a4c702fc05e85988d6b479435a526188a6130425a525f806e018a92ec12d019e09448bf525b8a4a167292ccde5247a36ea92bc61f0b7e186c2e4807900ea01ec6cd8d351bb63764321845908d613946ee84c710f5495612b824f1bd5494e01a8d4ea2b302f405b9158a4a31494100517f80a646c438f86a303f20024002917ea363014c32b86812361493e1668b4ca49b02ac05e8288a4970b4c41c524987e60292337c66f041a1aae38f86aaa31b02048c65245a48a365a91ec1cf2479491e0608422a48b0abc6f252438d9a1baa920c07d0466085a8e0c2610b3111a68e080a48823029420884690ccd19ce01a8053019e054c0328673021148fe04082628503037c140523d810208c410c523ba3ce069a91cc2af041948de240842d094a11e26c2c05f1b0948d603c820ca28b451405247138baa1c4a919c61d04960924918c25b043548be3c086c18ee61b02916c0e90511199636686648cc71aac38f86628d3f01f406f823b0d3d48ae3b086d2a453078414d426383aa098c10d522784ba07fa2fec5fd244b18643af87730ee148861bb9167814a459c032520d802a01148a4c16f029945163a2866ca267175421484832291192632487089b0b09748ac4d63884a132a389c5dd0bf91afe3c085ff8ee61c4a0a5ca5d0bfe06640a58a73059a0af452286b7a41e1afc3bf9132829717fc35b814b1b0e0bd46c2414b8d6e17fc0cc8ac3100206140a581b5159a129c24084cb094e1c8c39387730e521c4c3c3914521791ade35b8a5c8ec31d8c3b04d5b8cde02926a5cd8722d635aa2ffca5d0bfe1ade1698a448bff200430f92210bfe35ec8b5818f2302052c6b18d4b002a05bc3fe88cf23c604ac68645ff9ab648849128a5d148a0b7414785e905461adc35c877f0ee61d7436082b50c2217fc90652259ad245ac6c252238e1e1ca43c34d5b919e04a46ad47038ee61c0a910cda11b0e45ac6b58d530252233a5b4cbbf05a60b345b4521f836a0c3290ec2130d52)) (q (ReplayFast.packedGroup 6 0x199494f46eb8cd61d6c37286690eda1a140bd837707da006c03b805306ca002c0a182af03f104ee0bd80c1017602d41f6807724ce014c09d84531c3a029412b82591b9a36f422c821b1aca00a409146658176049a09dc3ff02f6030405a837707da01dc0298e2d014a095c12c92731b7a0c6470d821706ca34cc10e86eb0766199409d4e2d80a619a4335876d0eb61a143728ded06c938761ff80c107da19a4335876d0eb61a143728ded078a370a70bc17b018202d403b802901de086c0a1813f055e4a526f6c17b003601dc005831902860abc9394043814a46ac08c401b9c86006c0218d491c191bfe00380668dd3382c86e8da0849b0ddc1f680530b32093413682671baa37040e586e906ca0c4418c83311c111ba6374871f0d4648640fd46df82e20b946d046a5a382390a209d0dd230e382a198c083075508468b080c28037006c2008e428087006c02180cf01a6034419882110825194e02f825d0185104e8e08e3921ba36b2198cd9d21ba37ca131cd3f1c363772108c04301a64ad400d40438036098c12b82af04220ff46f68043257638a2021c08300360ff41d5831b1c2a33fc93384bb09820c441d383ad072e081c2518077026a187c30e8dc51c5247046f7804323aa3884042822321ba091c6d1816b02aa25c2021c1cb0072014c1be80670c9e1944329876b0eda1d6c34e86a50dbe1bfc0fd8213041a0cc4199841309e215f411084830a86010a6f6ce2d003608441fe8263055e095c1f68e1d257618e604183fd07560c6c188802b0042499c25d83a7055e081c164861b0c3a470431c864321ba105c123830d1bda38645e98aef04ea2eba6f6c61f026a05ac6f68d371b3a0dcc944463980ee499c0298dc91c2e072c01c837300ce193c3b58639001e03d40908d709c3b020c00d83fd07560c6c93384bb074e01dc09a861f1c3a438c94e8e3906e6437420b8dad02d64a22963c08307560c6c01083a70c3a097435480c301be070a716c2110106006c1fe83ab0636499c18884bf08a6098c12b807702f6014c052866b0eb61b94711805306ca38661b98e18842338b400d82630422372c15783eb07360fa496391c124f94b1e164861b1c4237bc86e8da3061a0ba45df4dcb87e238b2108c21100364b0c72192bb1b954b1612e85989b97006c961826304ae01dc0bd8dcb0396481471452b780a64ada90ec17b00ee4872961c4011c51498605780c10509084600d926104224b06718928f88024aea108c21104d6390a930d26104c6095c03b817b00a60294335875b0d4219a43b686a7055e006c251928f1b8e072c109820d237215f4278856d0a521cee39d8773257f1e04315528f84c6095c03b817b00a60294335875b0dca19a43b686a70d0a199c3b586fd055e081c164801b24ce4a1496092b5257e12fc137845324320daa930c01b2586097410892091c61084602f826304ae01dc0bd8053014a19ac3ad86e50cd21db435386850cce1dac37e82af0036499c94292bf06ee36e493083650a4a0eb41cc83b308a64a3c4258211097e08740578401013a351a961c01b2586490471852c384c6095c03b817b00a60294335875b0dca19a43b686a70d0a199c3b586fd055e006c94292c1257e098472152c1a4ce014c1bb926106ca0e642298213097e072c2008dcea57f499c02992b5097e114c1b585250b3a390a95ac3f9080238e2930c05306ee0d94930840ea4b3020c1fe83ab0636499c25d83a7059204d430f861b1bb2375c1f683731bca377432192bd21ba105c69a816b04c2366c18681551ba20ba44d7426380364ad472141f98cd61d6c3508de50102098c6e782c91c26499c029925904b6071c10d81f9003e00a414f81211af14aee1358598a56b10049578ddea55b0a7c8bf52a7a546387c6ec83eb25623882951c3f107da376c9588e2aa517094c12c8dbea4f3014c6e28dd90102099c10d81c503f549ce6ed92b1254d490620091c0a43b03d414f91de9c37096c92046a981060fdc076928b0755006e00d8e42827700cc046413988a6049a00dc07700a6006c09c813b01060ffc95c83ab1c4a378418d8e1b00720dcc90e8e350c86351406392bd049a09841358df71b9a088c0e5820d00ce4794354521d80ee014c06983ed0b3209341368e0f02f649ca09dc139003601dc0298e2f02760fec93c824d04c209ac13682671bee37347078de101a2072c0bd92a307364872951c3fb240b014c9025279a41604ea8dfc0d107e24a0a09dc1391c5e01dc0298e3501a60fac09d80c1049a09ac13682671b9a383c6f081cb02f6481209dc13b0b3136e61f58053063236e26e1c0531b730ddc1b3413b827238bc71a813b1c1e499c172413b827238941bb8319016a0fac069807700a605ec09d8de104ae18fe052866b0eb61b941b383c58a4a165209dc05304c6086c6e681cf04b24a946dc41398272100c09d826704d6098412680c1016611d40be807725460e9c32183c507560c4493c929900a6164c292863f237e371231fc05307ea18fc6e1529981a2031c69b4dc380a61b94350836706e646e46e1527982fa01dc02992991bb2375c063803307ea49e2951c26704d6098412680c100a6376c6f88dc701a246fa938c221219d46fe0e585930a4a12b48b74139827609b412680c1016611d409c8e051c12382c1d383ab075a0c4495641398276) (ReplayFast.packedGroup 6 0x1a140038dfd06d6006c1578845028605040048151041a0874111821f240a1aa237fc007082601dc005865b24aa09346fe80691b91196e0038413049a37f49578dd8882705ec0b886e91a0509361268413001649541b5801b00ee014c05286690eda1a14353865b1b820abc4228143028200240a8820d043a088c10f86a99a66471c6d7465b8cd61d6c35083fb00a6486a209c00700363404705424d803601dc029824d07f64ac49598dd502f60294700866906da0dcc3b68dd70d0a1bc41d18ded0b3249cc056839f075a107a126c36b000e37246ee8e0b04b20204133821702f608742094007800e0fa41f68e291a920fb41f58e290cb6006c7028e1f2572340492c4007849a001c714441380ee014c00d924f22d10dae0058df4849b499c8c480070016006c03b8053049a0dac91f92bb24ea10041ff8d0319fe387c7128e051bb20294157866917e61db42b4856b0c521a1435386f1250a050c1cf800901f203dc1d8927104190dae0038dc3000e09341b5807708263704957825100d23752209c07700a6001c1268253014a19a43b6868506d6006c2c98413055e050c00492b71b89104e003836b0b26149403b8053014a19ac3ad86a124f10dae03b8053018210046818dc51c0a0964052866b0eb61a841e28dc500a646e493c424d801637ba034c1cb2409001e72184131a92104c95d9267000e05ec68184bf08a60932003c41306ee002c03b926700a60dac92a80a50cce19a4335876b0eda1d6c32786850dca1a8435482af1b8234ec8b6806700d21494003859d06ca02e42298115024e35aa1b5c00b0dfe0dac94582511b810dae209837700ee014c0528e012572099c92d836a9c0301dc6de92191a751bfe0058deb1ba24ae41338e008827104c72146a9803601dc02981430006019a209c0c124ce100470a80c124ce0b941ff80c1001601dc02986ff07fe104c91f80c1001601dc0298dd51ba2094c35444139c8603049338401082638561728d028827030493382e50825384e06082e49a030abc52a441387fe030405a8377001601dc0298d010826086c0e78e011b8237ac6da825125493806005807700a64a2c3544d0187fe0304005807700a61bfe92a86a98d520292209c0c1001601dc6e88dd51b7a094c1e28d3a8017002c12e841307d2499236fc3e907da0fac32d84bb258e387a209c00b04ba499c37f8d0102f61b7c8c384131a05340668086ff001609749328e291bfb0fec7104d018016097493382e51a0104ee052813b0cd13406005825d24ca340437f8d9f256a39126cfc40107f638d2680c6ff001648fc00d80531c8601dc1ff83fb1c56382c6808ddd0632095c15780a517e619a42b4856b0c521db434286a70de2050c6cf81408dff390c37f92c500151046251820b08211bfe37f800b24ce09741724dd397e212a45f64dc382f6381237fce43001648fc00d807700a610041ff8d030dfe381467f8dd91c4a387c157825717e602942b4856b0c5219a43b686850d4e1bc40a08143250a367e1cf8493001203e407b92870419340e0bd817d1c1d1bfe03b80530dfe02946818d9f04ae37f26cfc00b247e340c6e9420b8806187c30d8199098e139410546ff87fe1bfa681c3ff080202bc005825d247e01dc0298d030dfe02948728da104ae366a681c403001648fc00d807700a6187c30d819909ca1bfc052820b098e383c12b8de084172fc4664820b05aa375237fc00b04ba1aa61e2836b8cd61d6c37286690eda1a146dc8dc31bda3822170d26704be0b8417991871b3d002e700800a83f3097c172400b8d4a002c0fc8e0b07f6390a0fcc00b03f20fa41b591c11c460fa493384bb003604d493e8e3901060e9c35483a3082e096c70c924517950dae1b591631c890dae1f491c083f307e400592b50d4907e60bd807700a60dac8e08e13014a19a43b6868502f6006c03b81f9055e050c0798d5e86d7002c1b58e131b9e05ec03b8053014a19a43b686f10d4e1a1400d8e451a0638e40fc83f71c620abc0e5928517e605040a1820d0ccb0e7c2b4856b0c52124c07c80f7250d0dae06080bb02f6002c03b926700a60ffc1fd8e2b1c6a3724710831904b20294335875b0dca0f148db836b027235c2005c00b1c1904ee3b686f08017002c1f483ed1c29002e09d800b2382384c93384bf08a6470403b817b00a60294335875b0dca199471146eb81060e9a332c05306ee1992005c13b0802384c6e7800b06ee4b0a005c07702f6014c05286690eda1bc435386670ed6193c20083fd0176006c0058e1f0dfe1bac1cf400b80ee05ec02980a50cd61d6c37286690eda1a1400d92671c3a0abc0a180ef001603d41b292511af1387603b817b00a607e4052465b87de389209dc65b027638568e08e289a77014c05286670ed6193c033800522dd196e09d8e050276014c00d8e2902f60fa406080b500ee0ffc70f8dc504b2029433386690ed61db432d86850d4e1bc437f839f000e4a146ec8e1b042e34ec10e808c8dff096405780b500ee0eb41d783b31c2a34ec70d804d1bb249b404e46eb80a61bfa09dc13b0d4919961b2831106320cc4718413b8276383c6e0817d1c8603041f6801b00ee014c1ff8e09063219941e28db88ccb1b8c372876d0eb61bc4335839f014a0ecc12a8d391c36375209dc3ed00ee499c029817b0276384c05286eb08a6))) (q (q (ReplayFast.packedGroup 6 0x6c030916b03fe1664133928b00a6115c6de92531aca353c6e68079025648048d0445784c6006c030916b03fe1664133928b074e164c22b81cb00f2014c29292b723720fcc3518d771aba1c7c14f812b23610e9e6a883a71acd11b6238846d219d115e6b78d57074f0a7c095917e873b001c93385bf0b9247c410841ffa4ce033c06891b3253101860038d908037098c003926700a602d405d80c107d20fec200839d04220e9c8b5814f0052086c062801b1c3e35b46aa807b02560294333876b0c9e47440ff8dc48037098c06080b524ce0e9c0a78029043603148b58007080208441fd80bb00c2080429285330035031692a92751ba1006e00d8e371bba38ac6f98079237d018606080b524ce098c1d3814f0052086c077916b000e100410883fb073a0fa4029928b00c201e405286670ed6193c32080c51b8e35bc22b8d568c830e746e48d711ab2115e09591d0818b0fa4131928b000e100410883fb073a030406243a7800e100410883fb073a0fa40608d831b1a363c6c582530189098e1318e4280c30fa406080b500a601841d38dbd1ace01ec14f80a5235647ba00dc37701a60fa406080b500a6006c1d38d6f1aae01e401a812b22cd115606080b524ce053c014821b01de45ac22a817f1af1115694680d307d2014c6f28079014a19ac3ad867d1b9e014c6bc8d5f053e47b2170c45708aa433a16ac0071b2d098e00392670c3e098432d839d04c6361c705807f2306053c00e8641000e352c6a9812b2422014c1f483ff080238247078e0506321bfa131c2610b32098c32d839d000e499c2df85c9016a0fa41ff840104220b843298d8f1b3e38ac8b5814f00f635c423580ef08b22fb416a86e685c3001c200821107d202ec05a865b073a0984933805305c2362c03c825722d6053c0528d6d01de19ac6aa875b025619f408b8cff053e3712329c007080208441ff83e9016a098c32d839d04c2499c2df85c90ca60e9c6c68e2f00f2095c8b5814f1ade11ac077845917da1b9e16991de8ca7194c91f8007080208441f480bb016a196c1ce826124ce014c3a8916b029e00a407782010a4a36e400d86e704ae1d146f08d671aa219fc22c92928ea3194c91f8007080208441f4865b073a09846c082570189194e003840104220ffc1f480b50cb60e7413092670ea2371c1d38d8d1c5e096403c86528ea3001c200821107d202d413092670ea2053c014821b1a76095c6d7c2591b7934ee32d839d04c203123a8c007080208441f4865b073a09846bf82590189098e32d839d04c2001c933861f04c6361c705807f2306053c00e8641000e352c6a9812b2422052c02983e907fe10047048e0f0ea23812320cd3b0185098e130865b073a098c2cc439d800e499c06780c701a6369c69f91951b1d098e003840104220ffc1f480bb016a098c12b80790cb609849338053014a19ac3ad867d073a33fc3208d8f1b3e45ac0a78d7101de11649498d5899ff001c9338d8b0dbf053c01492268c83001c9338053018a3634717916b029e35bc07784592526355a1cec26300f2095c003840104220fa402980a50cd21db431e83ff016a196c130839d0dbe1904715439d80f2001c0a5926700a6362c6e28e1f029e072c1ce80ef001e00d46aa46df800e100410883ff07d202d493380c51b1a38bc6e38653a2d6053c6b780ef0c730a7c93f42638cb6098400392670c3e098c31c923f1bba360436f807f230633fc3298d3b81be03a40b74cff800e36048b58d6700fe354409580350296014c1ff8401074e37841708751873a1bfe1bb845900ca0d94354c6e10c9d196e1fd91c08c7347041318261000e02d41ff84010c720b841d3821104b21902131c0c701a6098a320c07b07d209840038053014a19ac3ad86e5018a363c6cf83c522d646dc6b842e1800e499c6c582e11bb118e600392671afe0b846de43a7800e499c6c68ddb05c346d40a7421182fe060c6bb916b1b2503161e2801b80a601ec3208db8800f499c00380c501a2034c00d82e1253237cc03e8df904da0fec10842e18036001c06782e08037006c721436b8ea21b6c36c82f080370e9c1fd91c1000e0344933801b01a60dac6808dea874f001c06980c701a2006c6f98e0b1a02098a034c26121ce37fa003ce43000e01a41f48d4880170ba45db40079c8601a4003826b23f1001e0038e050cb60abc00d8a54800f1bfc354865b00d20fa4003801b026a499c30f83f107ea002c7078e0909761ba486e80830c860e8c1d3841702d634e470c8155138d002e03483f507e2001c005801b055e33fc31c8dca99ff081c30e8e2f0c86091c6a2884584462bd237fc65b000e382c710806907d24aec00383f107ea38ac31c8e348d5301a41f492bb001637ac32d86a91bdd1ac692792688d5301a4003800b07e20fd46f886391bed196e7218069082637546ec83f5254649646f0441387d24aba1b5cdf31ba2099c8c540699c8647cc7218007082601dc029836b001601a491f9275014a19a43b6868504d6196c3548e0b07f6167429285331c0a4a0c70846a984d6001c00d8077055e050c079920b1ab1196e135923f1bba0fec2ce85250a6637649418de2849b020405286670ed61ac48b781c5249e086410e827880d3390c0038413001601dc1268dfd0cb6495437f86a900d23702354c07700a60294334876d0d4e) (ReplayFast.packedGroup 6 0x34c4206c04721e907fe01c82ad2516187c30d830d03fe098c02b817b00ee0eac15781cb08ae19a43b686a7041a0874206445788aa37cc6d38e3501aa492222ac3eb014a036406b8d9c881b036c30f816923510eae30d861f09ca37446cd8de11bba0ba423a84c7182d07fe30d8039061a187c30e83e302d6098c30e82470c3e186c27283ab055e07fc23a89a517b62fc45db8af5010e068469743ab8c36187c2728dd11a6a366c6f08ddd07660ba42638c10855b4a2c0bd8077000e344468f8d131a2a015c06c83eb055e072c05286690eda1a14353820d043a088c10f8d051a1e01f402582ad01ba341c04c80f302a204f2156c2af0c3e186c0d182638802084e27484ba8423011c88a40ef88ea03ba0ffcd451b5638d40aa83b31341068e30d861f09ca001c2698d251a3e34342638bf082732d545a68399168d00e601c80bf0d4900e601c808104b6086c00f813900d203940d1414381da0fe406141398072020412d821b000e050c057813903fe342a09cc039028602bc040825b0436001c09c81ff1a31050e12d8598827301dc09c865b0072020412d8217043a386c91e820723764a9c0a191c1015e020412d81ff0435050e00381431a3907fe00f81a3802e01aa0a1c0071a22347c6878d0504b200f41d980cd028311a404640398072390c09cc1391b0e49041084139a482340a07bc0f7037100e601c8e42823b2624167899c807300e408e8d871b1a36046bf8d61053e052c2b5856919f216fc2e492411b1611ac6c9845916962e3c31482a9055a11b208ec039023a16fc0ff91a70b92490423581391c1238147078d6b08b211d455741398b9216fc920846b2382196c157813902824a5c71d8dc71c3e38bc14f8459169505063588b4d17da0bfc47a81151ad104e62e485bf08d60fa48dd861f0c3613940a09297027203d46e38e1f1c5e068c31c4141969a374c6e6829f1aed04e61f48475252e37346d58d9f01ea0a7c06b8b4f014a19a4335876d0eb61a1433e813d033a045a08ecdd51bb636f46b3829f1ace16fc2e492411bb211ac6f0845908ea2e3a07cce0f1b42187c30d84e51c16131c66440ef9c8a187c30d80ee81ef45d403540ef89ca03bc71c40398072390a077c2af17e2131c6d64069800e34a201cd1c10072001c2df85c9080201a40778d0a80d3100401c80070b7e172407b806901de349207bc0070b7e172468e80ef88c203da034d1bb07d200e4131805d03fe469c23a80690eda19a4371871b014a03bc07b84530962130487b917522a103de02e8123002a4542077c47523760fa432d805d000e347c68d831901de04e425840ef89520eaa034c47508020fa432d805d0de203bc0348e0b1c0a0c641cf83b305aa34e2034c3e9080203bc37886a70d0a11d4074865b055e4a14034811d17e6050c0a0839f043a15f4314856b01f203dc0a88493058e0ecc8d48cf7219d03be37886a70d0a11d40038d111a3233d40e582af250a084c08e81430cca050201cc65b03fe03bc6c78d7b01ae00e48e040efa382196c13181ff234e0fa42008039033e068c0778dab01ae367a0d1ce2b01ae3692077c2af2376186c30f84e508ea03bc5f8876d09521b8c47a81a31b46369c18c83ab881a0d920cfce0b01ae3682077c6f10d4e1a1423a82af250a03bc1068bf10426050c0a0839f0c5215f42b580f901ee124c163819f19f6433a1cec0071a1a035c68f42639bca01748e08ddb0cb637741f58dbd00ae001c68981ff234e100413180a5019a34d416ac04523c5098e6ed8dd9063236046f0847507d6001c68991a70cd21db4378839f075e0ecc6eb8d350092478a0ffc1ff04ae09546e041ff9b5e375201cd1bb07d2469c05286690eda1a1401c411d841a03be00481cb0286371c23a8dcc80731004057805d000e00e40778d0a807302bc02e800700723464077c06b002a048201cc0af00ba001c09080151c2e01ac269401b8e8a19da003c007003609b4721401ba4ce0b94003c00724ce006c6c3807f029e00ac01c8e0907560ffc7214039800e006c6c3807f24ce053c00e8029007237048568e4280c30fc4702403980f6001c00d8d4b1b0e499c6a9812b2306054413181ff24224744328876d0cba00e40c081731c1e368437491951a720ecc045403984c6006c6f580071a96361c03f9267029e354c09581ff23a2193c3b586790cce094403d80ef00a6029408c83e907e6114c25f8e0e8037098c003801b007248fc062806105aa08441fe811d07390b56714808324ce115416a814f03fe00ac1d583e907ee014c6f28d791abe38e403c80350256488222ac007023b45ac6cb406187fe4aea01cc26300364a2c01c808324ce01840a7802b075611541fb8e3880c34a2c16a8039800e499c02983ff25720cc4015831b217236246c18d8b1afe360401c837301a2019c327876b0d3a486a00dce4300364aec030916b023a05fc6ba411d84c6006c030807f22d6499c0ff814f0b32099c077928b00a6115c25f8453023a36f46b28d4f1b8e01e409581190cf219fc3b587450c9e19b423880a4823b006c08e85928c8328641d3c2cd142d047600d926708ae12fc229826300c201fc8b581ff029e166413380ef2516014c29283a7237201e40e586a3256e1c7c32b868108e235bc14f811c88e3098c003814b0c360fac1cd86410d624374186445784c6)) (q (ReplayFast.packedGroup 6 0x11d47218e0f07e6001c68c80e51b4248fc02f865b1c16067c702820b00b20c6405286690eda1bc41cf83af1c06012403541a38072068c137c26f00d10b561248284834700e491f865b04de068a156c61b0c3e139402c8dd91c4a38846d182af098e211a137c21101ca097491f805f0c3a0a14106d1730491068e0038d13055e068a01cc0391b2107fe04090cc807300e470640f784ce167201cc1ff1c6200e40ff820d04de0ab40c580f70ced04e6166813881ef038c02d80f6855b4a2c0bd807705ce43740c580071a5237e46e78e3901c610341f580d91b760e6c22a8d47043a087c8d48de5036a0ab425d426f83fe38c413781ff1c8a11d4358426f841a07fc01c928b02f601dc00382e704de34746e38df11c5e016c206805722c636dc23482d51a7909be01c820d03fe0b6413744698456032c8b442d985b20b9c945817b00ee001c6948e4500b610348b1839b05aa351a1cdcdbb019608ac22a42d98102001c68a80e3081a0b6400b80452466086216cc00721e63452137c1ff041a09bc314806884df00e41068df503fe11a46f2420d83fe38c410680bd0162186c01c830d03fe09bc0ca82d9042e36b410e86b1251605ec03b8df905d203545b4839b08ab373c02b916885b3186c186928b1bf236b4358817b00ee0ba406a8b69073635e402a80a50cda1d14365817b1b9e379414f82d884df00e40ff826f1bf1093694d8bb6841b07fc718861b00720c340ff820d1bf209bc1268455000e11c46864455a516373c02b80d505d202040bd8077000e187c30d8d29055a12ec27484550d2e1d1433680a507e238a222ac4c101b6011402d81ab02a219e404d42ad80ae020406092b5042e08748b2424da516187c0b5824d018212ec2608dad02f601dc17480d5055a34cc0aa87bd0cc90ab60bd807700ae19940aa8d4684df00e40ff826f08e201a2137c61b061a187c0b58dad05d239146a3847502aa26d2126c0810c3a463c10b420d8c3600e418681ff251605ec03b826f1bf20ab4034805b049a01f406d80c307f246ec6f282af1c72195c334876d0d4e08340e58dce841b036c022807d0c3e1874106821d013a36b41ee82e921d22f042d08e46849b00e40ff861b061a37e430e82471bca194c156861b00720c34945824d07f212ec260846c849b00e40ff8df91bca072c02b928b02f601dc126876d0cd2115471c424d855e01dc353820d0446351a0ffc24d03fe099c8fa424d8c3a00e40ff808104ce085c10d81cf04961a7406e801f002e4a2c0bd80770826030c1fd840123761a8c8f18267000e344426991a5078a0932351c00723c6345234ec1ff04ce020410b821d00724a2c0bd80770d3a371c6f88da500ae0ba406a841322d11a7601c81ff04ce47d430e808104ce085c10d81cf0496007c00b821d251605ec03b800708261a8c20080c301b61a7468a46a38c360c34945817b00ee19bc8f1869d800e344468691d300ae0ba48b4466f800e187c30d8d151b3a37dc06d847501860fec2728df3098e305c1668bf083ff498c0ff46539b324aa469941ff80724a2c0bd8077000e07fc68e8dc71bb6015c0e582af0ca618a46ed8df10c3a091c69e822301962bd410686a70eda19a405284ad1c5e437471583ed1c3d194e6ed82af000e347402d8df10c3e186c1868da505d219bc06d80450cfe100425d84e90ca601ba340c54b2245194e2e385bf0716194a33fcbb70c3e186c71784a709c62ee2337cddb1be2187495541ff807207fc33f90dd1bbe37d4234862921ba001c2698d0088d30abc01c928b02f601dc30e82470d0211a411180cb15ea203c57c84750736373405281cb0cdd1a0600384d3108a341233fc1ff07f600e4945817b00ee186c186867f1b7a36fc6cc82af05d2035441b8bbf176e0e6c23a80a51b9a199c25d876b09821a440d581531a9d19fe30d8039061a07fc1fd928b055a12ec260846d08e219da33cc41700dd19de0038d2288db015c0bd80770c3e1874123816b0cee0abc0e5867908da19fc697822301962be4106839b1b6119fe33f82af08da187c30e82e924ee2efc6988399008e2ec486c83e48cff001c68692a91a0919e6157805700ee001c68a8d9d1a6e016c07380c902aa25c44d489a5044e0e641cd91c50076353233bc17b00ee374469a8d9b02aa032c1748665835626f44da86970736451231cc66d01490ab630d8039061a002c23882638c3e1874123816b04c60abc156846d08ea36ac9548d4488db2edc57a82e9044634ba156cd9d1a6e37dc0aa84751349098e6e88d351b3637840aa82e908ea26d2005c0071a26345468684d3055e002a0ffc039055a07fc6de82af04c618a46df8dbd1b92187c30e824707c634cc1d9822315e1098e0ff8dbd055e00e46df861f0c360c346cc82e9176e11d41318dcc83ff00e415681ff08da18a431c465787d64772329c53b0b2518e620084bb09824a2c30f861d048e0f8c6ef82af0c7237cc69f822315f22bd41cc8af08c7335041f582af01c6015c02d817b00ee03341d980a515e2199c11182270ed636cc37e8047081e01b61b6806c88db11b4314c04521e911c6022805b23c511b630f861d048e0f8c23682af08d211c46f98e35044611d457a44698c3a091c69b8d4508ea11a457a447187662bc45ed822308ea37da236c61d048e374469a8de11bba11d41d98b1308d3) (ReplayFast.packedGroup 6 0x1b6c36c46b18db61b22357c7290e4d1a9e39487188d4b1ca438746a38e521c22350c7290df51a7639486ec8d1f1ca434746998e9e1cfa34bc74f0e6d1a163a786f88cff1d3c398463d8efe18f233ec77f0e7119e63a2871c8cdf1d1434b400f8eda003a336c76d0d3118663bd86188cd71de430c46698ee21862333c76f0c3119963bb86188cbb1dd430c45bd8eb216f231ec7530b79003e31e800e84c7033c02982628cb7014c0b880d1025e00d40a982628caf03d402a91968ca7017c913463f8be2452a314c5f30c15167604091288ad7020488b456981d643b2050c07d0141027603e809c874b020c1d243a981060ea2101c05f0405081602f82048437020410d42158102085210bc081042d0866040821882430174090412780ba049a039c05b00e5026e03e809a813301f404c409f80fa027a092c05d0249048e02e812280df016c037414980fe05220a3c07f028d053603f814c88db0204918446981ce43c222bc0071a4911560038d1e8823001c68e43c5800e346a1d5c0071a290e760038d128737001c68842e1800e343216cc0071a110b560038d068563001c68242ad800e342a155c0071a3109be0038d26834f1a540d34263a476018a12ec3d5083d09363a786ae841b03448e8420b87ae4382100c637218107f602e820c838b163c12241a38be6181a0cfc19f02aa054c754419f9d92055c78f414f8c6e430a09cc0ad0b3503e60c584be818b03ac20f40a5969a0b345b0406b8d9a1bca030c0ef2332002a018c075019608ac01e8088801700c4005807f000e01840c2814f003a00548a88d1d1a3201ec0c2918302a246548b580071a2a34248f58d051a0e094c02a817f007601ac044865d0eda19a432b80a51a3e0fcc86e8d2480d7001c10e8223242a344a030c00b000e04e4005800701f200c4030923f018a186c186800b00d601ec8b580071a2a474c6848d0d00aa05fc1748d0701e204a40cf81911a4a0fcc05286670cd61dac3ad86910cfa06b408c84a50d61067e003916b1a12015403d918302a2069c34a86970eb61d1433e866d0232029422983e907e612fc69240618016001c030813980d6346207cc06b1a390186005861b00620c34030806b8272016c30f806b23c602ac07c4061a2d6001c6888d151a12343414f82e9146500e60788129022d00c6018805f001601fc01c81850dbd00e6018800b0072001c68c813900be444a01cc03100be002c9138017005242e4055806b0062002c0038d1d1a52001c686817500f6097491f805f00fe196c03081a30a4a167410080bf0052053a018c00b00fe00c40c2814f002a00740748007007201ac68c403980fe06140a78015003a465409a814b22d6172c01c829881df001c68b403981d20bfc03586b1000e187c30e8d111a3a342414f839901de34a432d83e28063002c01880070072346209cc07f0c3e483207cc16f230500c6018800a81df04e45ad4031806200e6072805b00fe187c0359173002a4522018d16b00fe001c6888d1d1a1a342412c8175053e34a403d8057000e098432d8d1f073a0fac052866b0eb61a8401881fd038a072c10d8d12806309841e2400b8072002c6c68d971b1601641f880ef01f2360c6c380071a16038c91f8d8104ae469c02f840d00d635f400a8031008a012410f824d1a5a36246b080cb076e05fc0a040f99b0e35ec6c182e90c360c3413580071a1647f46c1923f1b0218746be8245043e2862077c00b1b1a00e491f8d971b160c641f8826b1b0e360412b80071a16469c02f80e50cb601846c78d9506ea03bc07c8d7a81df01640ba80d70c7d002e0cf8039001603bc6f580071a32038c91f8dd51c12017c30f861d081a01ac6da8245008a45d4024821f1aa634e41058e0281df001c68c80e3247e017c30e80ee833f002c0cf85cb081a0a6a126c05f041b061c090419f833e0abc01c806914aa001c94784d2833f002c01c923f033e017c0038d1301c6376c6e8861f0c3a10340358245008a45d40248d511a6a34c46eb820b87ca055c1db8976833f002c01c923f00be1874074819f01df03bc10680e904ba0a120cfc0e904ba01b414440f9a2e603a412e923f0c3a0b54077c05f008e4542036c00705fe345a030c25d0a661652005c039247e469c0cf800b1c12390c135920b00c236840b88deb01aa48fc0628e0500b2029433687450e3a19a43b686f10632375467e861b0c3e382c95d840109ca383c23a84c701f20e7c5f884b10ad215ac1d882ab05620b82005c61b033e0c3401c923f001637c46d28ddb05d20abc960867e801700e40cf861b061a002c03680ef25420abc131805f0415084e0e681f681df00e40cf861b061a002c91f806d1bca0abc13180ef00be01ac30f861b015602bc10940ef875603bc1578df71b560ba4126406d807209ac905806c84c7187c30e804522ea012469583e5134a26a41cc89a08417039c035406d807209ac0cf861b061a002c0bd923f018a469c02f92bb016a02bc05f840104c60eac156866f008a115c334866b0eda1d6c34286a70dca4a142ca923f055a05ec02f85250a6601b410583671c4a38846d18e2708ea03642d08410801748fc005928f00d1067e01c826f033e00e412e920884170fc41f58e208347001c689839d1a3e346c693825707d6016418c83752379067e01c923f234e340c0d18e091c1e)))) (q (q (q (ReplayFast.packedGroup 6 0xb941864dd1810237446f7815502ae3c626f7cdd100fa020475181531d8537ae24c81b502d521b603e807f1bd621b424f816c9bd70afc2ea85891bd637b632e87611a1537ae03e807f1bd521b615f85d500fa01fc41490a90ec221b432e8deb88fe05b2436c57d10d937961cc84769bc717bc8974dd99bb20a7c7838f4d02b23ab26efc6bb1bbb04441514dd980fa01fc7be8f0d02b23aca6ebc6650c8e168a6eac6990d891d363a686649ba7199433f85049ba301f4040807f1d6a3dfc0ac8f0e9b9f1a642b74dcd848e02cc6e64dc589de37126e6c0a70511372e0f882489a0f341c2b74dc1854637042fd4dc98efa18b20eec2bf03b9169e33286470b4d371e2e7829a9b8b141c2a788049b6b01f403f8db39b6636d26e1c5e31b8536ce6d98f1b02ae3b12322c6450f0536d66da8f809b870a8c8988dc18c961da2398c1370e620ad26dfc42307c536f625384789b77020403f8f9520160abc8194db98c92110a6dbc02301620482686cd0d0cb934ce69984408bfb17542fe4db59e22056475b4db382a605547524db182ae3b326d7cf2f1f2a055c774450386fe140c5414dad809a02726d5caa5151a0cac53d41dd8afa082433391db0565076e0ed81dd0ba5356e03c824f1ab5369e07684209b4b01ec1f986cc9b4717943164da18312030a6cfd03906fa40f262dc5530a9e316a6cec57f1ac1366e2a4854d0a8a315a6ccc54d212936562a7850b1b27431c2fd4d9185860bb26c7c05d08c5362e24c913e9b13013c3ad4d878baa42ac16192249b070b0c13a90d69aff16946bec6470ec935ee01980351d5535e623a839e8eeb088c0448663246903d60bc80f5027906fe357866a818f031c01981bf09ae10740a8877480ab040485c404380aa010a6bbc04f005d35c6290858b0b1a02820c6c18d01f6048a08dc173235a046a392c48909921c8c39287030ec2111422183710b6617ea6b7c6a70f0e1c5c34c856d0b6218aa6b6c23f0517037c04e4283851602b414144ad895a18aa6b5c49f012e05ba3b6c76d061d35a630b8d5f09521c063808d65a16618aa67ec2c919f91db63b684e89ac313b42834d5f884e110a308c6150c2213b48e44d5d8952485c6acc4cb1aaf1abc3c34d558c6a189a6a9c49519ed354624a84489a9f0d042284d4d8b7e189a6a5c4491a8f173428d4d2b857a34aa6a2c50507831b6c39e435d9a2a0f021a9c35300320d726a0c6650c8e16a269fc0e1013934ee02683cd1a730c6c1aa4d378b9e1482699c6a30cd534c61fb80c49a5f18cc3134cf98af233e2696c7030e5a14142db84408ae315dc2b84d2b859a0ada694c1f10535349e1a5844e9a4b0d14691c4330899347e1a284509a3b18dc26f4d1b8696148268cc54f0bf5345e31b81b50615345633e86f49a270d1488e4d1189ee00ba687c4a708f5343638284429a17177489843bf881216041df4d0989ee13d40174d078cfa199a682c441064e05bc1f381990806133a67ac48319e9340691582ec845f09d4117468ba3b61a2a67cc07b00f233e267fc7610e7933f60cc830a99f71d848984cf989de15ca67bc6370c4d0aee14782d3057533d6214847c982301f406e80c297e3013404d46e38dd60cc418d81c2837f03ac0df46a9a39e1b8a1b3c3670d52014a0a0c0cb076e00fc0a04bed893205ba5edd02906e6409a5e0c261177f0fec2cb4bb18b1e0f92273c0af015a1662270c4e70c461382174c101028d098e072804921d105d6174817504c52e3e0bf829f022d2da60fb829105312d86066803f077602325adc2850182107a5aac18903812d360cb84bc969703b414244fd89fa174a5a3c07d02d92bd612f82f310892bc618e835493130c1431348f588661122423c3010c4d21160768288906f037c14447bd832a04823bfd1a323091dee00990f28ef309841424777817a06e23bac3ad01151dce074841e8ee3438420e41bf89ae06fa3b7c49b0c4d1db612f819702851d5e0cb87568ed710cc8a6476386260d923adc31d06b11d6624786188eaf09b487f4753a3ce06a23a8c197097d1d3e1c480708e8b126c225473f81ce43ca39cc3590b1643f237bc6f70cbd1cde14a85d28417037410542418482189a398d1db0ccd1cbe01683568e5307440fb472785ce0b8a38fc31306cd1c7636486188dfb15fc334440f8dfa103a18bc3430b160c5c28d471b8a2e0d6238cc17102a600d4131470f81c20f5404e470d81d606ea384c6190dff1b24176431d863e0c742e946fb809609041ed809c8df309b417146f78d36078a379c251019600f411586ee8de303ac20e4657825a195a105c4230416107a377c075235d050603a81408c77016431d46ed80f248e2374c4a324ad19ce12c921c89a703cc339403982e600e212ac17324b9083e12a820e80cf001c269405380a6019a031c05300c5019602980648a13175c284413d80ee04f2046c075011904fe03b813e86cf01641b3408980ea02221b2c05906c90da602c836883f7015c0fd411980aa046208dc0550235045e02a8116873f01ec1cf408b80ea022a1dec409077911162ec84448887176422144418bb21102373d0a72149142e2eb850a8a0b175c28245078bae141a372c7630ead1b7e3b1870c8d771d8c35d46db8ec61cba334c7730cd11b663b986f68d371d6c34d46758eb619d2366c76b24f51b2e3b586ee8d93) (ReplayFast.packedGroup 6 0x41d41f9821502821e8e11190108f3309447bf80d10a7a06044288f5509464ab4003836d20963f94271862705ea1e8c05d80a9083e163c3cc87b29fcb02e405b863705c5214629e84a31b1e017481d88511ec13dfe29e805b1d0e017472c8f1188b23b3e2518ece9ca73dfc79d83771e81214622c87ea823714f402d811b1cea21447f2836d017602a4211903b10a2128c6c7836d00ba0dcc7b0903908b2402c8708e530f512146428903b06ee40f243cd0ad218d046e29e811b06023ab23b9d05f06fe41f21fac37306f241c208dc4a306da1dcc2718ead06da1a1c1798f110236128c6c7805d00b6399c7488e59098e116443c411b87ea128c6c7805f00ba01441bb8fd11ffe3dcc82880cf025a11643c6811a9e230db434388751e2241da863c05b22223a62856c37706f2422a3b9cfe50c4e02ec05c80b701520bfc0e084df0ee6163c143500b817602a4805479984ea1e62854c80304ea1f72853c17f2559429602e8f6c9acb1c4c2ee8d648c9b19343894881892e0d52428c05b1ce91ace33686b29033220442882751031402e1e9841e9fcb02ec02d8021066201827cac0bb01520f1c20f4f8b804200441ac858b06a93e1e20f858b0acd35966b2875c9f03017c7fe4f0ba0ee0e0483e453d9e7614f43fa8f7f06ee3d147a0805d09ae3c247858f229eff016c72a4f658c7a1d727aac36d0d0d14f6260853c9cfb0dc473e4f3589de15e4283453d8a7a0db405d80a908463cd27a7c4f30a393ce62e685c108cd3cd6419805b1d213c3e2b3856509e61482771c4ed0a091c962fa8f0e8a7b20cc1b680bb01521c9429e837908463d0a29ec83306da02ec0548ee28a7314f42e085388e4b20cc1b680bb01521c94771c4231e713ae624d913e8e4b20cc1b68ec906e61a1c79a87251d72159a763c0b70152070275cc5411d920d2c40387e50e26122c88f47259d921c92729cf61025a3f0238dc02100221c6a392c8070e4a1f9a44dc89b1f06055c763489b82b2054c75c48339dc6226c419805d1ca63d360958f6c9ca720cc79d4e51825a3c22726c05d1eaa04ac78e4e4b8866349e24d8d269c931774315411b853e096408d489b906621d602d8e8690df163c04b83e69067102c764837506de226c389875f0eba1c0c859883310ea122422085b30c5520ce4198ec908161014437836f06ee0db402d8e7f0696159a419c37506ee016c74c482d85c639da1b3c3671ca639240aa8e5086cf0d9c72681571cb50d9e0ac81531c950036419882c800b003400283669e3f0df47b24833881620ca1b2c64f0dc20d9278cc58d0c4d3c4678c8f109e37016c74b837720f53c6602e83771eda04b47e64f118f563b8e20587b29d933b247714f0f80ba10cc2334ee39dc60a9402e8f771e0e02dc05481c11faa3c2e09687929e0f016c74b4ecf80ba3b3a771cec9207d3b3e23187ea9d9302ec05b84ba8e4335943904ec5859e44f4761c2eb1d6f1b243c44ead817202a41444ea38f261fac08a87d08eeb34dc14b468989e614ea343c0bb0152108a31dc63b03f5198689b82ec855f011475141d980320084013802d2146113209ec0bf015e070209cc0af027100260ec919a80070abc1118661027a000c00487748cc31a2434386ab0cc21bb400280888eeb093c3ba4ea981ba058c04c4ea58646174a751c0db00dd391e38286d29c8b199434c856c8e2f1a6438b4e3b8ebe1cb42824735890e0a3c09b87349c73177c2fd4e37886a0d5a71ac32d1c6313bc2824e2f89321392712c621243d1cee2bb84a71c4a16dc2d9873b0ad938b6721826d0b29389625385771ade3892715c57f091215441968d2c9c530b1c7144e0f89e6383a69cc51d0a36013c69c4e298b12021c342c6650d0a0f0a6a2c57f09de35142b64e2785260a6a712c481094e11da711c4f10ad938862c78097048d387e19c8349005d36461678d909c3b01340504e1b861209c42d24e198db61d2a70bc5f11c2b18d43044dbb9b761f6a39cc08300fa009c009873907bd384624881071abd383e2ac851a9c1b17b427890ce9c1714742e782969c13101c2d14e05816a029c2114e038ba20a62700c1bf099536ee3d88dbb016602c41724dd1882e13a26e2d0b30c59346635184409017123c4364805893e0f8a3e7c6690f871d7c38947b19b6e0a9440587b10fb61f0c3e748018c321ac490747c38faa200440280b3004a466c17f82f31b9638042f185d50f8615d42c787bb0582371433487f90ebe34626e2c493090e219a3e1c5e300fa020412481e122621d7c39688910f8615fc6e287c49b9701f4040858d1b9522466e88db5055e2242400c07d0102091c12185750b1a20140f088010ff21f54277854f0bc64322700c07d010201fc0b3816d05fe37fe31282468f631ec43ed4dfd80fa01fc24e816c9bd701f403f8dea9bf3125489f477b814e1dea6fbc5d505a60b7a6ecc2d30fa9224603e807f1bb236d2436ccfb0cb91ec66db82a510161ec417a886d112208244004891816600948cd808100fe3d3c7c38f8b053e1f52436c86d112137c6113821f1dc51ec66db82a5101621b46f887b111231eec09b87f28f63029c009807f1bee082487987b10f8a22440ce8f4d1e1604ac72d4df7810201fc7a7808100fe3dfc6e88f0f02521e426facecf04463f926f9c4ef0a0d37c631b821d016602c405382851bdf)) (q (ReplayFast.packedGroup 6 0x60618a83af073d05fe0ea859c82f3040c85c411782f204b43bf865682270ff425d40fb81f647ea086c59301821652046c5850a0900762ef84ed1c7617ea006c5852191001e05d80a900ba0db400e800d021a0ddc7b98423001a0074003836d00ba04341b98f6706ee3dcc0468eb102263d5c0ac812f17da1e3a089c36d021a01741bb8f7306e63d9c805805b05b24382086c05d00b6396206ac49f02dd031e32f869b03c9022e0b1809a80a3120c2148440808718ac85a9130807306fc2674011a46a1aac6ad400d801a2f6c003400f82b2054c75e400d800e03c400e805b001a00447338173001e0fb41b0835f07e23a443d787a902323a34392867b07461e9c8e78e7f065201043d2808b0792393a007c00d00b6001c008878b1cce017c73681ad003a003c14f8e770072016c733801d06da3a441b781cb1cfe1eac4408fe509d100e60b9805f00b639b407880bb016e014457a8e7104a2035431c80430cde114c22c8f07097a02e405b84c10219003e3c5817300b6017c73680f106da02e40548051007219ec063910901ae032406a8e911c9e39c40468e7f062601040078e6f04660a12063c05f00b639b412882591ce214f473b4011801a06b400e800706da016c0088e9106de0fb473f82df02fe060408980f100b6014408b91090cf601d403d800122f2393c74683cd018d060602d80b901b20972089c36d00b600740088e9106de39fc2688881017602dc0c08f1b022607ea0bfc05b003a004474881ad000e03c400683ed02fe017c73680b9016e0a7c41644d1835a0074008805b1d22001c078800d07da05fc76342df80be016c73680b904a209768738e7082ff017c02d8e6d00a20bfc17a8e711cee094406c829f02fe1e2c8844011801a00741b680bb01520044211401f85e2133c35786d68023016c26b8d8f003e3a5a006c05b0cee06b400e800706da02dc05481291cce003473f836f06e23a4474c8011038206e426e84db09ae11446c78e9708b221cc194832d10c621f40f3c58b21a10046343885121c1003602d80070252399c02f8e6d035a0db405b80a903ce3a4400881c105ea39dc14f800c80230db400381ad00b604a473381e70cee02ec05b888100220c0c26f862702273e2c89f84be80230db4440801d00b6001c0d681291cce079c74883ed10f2017c73680b9016e02a40288021002206e40a881fb0c42439c7c585131ce2112c89f835704a2036486983ad07b62064727811300ea00ec8e141fb803a016c74883ed222221e4690805f1cda19dc00380f1035a189c3cc860509b239c46c78e9704a203640c084590f1a220c8ef829f05bd079e02d867720161d4a0d6c00700b61e4c0d6812b1ce906b602e8f60821b1c9c0d6408d817602a412e401f88b21ea200ed03b003a20cc814836d0f4600740038875006a008400890a5025603c400f808d1f020944106864f0ca2464c8bc866d021a3fc40e381fb0a4a13441ac84ff03cd1346063834b0ac5031e05480210022026c1aa815109a9023602d83c506da02ec05484d11e1639343b8401fa14a0db400f8f0b1dee0e8c09580d1017602dc054805f00a23ff47c4907504a2083417a864f0ca2473c063871b20f5007e85280f10256034401a836d1f02083432786512346473c8bc866d021a3fc477b81c70042004400f822b075a079427f8356803f007c04687b3043a088c40b856b1fbd1c6e0c08da4821b1c6c21f810c902f01747ac8feb01e22e3a3d1c875000e00743d1881717b704ac3c9481f84ea0b0c178481780ba3c7c7b547a390660db405d80b90152007c5ed8f5509b611447b78f87083e162c2c782150f46207c40b832d20bd1e8e3d18ef690a30a944284f8981a2017c02e8f6d1ffa412c12890a69edf0db405d80a90846016c1e290e09ea33d441be837f20f13d4682e838120c139361b68f0b20161dca419c0b921cd1d4e05d80a921c2108a268cf0b07aa1dca00ec875003a39343c9401d80ba134400e875302e63db23a9d07710ea001c09780cf006a072c3a944d5887e042a0e5c4c1039500762688007016e00740a8815309aa051c7d144d5800e054443a837d09aa02dc00e814689ab054c0a8812f019e016c1e280a900be0174028801111363e247c98f511f32026c0b983d9079a0f6c7d0879900f60fac7c8820d04a2467a268c83302e601740bb8f6f10ea001c097805b078a0db47aa84d509a23e947c3816f0f1d20ce1b680bb0152108c43a800720221a5481c91e500be3ff4419812f06da02ec054820d0f1e107c05c80a91ad60f541428bdaa07321d4003812f17da3e943c75011898221d4003812f019e06a47d2c0071067054c0a880b7003a051c7d241cb898e20ca045c1590115003e03c81cb001d022e064808a91030084008849511013e562e6844e9f0f02ec05483d7083d3dfe02f85f50a7539f61ba8e7c9e231c4c729cd7d0b451d4e3a9806290a302ec0548f868f6708ac0464799908e3ab229ec2f31d591076104909a841719243894141859e368a08dc5d10b8a11aa003c00706da00840088141092e12541aa811a8283394c003836d017602a420e83d10237016c72a8f3b06e63cda003ce5300ba3c2429e8f1100be3ff402e8f6d023640a429e81811efe3d54003836d017602e40548051003e09443cc812d1f9a4384805905f04163e5420f8bb11dee) (ReplayFast.packedGroup 6 0x19942778dce990b1c5c2b64b15962a321264bcb87124e045464b46df885a129436f9236a313175c74650659ade142a77ac32920d241941d98ef49c8f09ac00444459c8e111285bc0af0979369e85b91308dab191c36a42879b4e03b40608286a30f15740d1518581fe04928bfc0bf0841453e1cb914ea2f704a426545a784ea0b0c2d3517984ea29aa8bac3fd0dd545ce1fb86ea8e9b09d43a6516f8e2211e28b6c1f50535459e31a82a50c1d45967b29163809a05b2296c42d094a14b2699c3291a65458613a85a4a2a30d2428f5149944a09d45365145839a14ea8a0c5e90c5544ce33492bea25f0ca488d4f0b89e63c2a894c53b1e16447e135919a98eb13cc28f4c6798ea319a88ec27505e1445e88f91309ecb05a40b680dd0139327600b802d06a9319e633848b09023192633cc67090a32726dec4291b79356e2ea85df09e23d946ad4dbf8bd218b205ac07d0106029c05a8dbea2271224222511189e215ba436c5d510d906260c48168a213127422850ff9f8a41442639054968f01fc5a341df89ee077a87cc1c102d543de0b4816d01ba0702878c017013937d66fa83e48353096c10a410b821645ec0d450ed87321cea59fcb3f0af615f42bb8b1896572cac66a857d16592cae2bb8583165543a6874857b0afa2c6a874cb410b123242873c6210c0d43962ab860ca1c7170c3034ec39d8618b286cc5770afa2cc2869c4ab1c9143366bf87129a1f162c68750c79b1a0b3c761447d826a11f23a5c56d0b6218b2382c7050e9542b68ff839099d312a48a34b3f99d2323c2c48b3e8e2b123424589da8dbf1c5436f852ca14f0c6c1d44ce98b02160c58b4b3599d2160c2bf8b3499d333a42c38b3ea14b123424089f8a0eb12ac2538cb8a0c341846668487140d4186240848d13f9417624089609ac7358c8984ded8baa37b281cc5f50ba5320e64189df0916281a641c493091a320a808d14105d9402e24989629fd70b3c86b49e39fd6120424389e29fd7327424689e09fcb15e46c98e309fbf161c3344fa5865a38c468ccd190e6527d624889f49f4716141978d329f430cb422049f5890612244fa4f99809e0d627c9c4291a653e461978d2c98eb120c247848918e93d567aa87329f1712a43154f89891e1992688c5230a3a0d3c688445b8d5e1a9435185e7084e12a422d4d338bb234ca7c3c5530f153c6e2ef8f1a9f0b012c0504ea586423a9258ac5791629321664285870b0a2c5a642cb350b12321258ac57d0af62c524ebc9d71f0a274c24589e29f0b12342498c6693af123c244849113ad3e06025809a98db27ac2498c6c9edf06843844f6b859e0bb27acc27104893d5635184449e3f0fdc1d24f1b8a8a17ea785c5f50a6938062548e009e0f4144825836f20893b1e1c6804907291bfe37f87889d1b13bc2bc8e7da20a141a722c4ef0af23912726c2ff21e603ba6b4c0ad015e35a271dc1a1033624fa71cc137139538d62f384ab239938a66ab84c89c47153c2a989ce9beb0cc41fb83e68f571eac4dc4df1817e0b8a6d8c1a11161367e01583309b3b00a4015821b01820cc26cdc0bd017e35a267fc57f19fd365e0cc82ec9b1b17a4167862c9a0b127c3af87670e061abc6824d81884603ac0b54d6f8d461cca6b4c21b1acb00b419845938bbe164c38d48638a92315443187829ab7152471c4d218b9a17042304d0f8686383a680c0eb084533fe2a787ce99cf155c2798bda990f13b42a1857f1ba531768b88c5b8e92168a62ac5e50c552f6e2f8853488b7110422d836f09910b7e21d85d284bb097416f4b8f914a367c73a4af5820e44ca441c27f0495220605e81c0884b1094389452b86c614aa39ec54f1ac91b96372873d0ae521f6196911a90f3105c26f487586861482439c6990f0a18b2437cd01215507ce1a781f30a41218e3b0871290a3068401c483389de205a416c3c10a0d20661968d94902f177486447b384b60a223d7c75f0bf51eae0ce89048f5315443c547a7a45e18b2001c25300051e962498e288ddf032c3774117819e045a00ec54500391e8e07180728f3337c46fa478f8bce35a21b0c40306c1057e160815e8f1b00f43d9477386f239f21fac3f50ee51ce624b87388f1715e471a477f8aee35ba3b8c54518b51c662408d0e8ddb04bc38c425784ae1bb2374c1110dd1134e09784d28ea7120487c41d783ae080a0c0c3eb03011c9e24f886e8e3715dc71146ab8a86367234dc2cf22791a1e03b807b1b1a01e46c092b91b2d19ee0a6802b230602fc198818f0015008605c80b7004202ec19882e5001519be31986288cdb06440a4465f879e08e432f809d002e006410a80c10749197e05680af042a00b41d2465784e20c32324c6492161193e0da8e2e8c7707348cd459d839a080a2cac57f0a09164e67f9130800b03440024175825e00d40ba456b81c2027a29ec3ff01ed0016002863a89b7120c26d44dd89ba14f42c0857f190914f626e8ce90b0a323a26ec5770af615e464344db8922123c4ea400f801e36c47c244d9892a112a26ac94912420cbc49544d181da03a427041fb8aa207ea1cfc5510a961554673436186ee3d421afca8b0a922a1212ec25d22210c56072828885bf3a6412ed0ad1e15096654181fb8aaa2b620f2c32f065a29e20e5c5430aa2153c62e41bf98b2366c62a415f890e057a0d6c4fb005d))) (q (q (ReplayFast.packedGroup 6 0x159a93dc2e524f302b420f466d89c619b422552778cf60ab293ac62707a603b420f4b098b0615fc5845273815602fc20f5271892a13a2936c01524d949be14782b498e706540934b8380f201dc75a4923924631cc08a8b82a4db00ac1ab4a01833218dc24a915309d122be50088af034a26ea935c63309d1436e0ca90daa4d313cc2ab851ca4cf18ec02380ad21e5499687b89b3830e05a2480c127024a02ac00a806e915724040d281a111552406480819d136506062d181811c61064e0c98126a4bb1244436525b8c66068a92cc5f30c1913e627c853a9cfb175c2fe85b11cf93dae1628f6aa4af15246fb4e1b98b63cd26b0cd610d561cb416487491c3546de85184489b8b0fbc0c18dc485af060c16b91b6a4ab10ec23346ab9b46472c3555253858219a23e7c5d50582124c3e751b781b20fbc8b4450789de19fc34c91b70a0d317662e856ca4a3440c230524fa25611e26e7c5d71b9d001612880048ca3160454c46458aee15ec54d41858bd2191489e413f830a051a079c03501e6054c067813f0ca201927dcc2fd0c4d3d4e7dc8fb508b23d4a715c40b0afe38aa7abc05d1eae11647e652178bce191490b5249891619a2217c0f1085e1172836c37320d921de3fa84a9094e21da6b1c4891ac535f66be85faa48b0a3431e4db99b7217ea150c28f05960a828dbc9f503c2081c12251a38e06446a8c7c3451c1d21e624b88789763025c5d85007892e468a718c579236d27d62bc918e8c9f18dc32749e393ea278a0f9c58f03e5346e2bc8e308f1b162c68d40cb81961e321f0c58d200d0f7e1f0862507bd3f7e2eb8fdea48313246ab862ea47b09fc13e80c2a477121432e512f891e44ba91cc2930531481e0759206a38b07842854cf38a924712346c4870852041c221868d02bd324691c8cf30b02324291cc5770af6324a797cf2f1cea04ac7b052378496092413e821aa46b129c89e4883811e220a7f0c07f00fa3f82900c07d01060f921fac3f51cfe480474c5233a12241ec1bc8e96a39301fc03e80a7016247228f9c0db013947b627a833f0a35000e06580029f27120c7c94651a322194287cc1b517d9239616688e4a0eb0d448f9500789ee07ac28e5005815a22027f3c1852171333683a91ed199933060ee8cc096d707d45b54fdd867e10d422742df8bea0b7a3ccc799200a3b541158fdc9fc3029c05890f89dcb3fb4811822b1ddd3b4676890071dca089c7f34ed19da2087c1158eda9da33b441118fe0a46347dc005522b949e123c528522787f212f2912c0e90381488e12d8216a443012403851cf8526473a90ec2c31d85073e0e78218a4371c4438c5027875213d418d85209ca339647918e511ca9046607881189cb33e7472c812f1ead3e76094812b1ccd196e7e38e7f204e3cdc32d8f9c84cb099410d5219805a00a485c9181017e4846198800a86430c841d251a181564682239c6c10eaa11cc15a42559fae3a648178f7904aa40020a2c14502d2061c082520d8baa1f3a902c2bd059a0bb2900c3711d0d47568ea8f3296d747d414c4b5796ae2daa8ffc2cd168947c68f8926f146547f607f85d2a3f3371c28e51f585220a4c01751f3867e479a387c04d0e1d47c616782d3149547be00387e29b4f17746d340438bba010a5b5cbc305a62daa8f6c4a9196547ae16682bd0c5e48bc15b51e79c4e0a6c148802e90df0b2c15e886ea3cb1274851844aa3c70a9c14e51df83e2092a8eec2cd24d547567b1812b1ced24be4978939095624c25d9c4a9094e2aba0b2c1650c4d2d765d982d316b92d5e16782cd16ad2f8e5f084ab17c5474624c8d2ea34f17748d34bb1893e2ec28e7d0b902cd0d7e1af8a88a39307040b351c781fa119a6a0c4071a8138d62428e349a8316046a051c58b0217f2405c5d51015470e24c8cf68dc743f437183a1220547068598d8ca37f10a4241916ea37b119c3de84609d8f0e5476390f29a9f12646a751b9840e46e28ddc5c3089146e61cb8572a36f13bc2b64cf18a8e33c28dac5530a9e2a22218c4ab086146ce2138aae8caf455486682c90cad46c608a8f60886310b42185199865e46628d5c6372355316e3968c5aa35f18dc8d6c1b5093213a28d4c5e9059e46a28d5c5910c4d45be8b786669be7128c271462b8bce37cc31551a984ea3b0a8d3c5e70bd22e5a8d2c2a50615452e2f886332295468e3198dd0a34302bc25f477d859e1df46d1519f9a7e2fb28ccc32d185942fe2a182208e2f1c5c85f51978bea174c0d6c4f90359465619d844ea23b00b40fb4e8d8bce045434d8df3a44611726e2c25301b245a26dec48915411ca602787288d7f12242538dbd0d7e44f2112c54f0443161c2eb82210cd2199c74687490cfa169410f918e844308843a4872d22e237cc112918e8023093c00847478e5a48a46f94679854e0a6231ccdc50e8d12c631c867909613e962bc85511f49356636d86aa8e6704d40b4469d8d3a1cca59bc55b034518a631a82a50c5120b66ac862e8e3b0b0c38e8d908073102401c422983c20a5a110c4ef0b4a0884114882d231d2cd633486d122391c8659a85770afa15e459b44cb8bce1c842655193894e12a4658492f894e12a4497487390e6463e277856ea20b4414718509d89121204650436b86d616a236ac275213a1b541754f5d822a3d728c5c0e302dd38ae7158c5a9b9f) (ReplayFast.packedGroup 6 0x4732966c41f09d103ce09780f2a34b18d48d252cb86863c4a4b8d2cb12e60af44b852cb85860afc4ce4dab858e0b0457d41e583ca36ac54a4777815a1dda964c029005a327468883589b5736ac0f28329150507960f28daa813f037404f4d7986620f7a1b2c3f31af1014e02983ed06c94b1e025816c9bab15bc6ea82b2a58b34240f88d12a58707c48f34d3783e233c631290751a6e0a6a39bc7370c112d7e8ee8b5e99cb33942a1854b15053396542855115a50e7e2a38ad6837f06fc1cf8cf10aa615346724cf1873e33b427f839f19e120662bf8818a58300a400a81f6a57f011c03852bb858221b295bcd090a3d4ad620485a286470c8c1d44dcf8af2373a959cac309de2afa958cdc70a3d4abe197808ca2a30d3435e4ee789e615648a84edf83360bb436484930c3104c638981310d061d9a699c5811a6534362488d0c9da712444e34d0d820e34325a1cb431666102458d422384463b9c769821f1dbd4ab63108308a557105c0e152a9a326332a25ed10b09794a9e5b2837d1d0d4a962c7841ea5470e643bf847aa5433c547214e198afe150c27685a31c3214120d7c1af1f814a7e1498d28a22315dc88851c586823a82689c58d0a4132562e085c31a2523de47b85c322712f96800829f1ef123de47b8a3f05a6369a492c327072e2ec247bc5f5147e24942fa8ab11a1628fc47b84ab157923de213875d0e16176c22e811511ed249664a8be5124a370e169828f022a370a8dfc209051e0b4c15f82b2a0130afc52b4fe985360c9c8e24441884e0cbc24784409fc707bc14d4d459a8a12442468ca887cb0f9407080989b4317648df48ef84da36821e6c3cd214d239647282cf05a623ba111c2232012089c7f442238456088c7f147718c4605ba0e5c3c91a7e006478f41bf837e1dc40e58c629aef0a546bb529d883e3694211858f19ed4a6e02490f2a5330e2c94b474f80921d3a38fc3ed06de1c7a6d2c41f092e108a0bbc1771b494a5e07380728ec70dbc3b1525f81a2497a029c37700a547f607e91fc9aef0c746bb405381a6014a87ac04921e9478610f820e977715645b3c58d1e1d023e047816e96cb2d9473f837720d12d961b783731d212d465a88b6505a62eea5a8c2cf059a2d425a9cb67059e0b345a94bb996c60b4c5dc40cf819e478294aced1001e260a1adc04f06b5007e162848d003d2146162885091cf06448c148e591ca239a947d293251d2d3e16682cf169d4a4e94981a5033a255a949ca6d0336258a947c8c9117a068444e51ff859e47fa946c2c5057a267a583cb07092225d2945c37706de3a0a900c37b20ed40e607280729fc334e41a94fbf802e00b41ac4f51886640e23a9cd570ea500e624580389d6b162c7a844438852041c22146938412020e041807d010201fc0438ed91d6a0e6409b884a801f003c3494f5189360d2c9004f2d868a23d268fc4951a3d32161cc857b190a11da793c6231fc1391611382231e4d36d62eb8e449b07163c8684b478b8a173c29a47e18b06360a3edcfbf025a3d7a377c12b1e5900ce01986ee8fab15041bc8f508f771f6c6dd81c10f761f543f080b301620b2c16d8db50162029c0dc41c180fa01fc0b380b1014e070424c8b469d83162c05a83432401226e0ab8ec08d23226c3484851891a2142688c58b1a214a262e282969f2b162c28d453f89e614fa3c6c49b06963e543c652878af6124c3344d938aa6364a6a2c9eb0912281a4f2c48d091227921f1c3e707c60c9c1cb8d44a507092406fc0df0135429627b81eb0f1933268528a03090e332293fc57710d9481e163848d0cd147ce1978d1aa397084418751918afe17f26cac57f1b2945de1e480e107ee107a891c1b509c51b868bb85048dbb1b8436e512187aa2fc2882c57f09da374a86bc57922093e1e2f482d3058237227acc62d23963cd2175c2bd0596426c17582071eb13d8615e90d68a0f09c42834f43a38e46f229fd23f0a7d3cfe69687ae8e5f005c3974f3d8522174a359c58d03e23d3a295c58d0a3909e62a5852a849f05941ed858d1b59078e068824f039200dc10f82790d66078a791c4a71c913c762f084a52241042e07881730215011602291f29e2f012c69f431ba4220c6c0054d939b263e1a6f2c42d1bc93c562008d489e27162c2914f0d893a113a784c5430bca448a759c08104ce481a5dec15902a63aca5b3cbbd05a62d9a753c26704353a8624d84509afb0cac0464a0189be03ac27146cd8bb2124433446918d223a9a336c66d1d411a4e7558f1502aa3c8a348cf1d02aa3c4a336cf0d02aa3c5a1f8c3f115b22b942a18ade8b5335f42d443f187e22b5c2a48ad287e315142a78adc85a300f411580c7019506be73a812d1ec106ae7ad812d1ce1009e0138356822f0fe420f80ad032e0b92064c1db042901660ed821a807728040cc8637092a00ec27192871ca100ee064927f00b200ec21f84c105ce06bc34a8675021d01660cc8637092a016427440f59e860ddc79e40598332021487c86370cda3cec02c8495033218dc2718df907f21d4202cc05905ce032493f84c114023c540b881ab0d264644348807525060e8c72a8f331e7e3c241f880f5022e0b443665283a5064a1e6fc8495032a4a16225843702454a0e0cc8637092a138a93fc1990c6e05440aa81591e2a19b624a866c863f0c7c1ab527d8bf2)) (q (ReplayFast.packedGroup 6 0x2a43fd82a70ab61f8a05bc7fb0ab21f8a02fc0b70172017c29c80bb0b3102de3fd80a99d461fdc05480b90a4a02ec2cd90950a86200a054c545100e47bc2a08ea3232a1f7401080b7015218143c987f709da06ac3e583b11b0606e43db900703363b242518d8f1eae1faa0d5c8030afe02e405482890f261f7402e805b058642a478d81ab06d61b44201872d071e0c9c2ca43b1a3de1f9475187f710061f742a087fd07620af43eb43b18afe175c02d83b50e92168c201838f064e44141d883c09d4715140038ea30fc615744034ea38a8a201c8f7805b07260d0c1ca80a90176108429280b900ba496c2cd8ea31ef53ab682d8ffb0a4e41322a2c7931d5a177c40185490bf61da4364875f22e23c6c2a287cb03e21634122820722221ff22a2c5450fed3c6e3ee805d00b609d40d5881e8a8b200c00387e31e361d7c39684ed0a8a165419384ff0bf2149402d85610725433e2bb90cea613025c2c7824aa55716348e84e0d8afa3832900c4591eb51a762c2869c8c9319248dac491223511e62418478a32b02ec05c90798b32410a838ce031e1941b62f8860a9e43125426f47478af21d1a76cc5770b453b2e24392529d774aac7b1450589da150c2824c878bae321a4c3c2bf0582261a1b0c3611d2a41b483c4e478b9e17142e585d10a76391c5a34e89857e0b044ba436186c246547444e0986863e526a5c1031ec91c7e2ae83450c0e18843118d4a87730ee42d146dd8b02382227bc4f7039a14721e0cd1b078238c221ec43d02ae0554790443d9d56054c7654371892a10f212cc371236a096456b437195ca07ec545433386e24802189d07120fa0dbc845403f877600fc1b783130e3e1b7419944c780ea01ec75d4177898e05da766d1a109c132ae2eb85d91955035e03c807500f63b62066c0cd01ae3b32978c49508a14aae82a845920953bbe66f8ced19d61cec66946a9a08a412c77786a920a104162e68104a543163c955500b859e0b143844e7395ca28bc13a8a7699e713a40c584de990b4a840054733890a13c4642456f891e33ca10fc5fb0ebe45c4399821f0add0ed639691710cd2346c1da871a99770f645f84c818916402a5b0ccdd095232ea377c6ef1ce51d8e97889dd091a3202354c7630d522d820bbc3eb01ae05dc207530786ee0012211c0ab017e108a1dcc3b9075e15b285ad0ab216a3632982c493091e27122afc1bf0abe4102636cc6d0922123c4ef4e459c8a3aaa981d16b02cd46068c08166a60303b42114ed780f201d476b46ff8dfe368a1fec19107fa367e6cf90b8967317142e7853696372c6c644858916712c6e2c3858516354bfe2c28a1c9afb151c2768d7c8c5f1794253862ea1af175c2bf9252a17b175c86b42b58d8217fc15a85bb217944ae89587189c57154471546b785961ada013c013004d3e862ac8f4e8417154c1058fa09843252461092fd881621425dbc07d048526764ce8487176d4be627181871401493e927926e86430c842335011859e404208ed2f902394bee0ab8002a5f30b34169898aa5ef10cc6a84a01940206e427152f5833237ca7b7c48d1edd4bce1658708820b04140d652f18916124c50252ef83423daa976c1a524094bae0d092049fa73f4c2d08fbc984330844a48579129930862bf8577128d24264848c211406066c4a1490b928a242c0d088b2a5d3038c5b252dd8b8a172c2e88058a517153c2aa8bcf0582272a080c101029944f6169913ca2c3160c8b04f918b0a3e42914c0eb25b9110e2418442873f152c1cf40f382e203ca7d0c4891f413e2e2f38f8a83830a940e0519586ea4a2a784c5770add37962428de482f715fc78440cf82e6033a001c17b0005448e07692d6a24318dc891476387da1d8a83bc49b232913e62fa84f890f318cc43c4b8380ea2e0a6e8c0e1224133ce2ef8cf290e715e443946d585861b523a5c5770e95169e2c185a68863179c2184c45892e37421dfc48b077d30ee61d84a918893cfe06e8bf08117037404543dd892e13a431083dc96cb2d9483b905e9b631254393c63309bd1a2e31a868a87130e2c1c48726937b48a42854909921206740d289bc921336c4484469d89160cbc79f4425884a451a00fc1a1003d0e0e34e8382a55f13b422085431ade4aba973c4a924814b961658d168263045409852b5822a3dca90bc3d1108d358e25482d32399339e08a9216885f129c9204133820e04ca0d3c5f119ce1a247a7826b0c75010621385e1091244c46b1875f0eba1d9c381870b0d5e357c88d845d085e132402081730252042406b8675034d12f60c584bca42f0b4c147921688b7122422d4eb783423ada8b7c5812569345e1478de28edb18dc24c876d1a2d35fe243813722dd1cce6bf85fa88f310a43998478a5c7066c9024f91891e3e42686c5d91a194b862fa843308c136e60838db8a247126489152df858e160c32e52dd87f623ba398c28f0e614a9e162865c9d6f1a6c75b8f6aa0ef4a9c83b52db9402107c26f52d98aee43323edc7db1ce54b5e1fd8422a5ab175c2ec8c3289f713ec10d52d383e2478a62dc57f18b6346a951c6390b45097e24292a283f3097c14280ab03f14b4616e901aa2af144c2b1468b854a455a0afc1370582066c165815f0d1649ba8abc2970b8a182a38bc3990e2e15b257dc2d315f51d5614787548c63455c31852cf891e) (q (ReplayFast.packedGroup 6 0x28d42398a4d0a021ecc237891905a61c4c6e1875d188242cc6c58c51246a312a237c5e30c7a12742bf85fb0bfa1d7c36082d30c9a483c237813502d206d489f8c3a8f6711cc24e8679089518f612c8b7305a624546e18713187e1d746c590b3189e48d462345018c7a14043d982c11396388c6fb47b38c7a1fd428084730e261d9c357899f058e2bbc2f188f10fea2f3c3d98bcd228e129c5e547b3907a125488283271fca2f42398c637243d18f6239849d0a02178c31e8a4d057e1f8c88490a3215e078419380971b2a2c3231ec49d179e24546e1913f187d14062398b450c7a0afc5738827093a44141938b730fd61854389875f0e5a142c0f087e288e714042398b7717aa274416982c10e6111ce12c87b30a021fdc96a87b70bc61f9c14785fd0e260b4c3af86c124de2ebc2bf8c3708e6312a3f3cbcf23222f4a3d9c5010f661fd494582c1139d1ece280863d1bee140431e85e30bf61d7c3818bc7133e2f2c22188f08c7b2d14160898c8a03096496a87b30a0230e462c8c6316ee2f5462685e90afe0a3c21484830cce18f42778c608a031ecc280447388e619323dbcb7516e630bc62b4501a5aa2c3c2f185fb0f6e37dc3f344738bf61d7c3818051090611cc280920c8fcf2f1c5e987e717951ede3af85ff0e0630cc62384830852014490687b7064e11f45844b0fa5aa2dd45b98c2f19fd1db60da8deb0eda44823d9cb6d16ee2f5462682d3057e2c3c6df8781187210a462c86170c2a17fc696832708fa1eca5b6c7130ebe1d748598e3916de2db416985ff0c2e18545e38bd3179634b47c88429064e2f1423e8aef044a2f4223bc4770c992dbe389875d216638e43af8b6d0bc618b223ec49f08f92db62ff86170c2a2dbc5a28b7116da34b415f8429093e0c9c23e8ae69c732f3c5b985dd05a618b25d7ce39188d1fde3fb8baf13891cc696a8c3918b2318c5bb8bd5189a27443fb857f0e6134665ba911118af15fc9064c2f96de120c5b847b78ec21d7c96a87b70cd22724617923b18492db65b78b750b2a2db2584cd191612315a5d7c491090e30ba5acd1ff16b247fc1698baea31b3d8c73b812d1f89076e0ed82189ba7175c6e946e584121b928b1c48d0bf9450e0278e58a22739642254c27890e124c61349c3890a270a888c98d090e2dc2882c44f017210dc21a81ef03d200ba403d28d100e2eba86ace47053135860c38126985302bc05f81b88f6f1edc6b08c28a15f127422590a9886e089e113816ca14712742258451086e10d41ab90a3009a089a266c4a5099938de0f48e588cc312743f1910909b2013c71b42cb859606943308d16a147458c1ab4f1d89023c7283ac56704b2410241bc245106e0922839d16b24c91fd63fa8bd4a03f0a0c80f4189831e062233cc5d10cf1419e8b58f78800f001c8db4105800e041282dc00724511db6003876ca09b001c9614d37800e34da7fdc007256d3f9e00392c49f4b001c96441ad800e06b27cfc007232d33c60038cf09aef001c6bb48ef800e23ba684c0071a113ace0038eb29eff001c91e4b6b800e2daa76fc00723c93b4e00391f49d9f001c83a4ec9800e479a688c0071a21387e0038e1e9823001c6084757800e1d5a0a1c00702853a8e00390d48187001c0614419800e1062017c007005d396600390a29ca7001c8574e0b858a066c1784d8f858a3b7a6b0c5850afe30aa3fecc63185a1ecc3fe8c5299f7178467d4d198b0e15fc58649c98906123c6134877857e21b2403c2bd058226ba401c491091e270a2d9c491091227222cac54f0c2e0cbc3d785b10b6634642ca408d891e0cbc34e85b10b66346404647fd881241a23d7cf910f5d1fee2f1886c88fb025c5d8816d072e11f23fbc4831da51fd65e7854f17a51fbe2c780970491141e323857f0a0e16923f5cb750a9e2dda3f3c48319fd1f968c6824687830e641e047c39f221f0a3ebc0e1083d1f46839906708ea3e7a3dbc5810b0a315a3d9cc3923323162331c2751435095e8a184ce844f3f9c0b74089807a089c0e480890cc6095a3c9c0e90f6500868fe8122800f001c01082a523291c962a18d6084f313c413c40b78c6a017630585c50531016e0f8858d1c1500868f780b7100e00843db87d10f26178c855875f0ece1c0c35787f50806016c1c9832700ba1f9c1a283410fee1f942c2801d09161fec88b872510ed017602e805b0912444c26781991cb11ede20185410fea3a8c2fd87670d5e1fbc2408f1d1d9e132205bc8070042100c05b854123de105c40187e50b023a8c72985fa816f47bc02e8803016e1fac6c78f3909463dfc43187fa816f200c02d90b10ebe1cb43818393064e02dc3db91b50fce0d143fb854f1a361ff205bc793000e017402d81b51ca1008602d91ef072a1f5c40391ef06da3b243fb80b700421f943f788030ffa3d5e1cc85928043001c0108f1b8b160802764d1ef100e15047648ea31fca1ff2764c05b064e0e3a3ebd1ef100e016c3eb83949d47178c3e847d78a821fd438987ef0eba42cc3e8923505a61f5a23bc4a322410ebe1d78476817302e414d4d6f8536174478647e38536174422547dd8bd20b4c41647cb85ee189a0d5c1ab053515162f38f58876b109c7d243b1865a13b443e8d6f0b2906ae2e884d8817744942e184d88173174422740a9813a059a02fc4a30085001e02f9195000e) (ReplayFast.packedGroup 6 0x2d8406d87d5068a1bee6b78f0d03ea361a31ec0db16c217e4047c49d0c7a1f8c26c92f10c6e06d487c85c91a5a189c04786fa9017225c67c889481b72d845868aab148e178c06d8acf091242ac405886d0aea1c844e780971a0a10a466840db96c21f542a0880b082e0e5476380db01c62fb2405ca470bc613744058a9a99173c2c74284e71d8d0a2e11d828a961b17743ea8b0d1a1e19144368a9b091e2aaa586caa7148e178c3228b0d186730cc4364b0d948e178c3ea87bb0a8217e4322886d091e2a6c1a18f952596162c2e384f504022c324a0c499191633dc2df89410ced322e77386b31a1e322a712c10318763a8a645c1b517da02746b680ad01560b947124c3b805a394a5b0cb6119161f541a28c3b03da07d43dd90a19cb20d142264c8b96c219143ea85dd1916311c6878bbd10d9322e2ee8b610c8a322c92e8aa699172d8432287d51a1e2ef46f646458faa15048508645191607c496550a19a1e1acc59f4b6191a225ac8508b6115c21f542a085d5092a44fc55c90b10ebe4a1c7be8a9a96c3291c2f187d5159e1234855886d0ece13744e786af0ed62d848a350a389ba3df620b8f7c93e326ac6e189f09aff10b42558d7ea14317744b58aab092221b44e78ad6a13b15047234f9f8baa19743b090b110da178c51d4f91a16242ac51d4ee783ea3b9a7bfd1c70ba53df61a0838c961f162c5874f4f890e31927a1cf4312b612144b04f438926121c5484d199a32279c24789da9a3312442498c68977b34645de4e859e161a24135c26b241539e64b28493152927de87689f68ca315dc3284e39858211ca267c19d099d31ae2f085e317292ef6635849313d12ce62e885c500122ce25c9c34708a1226e153805a8cdb19b45de889b1ef92c062ef8b9293770b4c52a49819602260416189ba96030b141638b009c6f254c1638a149c4741c45c2c29916fb0d1c19b8ed296f32de45be848f17092de6245848916f110e621c91bc990317447a14af39da60a624d1cc81152612344ad40438bba369c0218af313460afc169896e95e7185495d82c717c619245794d9585220a6a652d1451ca530fe38a8a02932330fc5bc8493132130fe248848f131d279626d8c3e8d1317d4344498d93ca26346524bcf9532124c4b447d58faa1532372c28f0dc92f2e5e78966972717842f18b9290ef2f2c12247d58bf215043ea88770d6611ba6c3c1ed1cb1304e1a8833f005d21de60988770faa17e42378d478f7612747ee87e3089610dc7514c138a8221dc3ea85f908de304c40187d51b0e351c2f18c5f10d9361e50d82c712b1351e3ea8a349a4f0b1c6f644e5a34213923eac7d50aaa21dc6fc8a4714be23446e18ab8982713cc60947d58a821f5435985550a821f5443b84f318262cfc5238acf153628b452f848b1a8d1f562aa855315ad1dce3ea87731cf20dec7424cff81c23e02677d1f70619312e249848716f52f4e728892f246521de2a08cff0d6621dc53d88770aaa2aaa43bccff09e6349c43b8bd314c6317c6258a1b146a29e42478d86989717e43dd8541191a2c361538b6a90ef349c43b8b0d17a6312c24c81b5257e22fc0b4916b1ca1312e51a85e3150e286c5408a4d09120afc93f4bd38a822dd6723829a961b349c62f8a1b146a25642f18cee90ef349c5ba8cff0bc613cc2a08b0d18be44c43af870317a630ac247887697a73e541938051189521de43b8bd29a4f15545168a5f057e349c2418ac49a4f155467f8a470bc61504693886c9a8f178c43b4d278aea427c7a74c5f9a4e317c2be8b0c9a5b46b438790f89a4f15dc2c18b0a9a33124424789dc856b2b3452e8969056a2b0a686c2c1057e254267fc5f904b133be163925c991b0cf47ca4c8b967615246184c4f809605ba59ec2c3057a285a59dcb3b1679191662785490c8a2b82627cc4f19de15ec6464c1386963e52581cc130b122c0a62bc58d19ed2cee2bb8583167531464a6857d11c1313e2bb85811915311e4b5854912cd31060288aaf1522123c88d4aa7954e15245554c3f951a124c4ae4c3d8b1a477a61dc541256130de0568bf0986730cc2a48acb09122a9a619d09d159d30c68508a2c967b33bc2be8b3c985f02b406084208a9b15342fc835e8a9b15542a68adc968b0afc50c451f968a147a613c4e725ad2f5652882bf143d2f3e243849318ed2f3649790929283499c34446f9915e066c0d08940831f063c37c4bcb9f02091a5e3d2bf2442148a587c34b1a8e349a576c585249125c64b88b0f05820b1c5764bc5805a00640fb405f80be193a5d7c0ab216d2dce0d9816896e33f8c71b4b6f8ba6187c2254b6d868e11325a2d267072126962e6844a9347268c25589a4961f0b144b84aefa50e48ec4f04ae78bba12042539116939f15e457049cb94be1ecc51649c7884e34324e2c5812475270e2538042931b279424889fe904f0b1436647eb88723e7a2d9c5b30fd62712401cc271386271a400c803260a30923fbcf7f0e6116a62ee8499036a18dc3fb873104e216a420184e88fef0b2423b410b8252042a15ac2c105a648d42538137056a1e023fac70925ea47323f5c5b3091a30c23f3c2c71fbd1ede24b84e88f670afc7ef46799876129c2558c3c8c7b19e426c4501812e127c0b5446f951609642378df7149911ce09b8487100111be237850116e61fac68c446f84b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c0174e859fba02e41a88ec89ca70abc131824a9c7707a47644b6196c2372c0f88b451a523f741a88ed29c47162c14d8f0f067a3b4a623c4f51d46311a02dd2f100b607a40d54d918b163c3c7894d4b9b9607c494f8d290b9e0a4470f8d129a23125479648db8afa15ec46d4c518aee3142570c2c50586227a50cc1f1068a2d123b4c769148a42d450c4ad595aa15fc5704a1994e61da650c8769007234443b48a329a23291c50a827525b128662fc92d300721da42fc8a410af213bc40b81e123c51da63b490b511791da685a87691a9600e468885e30bf61d842ea895714324b7c2438a6a95ff067457f476994ea352c68880390bc617ec3b486c912d628b40cd8d909c3713cc7a84dc5833626fa6a5d0b51a9634442f18a7514ce28645258a6b057e120c93f4d118bf24b4c6884d8783e20a723c9cd6b26121e4c3f74d4b9a2217e41538d37a0e237f419f8b1e9a2342d46884d2d857a22ea688c5f90072178c15385fb0ebe1cb45378f3503c20a72686c33f1da5341696e8244995712349064ca78aee4b648aa8e491b8a168a4f7c9ef14112ff65fe87af17b932062e28c80992b16348fc49b3822a32320c6c127031a26ca646cf7918ff049c480818718d73d1c74c812f1fad02a6093818d0156061c0544c1d8afa481a4dfc9bf034a28125a2ce27168a344c2e78fe29373372c2c691ed0a460d4482647ab937238ec3d58c1c98bb17e423742cb857a0b2a5bcc02516f1311e27a8d1093f327e437dcdfd0df531066fe8e228d13156434445058afe14123f1c49d0fc530fe2ae8c949877187c0b744f589ea3232263c077098d30ce2ea8caa88db092c2368248830315fc0c04bed891217f25eac57718b9069e2ab81a68e2f15ec38b405386ee014a5bcc0171f49093e06e824e96d715fc70d4b619b9634da5a2cdcb1fcd09e62f58278963f2dac14e4b198fde46e45d849b9937222b40d289fe935348e4092498393060b1c15f89a893072be41608982961b0b0c15e88d495b7228c16388d68e8f13bc3a34acb895210924fccdfd1d9d1d1e21392450e8d26c64fc89b1058e2bf24fcc2c3058a25da4f7c03913b61ebc4f349979162265c4f7843113f12a9e38985070ec9294e2fa8433237928fe02d8d50946330a407c49c3966233845d191bf17f125066fe88f79ade2df414d47d582563de239fcca7091a279a38ac5d120ee1c5221cc02b08711c568a88ed28c7b0b4c68b405f8e2a30fc2498c7e80b70d1c72c84d88073017c01c858d0a8207c428e85cf1a5100e601c805b22be0afc52f805b0072457c15f854914b5036e31e8b8a80b71f5402f909d00b6150439f80db12820a6a06dc05f213a036c0f6829a81b7036c39f4895916e0afc45d451f94620afc50a40db8faa00e402f8aa717aa3b9c84e8d0f09e61eec2a08a8f112a383c28f802f01b63e4447b875d0e16270c15f88b7142a28842968a22938722ec5188a550a5a294a28fcd0f09e630ec28f48959a1e0c9c62086a30ece3e4239fc64f00710e361c9873f071919464ae82c7143d193e6868955058e285a322c75f0eba1c0c3858c4111862a8c550852d153d117620691ca80b7017c2a085f9054e016c22e80388a3f147c192445d967a2d1452540db8c4a18746a585d280bf036c2fc83f1148e017c32886370bba00e43ea854111a2225424c81b5011e2aac898875d0e16191455c8115084e117425190f902d2391c327847122d60a6c20b82d904823c5a44ac96b0582297a328c5f907e2150415390d48c8b036c2ee80390bf244c43af83f10c8a291a06dc54f14b2153c52085e30bf20fc4328805f007215042ea82bf144e232c0478aa522621d7c06d8dc31565036e52080db157d19462a7803912ca0b0452c405f8ca2017c523447d864e11f23aac9dd058e2c62328c5f907e2017c46886511572370c52f465180be42ac3af80390c8b178c2a085d514be0afc1608a2d12d644ec5558ac501b7391c2fa84290eaa0a6c27581e92251017e2a78ac90a9e270c55f403980be036c2a48a430a821f5406d805f0c8a152432880391a3e343c51c8a37091e322c7cf403980be036c2a48a430072017c32287d51a1e2de42a086b301b6152432885d50cce19f45228a37142a28c410490cb1479147e27991730dd6147c1ff8538807319143ea834501b61524328805f0f76175437d8a3f12a6290c45c819d1a1e00e451b464580be036c2a78a4080bf017c32280db0a9e22545648481157d017e02f864501b617e456d808f0faa153c2a08aca95b7036c2ea85410faa017c32290a30cd21d7c24a854f227e42c45594acb9efa39e202fc05f0c8a036c2a78895154a153c2448ac880bf191406d88950a9e1f545528491091e259454a8417216a017c53748958c8a178c06d854f24fe2b52322c6450faa2254553c541068a31d43dd8ee703da42823fdc1ed1b2919163ea88951a1e191463387d501b6152432887fa951f1a2488f8f0a912b036c2a487d50ca2191456585e30f7630cc4368345091a1bec62346518aee2b6c68786508c8b19143ea8d1f01b61f542a087fb112a343c6458a8f153e2a9c4614a8f891e23045478aa79b8648aa44ac549154e120c560463d995a2c7c8df8be881b72d8406d913b18d622545b080db093a1f543dd863d09ba1c844e7c341220918f631e8acf10da120456248958f76) (ReplayFast.packedGroup 6 0x22922d9c0b703f217740f88039008617ec3af87610e060fd4185c5b318be1de20fcc1f9008602dc33b8c5d06160d4c10083d304b90c2e05b8043061507e605b803900863a640fc8c5d0bba0fd42fd875f0e060c9c7f2898d05363d1c14981251ef2325c095911b126507e605b804303f2013c185c3f518b907e605b8043007231747a383f506b200ac09284b5246609747bc892f1bea3e72074c0392081037e689858d01be33da021c0b7007217e407485dd0bf61d8493e867706163c6c31b81f90aca13cc3fd85d5114e2cfc10c88db064e144c313847f0086197246dcb3f007217e42ee85fb0eca191c3af8f0f0c4a235417f809f1da2274430b8801177a264458886cd0dba37dc4d048d58c6e13a4271894f24e60fe493d830c914f344c2c68cf7246e3cfc6e88ecd19750c2e07480b724fa17e42b281f9061600e446d88a7167e235246dc5f91e1e36442ba88d593ae193c90648a7a4fa17e43c7c7b10f170d3c711430b89e6026c68940dfa46e01341ec8cbb01be2bc40568d048137163433b830b108e30f4122804d0ff6086c0568f0b01350c2e2c687fb246e0f6425041f9816e49f433b85170a2a07c40fc8f1b19ee11fc18590e10bba00e42fd875f0e061d8459f8b650ef3175432e8e890ca2267c5e48e1111e10c2e05b81f9050a394493e867703e23c6c59f830a8cb7003c32d88a511520ca4453430b8c6e00e432b88d0860f384c17280ad1b4907e605b927d03e2145c0fc8df5060d07e605b927d03e2145c0fc830796ca0bee01c87130ebe17542d98c5f0c9e19a20fcc1f1016e00e421181271ca2177462888c30c9e2fb446440e9853a02dc93e8d870cee26a428b851501d207e48708f1b0362027c773830a83f303a48859079037702b40dd40e981d226a40d7830f060e18dc3c58b4d179903a605b927d0a2a145c6c385f900721a7c3c782fb0c6e07e4074877920850c2e7978daf171d0bee47182fa837702f40dd42fb935206bc5c782fb0616188c1f385dd13ae236c2fe82c70582235217dc2fb1639274e20d8e05188d274601c89b98c9e17f24d9cdf516c9238e074929103751e3e2b381f11696253c06093010cee3c6a3c5c26d2405151653e854515051dce3b983608a6718dc17f92750a630fe4271403b892a18dc2b3834b0a2633dc853800b05ea457470992cc804302dc6258021092a1e2c299853100760fd229fc5cd0b86329201dc53108060c9c6e8853f1c4e049401d834b1372234c55d896d149228bc54e81151ae61e9201dc4950f1618dc12c826f0c4e0f4c2c88f0100763f5c0db92a507f6425229fc3a3092a14fc28c923119ed14fe02784950f1618dc12c826f0c4e0f4c3978027222514c624a878b0aca159c298878f1c4e2d146c8812524e615ac4a78d510b8610d478f87231da214fc31b8eb307f612fc271472391c62c9c3918aea929f03b45ad478f892a145422785c919ed14ce05b8c4b004212543c58533092a09743c5d2bf0edf488405c45338ace00845b28531892a144c33b8cf6853f0a7c2a8836f997a12ac669429f998612ac66c41fb8f623b22010c3b515ca008412e841b184e2c3c0fd909480432b941b785770cee15042b384f313a6106c84c876f1d22139c93185310a6606ec0108fff234e4a8c7e88f73053e04b4476476f88364264846436f821a15941b790948e0b4afc14e44bd8696106a1dad2bf24420bf614d85d108990be61fa825d08360f4c3b74261a3263df205bc0b705f2098454542799236310c4d491b116ed098605b82f905fa098413c88d3155a0a1455d8577149204541da896d0a82271c3598daa850b18dc093819318e6240405e80ab017e06c418684e10cee4a7414243b59aea3c6c4b68a9d1c221c1436e42798aca2ab413c88d284c307ec2b384bd04c231fc1da46979492045455d426183f60ed47bc8261022a1a5a130c99b04c22eaa391c1150e0e3dc201fceb11ece3db401f8f728e0f2a741cc8ac684f30dbc6468abb022a09e44cd469793e6098465e43b5916a24dc4a58491076912f64968c9b13662e321b7c54b15bd0bf605b8ae505f318dc59242799c221c1c34b8279148509862488107065a3d543c540b7816e0a945728aad15762b44469896d0aee0be205bc7230aee02dc1308c4313a230e4629891b05f3271c083878e84c31c8c05b82f906de0c1c821826124120bf21b7c4bd05fb333481f42f986de3f0417c82fd129d0dbe1648d452086309c81e903b08160dbc6548cb90bce18b48d18780929f0c3c8858d4920851c8e05b8ce3129e284c6618caf0e46384265cc937197206744f94f918922120c4fe4f7d996e12ac9544e138182475a5a6c1971c262d327a7c0eb08413c36196906510f929ce5398c4b15c537d68858d009b9b25a41608a5c989718d4592c2a500b92c7618781f983f20c2a391c7030e4633a258bcca1090e27a24e9c78d1d6a0d2c24d858b1fba37d40258007214a026405780e10662449a2bdc6170af63d3c4e94b1192f2124c588495d92c2120c4ae4b0b92c6121c55e49938bc217f24c7cc4b131e12144c94a03962e2c74592912f16151cfe39f84890922280a23ec08100fa3732028c47d00a13c2e0f8858f05363c2c2e792809e1707c46e5829b1d92173c0f94ee785d20a62577c57d24192a3e2ac8a8e8af715ec5774ecf8b9e0a4c1488521067a)) (q (ReplayFast.packedGroup 6 0xd4a01fca8b14fa2a040208a7a804300fc1da80208087165c0dd919a80771a5c469402180760954050803f00860084152846f07c20d2c0fd8039151507ee62f81fa807709540508043054a00fc2a0803b1516256453e88bf15962a0212ac0a10042010c1528255056a07b423742b5808600a400b87b1054a3fec2374255804200fc02182a50ace07b43c680a1100615945dd8c5f0a82286c5458959056a29f20fdca7914362a2c4ac84930765028601f8043004200a409282a5014207b40e6856704b209bc0fd872f093609741e982010f96211c6fa823da0ae2f9412a41fb80860a9401080a103da159c1fa40a180860084016801703f500ee152803a8043010c152802108de00fc02187b1047a0084187804f1cb20d2c0f880a109b212d433c8eff14f2286c043895886e3106c22d908b06772464486840912250c3e01f80430f620a947138c1308dd008601f8043047a0c3c3d882a500420964137833b009e396426c844b0c460be219dc03f008608f418787b11c4e157c12e833b005e136419fc34d08350cee01f8043047a0c3c12e855f0676136420d4021867e00e4010433f847a00fc02183510f6239641a5830f09b2106c22d827921150c3e152856706a2145c19f81fa847b010c152823d06e24ac4237803f047a157c35e8371047a4ac4187478b92d617545628ecb14bd0c3e2af803f08921894187455f8ba20a6a187c043054a00fc6a8841b061d0dc601f823d00861ec415285671e1e1894742423d80861ec4152803f0abe151400a801903ea09642268ea108a20dc420d823c80430b9c0108a728abf010c3d882a5007e159c0fa85459cb21132021c70500850a7e14f9232889f12d413c892f211109ee1bb8ef684f320044a284071239010e14e803f04f6013c6dd8279008609ec0278b6884f700fc13d8495089d0d8649b84ab127909ee13d829c861f3c3c12c8360860f442c378427b807e312c18380430aca1efc027855f161e0cfc20d827a860f00fc021878b009e0c1c28b833f06961fec13dcaf304ba09ea183c77920e909e619f8af2847b1dcc11e4043853a010c0f8856322ce06fc183423d8cf212d48484043847a07c401f878b04f218842c792ad061e009c02185450ef2159c29c905b04da48247904545847a09e40f8858f255a0b240f0841b0ef2159c12c825d0a8a2a1a400c4050816248213cc03f04f2354c2e5829884f307c43bc85670ff61de40f8825d18ba09e23fdcc270ff5113e701844e8f171efc01f423d83e200fc11e878b1c2e09641378d53100207c435a4801a2461fee5a382988f7f380c226478b83e2159c3bcc63520d91cfe62e891a88b7116c74c470d916622b445a88a11152178c40c46b584ba11ba349c959020e29ea346c5832575194e83685628c933f5c74c812d1ef116ce15292891c29165e329919d06190c2e7358ff306ee3fc2184d0e10e190ad6163899284f7218442e883d102a1efc349885e8263145c17d40df856a291204cce6d1ffa0ddc7ff406381a209ec35a8062807f037c01f809905ce1c1495f922100e60a9414d8d952562391c05680af01ca29cc2d9821b08de080c2cb902f1fea405c6cc91e12001037e04c82af007e1c1495f922100e60a9414d8d951e1e02b405580e301ca159c10d858d05d24a5204dcb010bf9026601f82e701321a2c2d980df1d3229cc4678a45156e3234096809b0261037e01f80990d1616cc33b82e70ace0c243d88a7301be192478d8d19167e0c2a324c73f130648342b38575167e1e2c78743b3858e483206fc0990d16159c2b284f31b2a19dc1d9829b0b8a037a1d9c0990d16159c2c6856509e6344c01f82e714e616cc6ca87130ece0a6c7858293246e049479f8e510766245a184c29d013300fc17381e10132459c2d98e3d1d3229cc7a3809b129a22c448b8935125212442f08cfb10324b7c4a381f111bd026604c803f0cee0b9c2a083090ace07c478d8a73167e3464389920d0ebe1d74381870b14060b1c4cb4309813218dc01f8677054a182c2e185c50b8243ac0f885150a2e2c74870819916ca0c2204cc03f05ce02648b38a870b663a641fa832714e63d1c04d88b1126a192449445b380722b8a22dc09b1e8d026601f8c4b0ace145c54389b3007e312c2b381f10e7e0b9c53985410a2e07d404c830a876724d4494845b12850c2e4c1920c81332cfc1858e51024a049c01580ab017e108c04c8d78861725342c188de861331244e68c35122e1a345e842fba23a0d62142c2c11afd02de1f386ea808736148ad8308807f010c15780b7257e01c491080730536365400a80ad0156038c07280e712020a3410d8147001e090c768897b12f225bc4c28975113e17842138d93022a356c01f41f98836097204dc12b1919010e0fc87fb016e00e40218e990cee0b9c1428ff5053a026c78d829b0b8a173c06f851d0432189480b88d503c60bfc817409b850a02dc01c804303f20c2c14e809b0ef20bea185cc75060f043484a428583f202dc01c80431d3219dc0fa81f10b66144428c830b050a3c6c7bc8fe10142420c7a38f0102560c1c845825d07662432183ccf70c6e253c93990e1060e0c32185c5dd007217ec3af87610e060c2c3bcc25d184e42522d9c1f903e207d405b803900863a6433b85dd0b660a1478d8f79167e028478083f5100217f47a3812b02ba) (ReplayFast.packedGroup 6 0xaac11b81f11c963e540e78d3b073a4bec1584043807219ec15682e102a625b201bc2f90006042414a87b1054a008422980370606018c0fa81ed1c963c6c202804313c637d412e835f1d3240bc7a3900120fa422c01a83ed260e014c2948a8b14f622fc4ac842b1b71018e01b830305ea0be40018109054a096403181cd247e010c86192c1042604fc025815680c70a9412c803706060be4001810900423ae423780d10402430c96080630ee6056602782fa80c707f417a81b108a6135c1e3814700c503466fa825c80c73a6481790572002420c8488f791f5a03441f98672806f0be40018109052a1ec4152802105ce00dc0fa81ed03e2392c78d84050b3a018c2a6815906be0de47e68f3b025e234a0acce5511a62ab4083896c80c73a648178f471fae400401a812f04a2018c46488b711a622742c1815b1955046623a8e8e806f0a9401b825905f2000c084829503c21ec40108eb908de3a647a38fd7025e1c340a981591f5a3c048b5804b047a07342ce8f3905bd00de17c8003054a008475c8037002a00ac1ac82b4806f0a94010810922b60be422991fb1ca2096474c902f1e8e40047eb8f79041a05cc08c4003804206fc6fc803705ea000c0db81fb0c3a171c69c800a83f704240db81f103da07d400181bf004200dc0d882950f620a94202845b061214641fa81fa836f000c15281b7046f096413741b7804206fc6fc835300060a941d98109004206fc0018037036e3e040d882f5054a0c2412c825503fa45ac960823702af40bc7d6901720ae3d1c97d8f00800704240df8037036e3e0417a832503e20a7c33d82ad07560b5415582b1039e055c001839c853f042419281ed03ea008414a87b1053d04668be8118806f042401b81f100420a9414a81f507421ec40f68405063e116c0df8637061a49cc1728e1324f10c7e01087b102120a5401b81f503da0e8414fc405053d00de0df80211bf20a941a9832508de1dcc0848cff054a00840df8637061a0c9412c82e7006e45ac6fc83531e8e3f5c74c812f0cb500de12c8df9006e0b241b8403786a6079401b41bf82120a543d882a500420be40df8677063e07d40f681f1080a0f8227cc35f18d622fa202c4f305bd0c7e20d80a0837f0be408482a5080a442c378831f037e07c422dc25d03f50c7e0848405037618ec88582f5004210cc17c82950bea13e49088e1b063d101615282f9021206fc0f88021052a0e8470d83e183f207ea1d0c61b19dd06fe17c82a500420e840df8d23064e106c12e8c5d18b2313463083c118590e86010843302120a542fa831e85f3042414a87b1054a008419281f503da143c33b82f886e345544694325854a159a18fc44d16de013c18f40a186a6028217cc56505bf0b7c3f5802e83f72a2c2a681fa853f0a942b242558ad2118a105c5790aee2b5a0bac02b06b104b66788e84821f043c202840b1535043e56784071525042601080e999020a6a067c4490c4a1482050c77304a900de7e48e83025a3da2010c037004201c403982af002a06cc072803f8ee24604186403798960084050803f093e033c3b68037067a3b0458f40378042033c3b68037208211bc25a9233053e155413040cf807e0284010810901d20a543d88021007e127c01b80a102a219dc07880cf0b16079c62387cb108e0c0c85d8145024e394425a892f1d2e3f547a2905502ea40b2067c04f04b20bec22d80cf0e7d03c624f8d6b060643ba067ce991e8e00d422d8677093e0544173843f0896043c21b8675024a1a547bc80cf05f20c0c7eb40e98042028401b803f01e203a4084c1b5235e03546b5870e81e3162c8fc40e980421f8c01b825908b611bc46588d3118623244628427041500fe01080a1018e351c01b803f0cee14648e181f90836446445f812506e100fe01080a1018e00dc64a83a10042028401b82e7018e351c0a881f9007d031e0208353004e1cbc3f19143089500de01b80a10ace145c14e40378142159c01b85170f1d02a6738902b06ee40a2018c03d0456031c01840378142159c28980211a8e19dc8e1815105ce00fc01085671a8e028488c81250a2619dc8e1841b0a2e054401b83031ca2006a01bc0210ace351c0509119024a144c33b91c30836145c0a8801b1ca202a417f824f1879006e17382791d223dcc7f98f41006e03c4084867500361a5432a80cf24be3f4417f902a815344640928c9d0cee159c28b8541064e394417f824f214e086476880a90e261c8c5a040a98c8a2852050c30f064a0084054876d135236ec58f802b09ea274c3b980e90142246a054c30f064a008433b87b107ea4ac414a80a9093e3c6c7ca8c470b9a051445f81270abd02a6010830f064a4ac40fa81f107ea0f848d788bf01520dc61b8803901410f8620d912107f2107c07090f8864b00848848325235e054417383e1007f19e401f469789522a02050cc4316ee028495a455f896a19e474b8f7702563d121f0cb65064b0c3c0108325093218dc33b8f1b076b3c641d0c499036a2352192c30f076a008420d858b093e3b043ba8b1f0a1e0e847018324876b108c09380210cee106c24f830f0b16189c20185410606394446388d311923c7446243b38ee611ba12acc5d04a90e86211841b005645dc1d090b91b010c3e2b382b587ea11ba12ac41b0ff902866318c2d0812314a020c49d093e))) (q (q (ReplayFast.packedGroup 6 0x16543228a470a3e15ba322c405051e195415f86448cab28b46ad8a2a8c8b00e404d45959552287c51c8aa1153e13c41cc842d0dc9164e52e8a5b149e297c7ab8a548af7294452b869d149d0d6e1ad829a8abf2fe44d5842511f514ce2f1828f1b81133e20484ce84af102c12b45298a5227f424289de8a53124c2438c7c8a1f00e42fd875d0ebe17542ca874717b913e65f0859517b113d62ac86b289af2fe41608a04897f156472341058b9e0412237c5830afe289a22dc2091b9d10f650b8a5714ba30744aa442b972e266c70888ec883f00e45fe8be6880b10a48d943d987b22b8c56f8a4914c22aec5568ae509e20a3c21385d9219d0fce13e82ff07db106427443e183421ada1ecc3d9172e17ac5d643d98bda17bc65f433b8676334c600813714190f264ae848709222a820ddc1bb06190136113804d22c90f1e7138a5286bf0d7c4e082c117850eee13a8b22861f160c18743b59966045449e43b39ab219721d0c3c9071d0d3e24a834f1e410e762198b8508990dd63ce879111221e821b8c12f02563f1c6b08f6686bf0b1415e89ac8677337c6698cbd12961b7c5d5427984f20cea1accd1909b61d7c3b0857a806f0d448d0803705d10d567228f2486a34b6c05f8a00869f4684174431f834a0c7a19eced9229e164a199cb170922120c4fd42df88122142026c04d05bd0c965c3848f16fd0c7e0cd897c8637161430c4313969e2ee207ac0f51cad0c4636686d085d70af433486190da21ac4175430f85861d32184c48f1f450c16600894b1756345c65e42f9812e0cd495040a5823a121c05282cf05a6267217bcfc71fa20df4733405380a6393a0c3c18725090ba667981b909d105560aa904485cb0d44686415385ba054a16fc227013a0ad605590b884f703046f841b1836209ec67642b19de2414c1dd9046853f2d7c16991dd17690a2e189833320d20dd482f427b8afe16146494255a506091211bcf911946121c4f5420d96ba0b341678b4883f72084104884e837f2fbc6608b26836f175c2ec8926836715fc3be41b18b0215fc64441a99cb228fa0c4c4bf09c105ce319860a82e3411473b837f20ad056e8288e7706ee412a0accae115b5054e472815282af1be448341559cee0dcc8254153896a24bc82a414d964e2ccc57585ef25cd045e2f292a28033188c182816a80070064001803f8b96008695f829a8033008400192bf00e2005c03980ad055e039414d85d10b8a016410a80ab01c6005401f82e90032039c05792210f620a9408b812d1b220e94768800f12ee25d477a897880b301641214117854a000c2b3825900e602ac07280e300e2005c05682151bde000c03980ab257e0a6c15780e501c601c400a803f05d20bdc0ab4109853a07bc57940f18dde3d7a05bc61f0c3a002c18d80b6819b261c6d589ac80ab28346698c011c722eaa001c00300430084640829880a709ec77e4035a3ee1cc200dc17102e60ab48b582d8800719dc00d8003006a080431b81b5093e13a41eb90f8806b006c001849f0f620a94010803503ce0c0c029833d069e3b4c06a816905360f548b585171ca2097445f40538b16127c6c8829503ea07b40b4840522d6015201ac01b00060a942b380350602360c23792612602097201ac035054a006c00182590ace008489d902f1d3203c40ac82e71fea2de40f18219202d00d6152830e8037000c01a82ff0602014c01082a50f62000c06680350036106c17f913b193a03a414a81f50a2e101412e84f880370a940018035019a04244a791af003504260f88b671929006e01082a50f62000c01a82ff019a106c0a881090c4a05bc0b48d6d22d6313c728801b117d042608485cf052a1482084c29b22da07b41458405260601562b28f390a35014e24c84e909c603b401bc3f9083d00d60018037006a126431b83b4806b015401b80030f620a940108109052a07d40f685170a220b7c20d8453227607e41aa835f06223d1c8458e9920fa00d402940d18faa3a6202ac037000603440da84990c6e1cc40b48f1903120154050c0a1235d015602a829a81a3000c01b87b1054a008420d8109052a07d40f681f1080a15943b988bf09f20d7c10c82f503663d1c74c809d0256419c0ab40a19e2e43e201bc003054a008489d8037235e0c9405040378006106c0da84990c6e1cc408b84e28007008400182f3006e17242df800b00c746f40159250806f000c17f8021053e00dc031814d02a6162c42383d904ba0344007895882a7000c01b8063029a0a7c15286b4829b0f4c90b4063806e0a7c00187b10042018c62384f51e363c4c7ca843b0d3e170479c925107be436c690413f92920cb449540899a5207c42e7852a806f0a7c3d882a5004203340448037052a07d40f681f1080a116a068d16b11ce118a01bc08901a2033414f800305e60bfc15282e723f2163470e829b05260a440d4814d006e003c01c896c81130344066829f0006022431291f903e2253a068c29f01a21dcc01087b1019a4ac414a81ed03ea101400182ff054a13e2068c29f019a4ac40f8894f0005033614f82a50042018c1a98df908361ad201bc0371f5a3f5c3768f46811314cc20d4063853e0a9415a4043887a3ea201bce611cee3a447278e6f1cd6399c06681550111000e15280210212000c17c80370b8e19ec15683ab05aa09bc02182f50016) (ReplayFast.packedGroup 6 0x38e44204177850a10540f084dd0bba43242db84ef18d2276c0bb891e88e71054239849503c22c54389875f0e5a142c1938d5108ef17248d54473850a1754389876108e6185c34f875488e710540f08b1513ca39f2142c769007211cc2f180030b0a10540f085d5001a17ec277875f0e5a142c193832f179e39f44c181e903de11dc97b81a910fe22243e28285109511de4f382c117cd11ce0018585082a07844c78e7d1c6e07a40f785850bba1c4c006875f09de1cb4418850b03520cbc5c4410b82160a8a21ec5e10f5d107e2a78a9a882b00743b443c3802e38ea1dcc1f116890ec661f871e86b3186c30f84b509d2105c8b9800b082a1d4210fc57d043d0aa62eb86e0845b179c6b141e38aee195a0dfc57f0e4905de2488db882670b9c37c40e99a8e198205cc5510761007601c8003037e00ec05c8941003a03a4389875f0e5a346c27784dd0eba42cc3b2864722e21774633920d087a27d431683b90552293a074c1bf01720074001894101190076001894100761374389875f0e5a007431b81b501d2346c32b84d5026605dc8f98b8117be370c638417797d22e2c28f82d30a6504ce6f591af08ee448420a82c909661fda074c003128200ec26e85dd0b5232b43d78c8e817300ec0df84dd0e261d7c396876500060db400e82e701d204cc1e181771a36141c1938625017105de01d84dd01d2017c6e6920c8267137438987670d061d7485987650c8e1d7c8b8872d0bba08b44eb920d06b213bc68d8f350c5a433439e89f50772078c12982a91c62168c5eb89a111e620fc0bb813286b3275c2ee841f257627ba046cacd1532023455440e9835600ec26e87130eba42cc3af91710bba08b41ac80e908e618b439e89f505522f8c28784f888e734644f790d7083d08b6389875f0e5a17545de822d08e61f3c60191f317d111ce50791f313d110f62ee8aab0f5e2a6a1e1c7130eba42cc3af85d50ec6483426b83c324a6266421e89fa87872fd4253855e864b17745fa8be913562bd447d422d93ba494c5ef41bf807200ec54a81bf0e261d94323803b14b208b48b78ad6845b37dc5d041bf837e00ec54a41bf837e00ec11685a90dbe2ea2116c1bf007608b44ca8df7134d08b63e78a58837f00ec26e401d8072000c35b801d045a319c01d85dd037e11cc15f857a845b0074633803b144e06fc15f8a58803b17e46dd822d011e0072116c03b162a0c942398651045a16a454d422d80761944389875f0e5a2c541e1822d0dca142a1e1c48f0d3908b601d86510e261d7c36c8b15037e08b41e186e5865e1a762d48aaa87870f0c20191ae8ca31c4c3af85dd13ca06fc3f386510f5e256a239ca1d0f86287a192c03b144e1a746dd803b08e61b9419286df88ee0b4c36f46e59b761a74239803b241a0afc36fc5a917fd1ade6dd88f708e51a7e4ad92df14391a7601d8b1489a30a248d084d08b5b160c2c08afc8a6314c4274459380be276c9298bdc8987162463d43598baa17ec1ac85fc85e7002c17980ee897f409c0054441870a137a21ec2d3246910ae072824a87b3163412543c78986168a1dac29f16b20d8c5a9433b8322030a168c1c705a100ee01d82558ed2352c001409b80762d1401d8769000636542c683490686095491b8c37043500ee01d8769000612fc14d403b8bf2371c2c9803b13f200e414d87130ebe1b0417b8b3f060a120c640809a860b28f45618a23237e295217bca39143e29448df8aa8819f4a3c17b403b807617e401c801d0f1a1da40018d0f0bba164c2e38f1b0bf61d7c2ea864f13c610f49068c311676160c92b8a14807736ec3b4401d8076033c327801d162a37b200ec61308fe279473c88f5064e0f1c00e8bca837f177438985fd0ebe16b47ef92fe819f00ec3b4869d1a4a000a02acb3f241900ee23980cf00760a6c0668c33163631b433586a300aa0a340668c33163631b433586a30c32192c8d3869f08560b4c1518305124611040df4055935a2fac5f78e1111f900ee067847305360a442e8803b000628fc58d80cd00aa175c19d4055990619ac3578055135a23f45f78ce917f500ee239829b05262d5c16e8125054e00ea067c473019e31b4066829b076a000c25f83d88d6b0b4c6e440cf88e60a6c06783b48b5b289c2c48a9488e71ad42d6829b0d6a1da400185d1052228fc2ee84728d6b0a6c3b4869d019f173c14982910006387c2e880ce8d3f24b464d863d171916b64f28b150c9e37b21dac2dd054e0a0c1da4473962a193c4d1886c876b39cc5ab901a86df0a9c16e91f1206501562948055141a27f44cd89f313be175c1698e3480ab469c02a85d70cce44d41b78b971afe2e7a1b7c28f05a611cc1da82a280ab01545d58cd306de16b41698137249d00ee01d8f5e8d3b2cfc2ee80390d2b27944dc4675815645fa105c20b15a902d624d91c5016a39622c9c58b0b2614721adc4710422091a18ec31d06b519ce6178844810f25b454e8087145d196e4688409118119561628f6e8c8b2b9456f854b151516566448cd3073233aa2c9c8750ac913f60e884fc8adf4b1c7b2451f993204545c544059bfa44141a38337013b38ec017404b893a351c2028227009602ac85c8b72809702746d6804b1add10169608e26813700e42ea85930136147c51b8a8d143a2a641478405057e383204dca29057e026a28fcb010baa)) (q (ReplayFast.packedGroup 6 0x14c9108003054e0a0c018815b0a3247442d1825d0e1e106c06a81e7827a34020adcdc7053614742e290e68063351c9108003054e18148ab851703ce474414d91190836168c0eb81250062141a04cc0532442000c04c81f10b1a2d846ca846d1ba2056c2d1409980a6488400182a704f60b4428b85190b46097404c83d11a5e06f42119227024e2f4a04cd2210006446420d812521c2394404c42d180060a9c029827b0506043491082dd0b46056c6e882d116f208641fb42d180a6000c91082a704f60a0c2d1815b1ba2043427f8541076e0eb42398ff7200640c41688f0288e7000c16e923f07ef3b443209058876f0a0c64e82191da247c4239415b85ba164c0ad427b821a4884172834b0536145c05d841b096a097433c909280a7014c00182a7021a14b495f854504f618141fa859484f74afc08686fb0772000c0f3841b1e2e474424c816f0a2a03141fa827b07ee2d6428590491de60edc8274545a57e04345b285ac8a5b000c0298dc705360b7429082930c4a049429685a302aa23945a9829f06c63a1c7a68f3a80a7014c0fa81ed0a8a4afc00185b705ba16a22dbc10d0b5b000c2ca40a99ca222fa029c003256202a416e80532532168c2d4c1550b2704744728b53041a0a7c1b181071e75014e00183b9054e0a0c16e8593053636542e782930432148409286250b16168c2d4805308e23b443208f068b5349ac97482e88b4704342cac2dd16b241622c9c6210c0a148a2bdc2dd02aa157e76886408a67162c860452d88e2462c03942cb859622fa28fc6d511b10c2e44f86d5114502a667884508133141c45f4053837a394413c928f1fa100c60a884ff00063944165824f013202a41858053038e00c2287ca33022a29a2285cc25160a301461585d913921f82165ca81146a298c52682cb14f90f86474891311fe23c41f088a48a0f22f446288bb118e234446088c3057a10b425741fb83f6226227cc8ad120a308449f44e98aae182226bca2704ea2b5a26acfd31fb5133e2ca8eee8993234445b827511790f961f2841a895f123c69944ad8b5a2c0a1f6c49507d911ce59f8a1b145a28742038117945a045c514441f882e162c1a190ad038510562788d06881f12a41d4c4c91aae31521c4c19b13d90e0e61885830aee28aa1a6c5d715d90cce1998aa309062af2199c4811b790cae62d892517a90c962f285e715690c1625485e71c0233f48e642f78afe161c51642419192231446688bf04822302115ceab1c8a08ac794428591820cbc46142619d4a0ea2129c2cd0351091e2eb857f0301090619583831af9089676f834d08a107263a28357089906a631c9160830317ac25491328297227424388c680fb020403e824681b7039c1f3408d8b96360a02fc081176d012e3b4803380720034019801d0096017c01ac637093243e4120823b0069017e019801d009607bc0f4800d00be37f476f405f806600740f087130ebe1cb479a808c809700cc00e800d0142003401984ff162a00740f0881709de012c0464033801a017c00180970b1e087424f82e702a2036c1c486771ad6189c18189891f723ba473a901d006640ca07dc0970c6e430c0da8c3a81bf127c6fe89ce81b7163c24f8e3f2082189c1818d6a80bf0034001805f00d718dc0da8c4480bf0034389875d0e161d7c360872d0006017c3b5894103c23cd455b8305159a233c2968a4480bf1c4c3af86c100be036c4e184891395017e27f87210e261d7c36083ad00060db417382f70ebe017c03587b3044a2972035c4890906103c566405f8eba42cc3b2864714561f343e48ca68067094c019401181f605a2006c7690072003400885dd00d63f94193800301be052c3b587130ebe1d942c785070af2175c0c0805f04c2494c2af4181933227c4459414b8c6e43146a840df801a004403587130eca163c28380df0e261d7c2bc85d70666494c19240df801a004403587130eca163c283896a80d70034008896901be000c389875f0bba18dc86190c502964534035813711f22bd45f3406b99aa2fcc64f849121ad0046389875d21661d7c00683ad0bae13fc390828500060db40d48415002228b40358ecb1e462bda035c73d0e261d9432385a307de17743ae90b30c5a060c866825301b21d7c8b88cf91fca175c2078181091a01ac929880f0ce10046389875f0e5a105479a84ef0352000c14284ff0e421d7485987650c8e45c42ee85d7083e3b2c2568a2d0e7a433478485a3095e036440781c90021107e00684c106da13fc39083ad145a103e2ee8fe50e261d94323875f22e21cf486685a3030203641f786cb081d105651581a9850a1c4c3af872d0fce121c0d484ef1e6a105456241a9850a1c4c3af87e7090e0b1c00681a9199211fc001841717360b4c32684a31a3910562ee821e850b1c4c3af86c112aa0a144b491bf12a50a166fb896e83531c4c3af86c1060a121c7ef920d0af22be20bbcb0b091a417202fc05f0902121c502405f999612344fd400d89fe003420f841503c2017c30a84ff001a05dc2eb85dd0e2643243af84ef0b25017e27f841503c205dc0d4805f1cf906a627f84dc80bf10540f0883300bd003601c841503c216140bb85dd0e2600343b384ef0d5e017c4b487cf17ee23e42678c0282ef0a1420f876900060a1420a85d508e607a40f784dd02ee06a441488670f82) (q (ReplayFast.packedGroup 6 0x78434c8b18821f13d400141018bb24b3a07ac427095d03962548489084e3e2c31587810f0e1c0c357917b1abd033e2ec8f88818b0d1437d40a985ba002a013c02724da1cbc6bb40a58be205ca04fc125024e005405590f2808304f409c88810b3500de6eb88d0806322ac49840138026172c14d92bf0ced004e00182a7002617c401081c1006e13cc2ab8041052a00c429d85d30c4618cc8ac8e2521ed01062ab815a806f000c1538021002600dc3f18041038217c406a804f01ea07dc10981d30a75010624e86050c4e1f8c89c9109086a10dc02780a906ad00de00182a7002617c402082951b12010414a8021257e000c16e8037014a2d6404f8c730cf24152052c00305ba47c40aa409f85ba4b545ac91d5122623c448c88e91222243c48a88ff09120af42bf822c806f126401b8125024e46140a2403780060b7495f809f257e00da020c0130536391c010829b0526000c1538605014a0104063862701530f6c11340a58006008414d8293024a045c01b82dd013f05544728b51041a0cb473f83711e6d00c62f8853f0e6d008600182a7002617c401080310c0e188c04f853f0895027e00182a7002617c401886070c6618840108295257e069c04f8d8907e900c601092bf00060a9c0098557006206f405280a91ca204948c2801500560722054c00302a502960018031037a0a9c009855700420a5495f809f014a3944092812702ea108c5b240a58aae4afc0f080a9178a3e6400181bd0a82033c20181e50f56029448540a98006155c2a092bf03c217c40f7875b036e06f425a892f20de3a5c7ea813f06fa13e4052cb6b1211027e001810e8063000c15386050026155c010803109b24bc421a8495009e189c1ab83d3069d014e5108a6904ea2ae2018c003054e004c2ab854100424afc0f082dd00624b045e281251f321c8401b8155053e2d4410680a51e1900de16e8b5923aa22fa018c003054e1814009855700420a5495f85f103de088c3ad8031024e080c8c280bd015618942e984d109f621da018c003015200c461480c516c900c616e82408043004c5ba8003054e004c2f88557053617441498021037a00c42388073244202b405580e505fa01640a38217001e3b444ba8979130a25fc715897c8063000c01081bd05360a4c09282dd1ca223949478fc48043014c00182a7053606ac14981250ba2181400985570a8217c416e8037050600840ed809f0c4a164408083d30061040617491a109bd027e001828303560a4c09285410c4e125c0808353013e23945b284030ad643840f3409f9ca2027c112402192e22d640548497004100de0d58293024a155c001822306a602a45b282910c4a00da148d0e104833944472815481530d4c054422585ba157c8ea41e7a3aa36cc18588b280432c2496a81e70041080e63992f883cf0a0c0f3840304061a4c79942038a3e24620f3d26b19e60664614877718221c247728b06819f06f4067403187ae15ea010c8ff1816303460389af181215fc4e340138006004c2e5802105ba0aac1da83c4802700c400182a7038200c4058800301660b6c0118125002601c40128203014e06e4728837483cb3f1c7e683731ccd043e0de8b59100e0b747e28e771e6604bc087418982961fd2087c4d307c102e61678d8e815322fc51a8a7d03ca04547b3405380e64a6405580af01c60622018c03100060a9c2b180530152488405c804f01ea2f1417d82910082079c2e181c881eb0a5402781e90082031c1128d830c021d6a05cc053006202a4910856300060a9c05c817105360a4c092810f0f260d4c05d80f4821f158c910829b0b8a010400181e681eb043c20d8e951eea03d409582411195079e12e86070e1e18cc0f3816e8173158c00182a705360a4c09280b90f260d4c05d82ca81730a0c05c88be8153014c018856301524afc1fa8053006202a4148c00303c20a42168d225017a48b2148ca83151228d45318a85059e1aaa054c563022e0fd408b85630151045e2388073053602ac07191ce8173286c2b18a89146a298c53e8ce504ea3d7204cca630dfe2a12029c0310ac6000c153809924420a4405c804f052a014c1a982fb0eb6163c3008d4d07a20972029c0b90132013c01882912442158c00182a70176014c0f48e5904ba1d1420d405380060a9c05d92c1024a488425a8052817300c41488171013248842b18003054e0b441a98b7902ea049408b86490171088e31990c2822f06f4319849721de045a0bac01502e902e6461824f118a233446580b911a1045e3bb8215050609742018dd104461c84320811685a3158c00182a701760a6c38a81f88523000c4ac88bf146a298c542828b858a066c16786fe84f73a941d2424f913a1244461423d8bae17645524171873e339456e40998062158c0018099257e0fd42d140d5889a11442e186230c0d02662b18003054e035414d85c50526181c09286210c6606f404c8471085601ca04cc2dd01323944472817081ab158c00182a7050603540de829b03ae08f403980e7049d08f6149812500060b742b18099047a39441cf88cc849f0a2c2d140d58ac618cc30385c5053502a6001809985ba2d6482b90451fda140c73b4053837a2f4c0de80a880630264029922100060a9c01881f10b1a0224955929f1a523c2c30281250522106c23685a3049e394422740318132) (ReplayFast.packedGroup 6 0x16ec746437194be0d76902913725c90d563b48ae485d70b3c2f4843f159e0ccc0d2815f10590a362558ac483cf176431482a51572109c2f78ac508621a940f38299051a16f20f3c1e70f0e13ac1758ab909561a6c53a863500060a940ad829d05322b742e885cb0b8a13b439b855d15ad0bae0f387870c52363453a41e78ece42ac57241ab814a18220afc4a7158902968a5925b002502661b8800314c606ac54181e703c228d48ff85e9014a004c04c925b0a823d64543409981320294009913b117e06ac0018a6323fe2a0c544857f02be0baa052c00314c647fc0f38099117e4afc0528a7b093a44ec16e86ef031a3d7a052c8bf0356000c53191ff15062a242bf815f087e0294175ca81066606941aa8708814b0dc40f381e103562a24541800314c647fc35580a51509079e54482eb14f2079c0d58a830afe28d42f4800314c647fc0af8dc906ab0af452642eb85d6286c0d58099146a17a40018a6323fe2a0c3f7820710e62a1a175ca350006298c16191a883cf026424787e314f506ae0018a6306e228d40f38a850356286c1aa8241858607ca0d5c37101320d7451a8a8902a629ec0018a6302be0c2c2c68a79091e16041758a4c82bf02641b885d70bb22a0c53d81538df627e469b85170719026651a800314c625640af8a8103420dc42f482cf048229ec1d98a7d0be610cc04c81ab1ed6195425186d30b5e054a1d9c95902be2a040018a630d2e3ada120c00314c625640af8a81034212342ec900b0133000c53182cf12b2057c54081a1058a0dc454480990afe079c541415f917e0dc4319800314c62564162815f14f612541d98a7d146a47fc120828f14990ece0af8df914f5057e001895914c6041c53f8a3502be29321cfc1a11b520b7a1c6c01306eb44fc31181a286e32a2c1b2c0030ed1079e2ab835d24d218840d185570be20d74934862103cd0d7651a85e9000607c4531835514360b3c90e43578efe3792028c7030bfe01420d4c5ed059e06a20f5c2d303d50ce619c8e0e86ab2a243318a62869f153432240db855e01cc91080da862b0b1c18a43498aae1aca16bc5050e5a1d2439590b30afe368c70c8c5502820b5c2d2432b9c4e46f218cc40f0c261a020e8c55d03a104ce2ab81328387105c0e18471071d0c5e50889fd0732277a18ac4930b121972119c49f0b1e08ca165c5f524aa294a159c4a9099507ae10481eb03b9098e70184d8849315dc78841578412055a028c42900a1048e24b8d2e81ff048c07f844c82cf4364597858319c1033e965803b03a232440448ae315ca2a745178c8b15be059c29186251e5a2ab4383871b0d32298415f80ce82cf0744965803b19162b7c0448345155a2a74247832715c62b942788a2f158e092438384290e661c5c04280870e36128c09a87430e821b2435083bd15a2059c8908199103e29da124cc9115c62a74383835d0ad907460d185f30c36074400a843b24aa03f42e9829b0a220e320e8d25b034618840e882491e72070494d851a8493068c31081d10492011c87980ab02410926291851d06924a6c0538d0883a3496c2f981a30c42186c124839306920d0c1ca83f90842029c0e08e1f1a12117c0e8851c84930e4c19c81a30c423484231851d1b6e3a8a11ac4010185045608a898a846713bc04b83e308060caa0f9c5ed059e3b0a0f5c6130c2e0acc6ea86b10b621e2431641c58c6a157418b417d8c260f1c724415b854a1de20abc4ef0c26185c43985b51ba904ee13881c4826717c430340d982b6242a048c13302ad01862e3806103e214aa030c61f0b1a07cc03081eb0a2e08d475383e708d201a2030c1f3061619ec34385cb0b8e16fc2e4858d05960d0c72992770122092c03092b900d1024691f839b00ae02041d683cd01220f54119800b082211541d583eb01b209440348757078a115c18c836502fa04ea0f9c5c703e60c2c2c681f1049235c40e283cd04c6018200dc01b05c10c366cd90b88617025c2c681f1187a1fbc6e3852104b60d0c0018845051235a440242df8b020b7a17ec49d22090bee6f48f6085b7120421742258bd20892165c5210c3a174a149c46108c610ec0fe422b895238a47c540e7882e0e5205bc22b06a901be157806f015e039c8ae80b6852317c48724241822a378c0c286bb09461b4c6cb84e2845b17c42744225a37e0b4c3d342118072205a101c577007243320f3c0130c1101961bb806483cb135c53741db886617242e181db0ab607940de86330042182a0f2c49d2151076e2e19125215e06f2032cd7b00c9074e57d8aea8357298c75b8958834f000c1534173833240cc0d382a703560c3423887710c6e05cc8b5809f1b66320414d804721e6039c4b18199221a43fa0d5c211053605cc640809e834f069c8194117a57e045a0d3c1a708e206aa0e0d10d08c506ae0cc930302e5069e2388199034e18cc0d58047257e43cc80380a7015a02ac05780e707da02dc270829502e631cc09084530be6461c18e92c1043a1aa20d5c1a70356496c04f81728357069c0b98199253206ac27041b78c4a0924125825b062906ae3de80fd0535069e0cc91a5252504ce4578133033a307a0b9cf6302523cca0adc9bf033a371461141558536391c14d855b1902004a0a9cddf08c9013624e9139221210dc02641458afe0eca09fc5790bae42f48c48665064e))))) (q (q (q (ReplayFast.packedGroup 6 0x93c01b801f1196175c04d857f014a03d4464814b054a18a431a83051189055685f88b68297026c07a88c9003e232c2bf889d006e028446186cd0da222f497588ba81eb026c05280f5028a22f2052c01f119615fc050824f006e029446941458c6e007c46582a502b6233434581e1037d03d600f88cb013615fc050824f118600dc2eb80db11a619ac35180f50be2452c04c832d10fa231433780e7220e07840aa40f58142093c04d801f119615fc01b85d7119a1df445c40e78a82449206dc01f119615fc01b80a58a9e4832050c89d003e232c2eb80a10132000c45e80a50aa61c4c3b0809b0afe052c95340a591a622e40508003117a227401b801f1196175c04d857f059e17a432a88c9092a18cc0c440a18296028405288d3054a22e404d801f119615fc45e889d006e175c0d9900b119a452c94740a5803e003446540a18296007c46580a1001a234a050c01f11960294050855b0ba223348a683711181028605282290141029601b801f1196496488790fb118a232404d82471199028601b801f1196175c2ad809b028a233201bc01f1196185405280371186039c46980db0e261d7c39680a11282310488482951fd1039e052803711861e5c073889d093a31048848b93054a0cdc76f88bd045e2c32073c0e71182007c46581c5058a231445e815b06aa2332073c0a5006e230c1a091090143227416088ba806f00dc00f88cb014223342a1809a814300dc06d88d302b6028206dc01f1196153c04d4037887e185400f88cb006e234c06d88c1050a10f446287130ebe1cb464089bc81b7225401b88d30b1e007c465809b154e233a01bc0a1087e185400f88cb0c5218d40ad82a5118a22e44668325084e13b445d82bf05820a3c45b889d0c220aa40f08285011a0a5a00fc01f006e029600180a19a5a22f200fc037003e026c05088d304aa22dc16382c3113a22f40da8637119e00e40f140a18aba00dc8b388bd0586022445b4037806e231405088d30bc2026c2ea91310ec2029446089c5118d029600f80a50b160d0c0e140a58142234c04d82550006132410188ce81430284460858b003e125c07380db013200dc46285e70c6602942a08557119a0d8c1e2801f0b16026c8618201116e22f412988ba814b007c073863301ea029411640f5918a026404d88cd06c6152c086907e81cf157480392cb081a039a050c01f013600dc462858103f2230c2ec80f5091e0264334855d0f02443c45c8d8d014107e600f809b0b02179c1d88099080e07e434088cd04f317c42ab912483f312ac463403783f200da115c8bb05a622e20fccdf9003d00de01b88c303f208ac460848f1bda234a115c8cf006e234c01c801f03f2026c90682031b4e093c13882c906161cc426441f991a6026c2c183b6806f230c2ec809b03f200dc2bb88ce83f3230c24188c6806f007c92d8557119a074404c809b006e100c20388c1092e1c9c25185e5226500de00f925b0a8200da0e2c2c50779011e45b88cf11760afc10481dd0b72341a00fc09b0766007c462804704f207e4466830b116e0b7c464822b1186176419983b30632060404c82c3038a22f213cc8c90456230c2ec83330766196c13c85f10aae181c31a80890751011e46483b3113a011c46082790be2155c3038635117a06f41cf42799192196c115801f118a0ccc20788cc808f232400f88c5076607e44668279013215741a192cb021a12a41c99093008e2ebc8794279863223220fccd0f00260a4200fc8c90766074404c840b0456230c2f985d9066609e42ab86070c4218d45e388bd003e22741d4830b03f10ea645e85a7116d0b7e2c0858311820c2c45b401f881605440d092fd003e06f42cf8fd684f3026420588cd075e0ea2115c3b311920ec411588c51c96230420d8279013638cc0a9889d05be0ef2115c8c907822274246809b07660ec404c88c9081608aa1e0c15307650c6620585e709520c620a9c3b102a50ef631488bc8767234c46483b30cb62b9c46343b784aa22da1d9c8d31192026c1db80991a1e0ecc46643b78aaa102c12488ce8767218c1d7c4a7118d0dc64678355118a026c2a183ad09da0dc4464865b17aa0e644634371a5ee0c9c1e088c686ab026c463817b890a10b4255817b18aa1e0439685ff075e1412050c2a51179026e04d8a750142291a04dc09b15ca18a455c82a5148e23444d491b08137291c685875d21662b1404d8acf246a0b4c52f43018b163b3a0b8c36d02e10bae24e840482bf0b0c0af428d81fa0492117c0250785079e18083f2816b02d43a2415f8b0608ba098c5772545013e02781308137291c04d8a750143057c468409b81361db40f38ae5013606d431b8033034e2b5c622803b04aa02820f3c09b054a1db204dc8d103ce2b941468ae51a16026c3af909f0f150a360068ad683cf291c0f382a504c62aaa0afc15f034a066c567896b05d62aac1468d8b15710a361758aab051a1a6c3c186bb059e0ecc6f142eb82be0694567819b12d612640cc82e706aa18cc27184a3158a1a6c3c085ff08f10a36175828d15710bae0af819b12d606946c58ace82bf0dc455c83bd159e0bac555815f076d0ef61de84a320220af452f43bd877a0dc455c83c715ca21bc52f43c7893217cc319829309c50ef65628371157225ac7b586d10e0637e42218aaa876f3adc89d896a8767) (ReplayFast.packedGroup 6 0x1d403c805f1dba058c7d980b3059a035a059c81d102606943cd40a7805601dc03c80a7103a204c4088d2b0d821b44976879a814f029c03d807500f202cc41c884d02be1ab4859867d0e962122059c02b005e029c03b8079057e0adc36086d10d8a1a6412686b1017e02cc06040d780ee01e415f82b70d8a093403a815f0135030603a8079112e057c42c40bf80f601e426282ed10b615c442c40b380f601e42be85730b561862053c0a7059e492a053c825059a208a02fc05f012b00ac06b8217043203046b2402f80ee01d403c885714ae207469586c5049a057c449402b805e01d403d8ef900560ffc07480b2805702fc01780f301662e0c089807500f2063c76a80951c424934015409580f201d45c1916b1d5e3b7469a80951dae1164053402ba17200ac9168d6b0749044e05e8d9e816700bc05940f3a57203a602f802f00ee01d475f40bf805e440407480bf0322062c0ca84c70a020c8425a40e9805e044c25d807500f6100477d40b380ea01e477040a790a60b34421402f81d2025c03b807b00f200bc442888f016615c425580a70e8100be03d802f10ca1cec43540e9912601dc03d807910b62134445912b1a5500be03b807b00ea0efc01786f52436221a059c07710d2223c449825f1109029e353887b19ea44ec5514095a2d617cc08d846b04f602fc0bc404580f601e4022809523a2029c11c9013012a18cc6c184990165035e03b80791f19029e31980951b06126405380d70c6602ca053c0a700ee01d402f8ebc816745d48b984de812b01ec03a80790d0e025469a805f1a7902563439219012e484c04a82650436002c06086ea812b1a1c8b5807b00f2359c6ed86e907fa3782022c63300f601d403c80450d0e485469a8ddb2426190c1fe8e2e808b474402280b301a6047c1e783d707b602540798ea907b9034e0e78d95043102ce8e8809901d202cc24c81310286034c0b787a31a622d920a1c16902da1e8c0e58b648263029c07980d3893218cc0b1926b0a621f5a059c0b306a501168a580d323a201d403c8045014e3b6c29e8f02823f01d403c8eda808b01dc03c804502c603cc32f8f8c808b126493580451a7e3c5c00a829b19020494728879481e701dc03d8fa681a74744319807700f6105c622887901a603cc0b183cf1f4d03ce1ef82012205034e03d807507960f6c77c40b38c66144c28c925b00264a2430440b186e60262053c07b00ea3be2032c80d0bd247aa02fcd9d0619010e6258808805f01ec03a8079077e34542b84023a136083c150400f8bd204c2002cd23068e0d14219913b000a008c05380b121e604846dd8233014e02c40dc802302420a9c0d787b5001a1eb2002c05f03d203cc89d8d23068e0cdc1a28327045a1dac1b6843308a600bc5be8a3f073a44fc3128623016614942fa82cb25c22cdc7a8826122d6047c251910d09720a9c27584bb17e243cc763859707d215040078033028600144ff89d913ee282a002c3670d2219b4021800506d2034c921865900ca10941018cdc8287336c4a384251411003e26e89a303c2133c284872b0e2219f4007856d1422335c0cf847a801f003c18b40b380be07a46918337073a0d14116843316fa13f42f982a7227e188c3128a3f01e644ec2b080b306b60e52059c23104ca06ec10d405f9a460d1c19b8ec9014e02cc02f8dbb051103ce640829b1a46320489d8dd122a60e141a2876b06da07a41d18df9227e0a641ba82a70f6203cc16590db25c103ce15382351bfe0bfc13e8bc10cea460c0a183f11d3e425c7ed8f4b1f5e421c23a80f2846b30bc10d42338be6119a116c5bf0866172c2e38b6e8453192400f421f8bea10e2108c18b0469080619a802b093e089c23883a0839302b492340fd886646f423380fd087600ac00a81c91a4507e621d8f7e83932dbc28681c8838b0f4c20d41159156067408a41c381364a3c26a41bf83e20a5a0c4c2bd25e5055e50e827514c905567db8f5b02523caa0a5c14b113e235c0d088dc82970c7c57f8972828b0674159413f9bfa0bf207ac5d70df9039e2ae808881bf123c6a040db85a636fa05dc1af003d02962e18433011b004c30540478806128c6d840379bfa016c026401f803e232c052809b0176037c06d88d301ce00dc152863502b60a5c46788cd011a055201bc0a51172037c023809b0176007c465857f006e175c45e88cf09de04fc30c88b70d62107445d40e781be011c00f88cb006e07848c488ce81b7037c06d809a81bf039c4648481118d011e04d801f1196153c4698543119a056c45e85510132039c05d857f014a00dc2eb804701be0ccc33481be808f233c04d801f1196153c4698543119a056c45e857f0bae22dc45d82cd02ae011a073c09b003e232c07a81450a86039c2f888cc828b026c07a8145117a02ec00f88cb014a22ec4678233059a22dc0ab822081eb007c46588cf09de02ec04d857f014a234c2a785dd0466084410f88b68177026c052801f119623040a588cf0312232407a81c306e202ec074855b1199070e01b801f119615fc2eb865d0db6230c14287a9190e02648a588cc831323040c488bd006e007c465834d037f1e046c688b88313052c04d80a5003e232c00182a50c52056c62088c5119a4abc461414b803e232c04d857f006e175c469854f0e261d8491d88c681eb121446340a58142)) (q (ReplayFast.packedGroup 6 0xe4006802b15862b1c01c87130eba42cc3b28647004e2af4511817d015100ae31b81b503c62b0a013c255158d00360af8c4b008600340af89610056011c2eb914b004e28f45358a23157a0b3c2c38654808f020c5cc402b80862afc0238131079200aa023c05f001a170c8a68027008604c402280471832333c0f98b9880bf057c013804300be181c2a08063013629ac51e8ac1023e288a031cb291832334466781a91731017e0af8633008604c455f81770055009e0af800d004e452c0ad806313f62e7460d805f1995018e0af800d004e452c0ad928f010a15fc0af802702b600348a580850bae04c4535817700f21c22013c15f1896057c04280270b1e0034098802b08fe05dc31988790446401c6a68063146102160218abe804f010c0138abe810714940ad80831832017e97791c10d9d009e013815f1896011e0988f430057175c04d8a6b147a06cc560402782be00348a589a31522057c006914b026200ac364802712c22af49778a3c804f056c535400d801a2b1c01380030132010c4b08abf14d62a841e48a3d003e066c1968107088a3daa013c0470a82009c0018099008625845118abf14d628f400f85870bae02540cd871d0be244940bb4047804e000c02181310506007c02280851bce2584511809b157e29ac17b8a3d00be066c1b58ec5008e2af2042c003004e01141418085037a25840518fb6810b37e4009407b97662af2022c07b1589009e00f80270086011404c81710be20e34306404580c2009c022406180060abc95f81b70edd0116001826f008a06f461482230c66125492d80f906a1011632481130c660e3404c9259024e108c12e40278fe6010c022806103de07a472c844b089a188c30f805d0c06009a030c1ef03d239643a24045853a389c00986030c0a02948de4043808a2d8404d804503e20034098808500c213d496585410aba08dc6518adf19ae17640218577082a1d24103813b0b49018602281f11b960214180829700c20d240d34061808a0214030858d014e048c1998003013204c45358a3d157a4a3c1678256814f000c2b2889a810b01140b080a70132000c06f8143010a2a8206fc5410a961acc56040858bb204c43348781008a057c1a4808518ee2dec0a08c0e810b1764203832901be1a1413880851879057e0068ac6814f003405381d1158d029e0a180a71541050e2bb858118f1029e02284f502c2003409885d90cd21e04044855d13fa2b7c6598c55138e0d82022c00d158e057c098855d076207440228d0f083e2cac19980a70bb22a82053caaf0cd21e040538f8b198d029e0c08abc808b057c0e883b10262029c02289fb0286328465889c71275029e1d8855d054a18d42d98e15221e029c2df84a10c4e146458e910b1e9e0e42022c15f076207440988045095a26d45338c15138e240a022c07b02be0ec40b08131008a2c4c4ea8c650b060c440b6404580f6057c09889610b020ec455080450d9205b61d88aa10bb2382c7f588ea82c3136c632849313c1057e098815d8006026c51e8a6b00f6431a006c15d001a04c404d8a230b0637b20aec15d079247141b2415d9e8605740988dec82bb003459f414389862cb2006c255001a2afa098c96105822952054c039057e2bba031c5c900c602a2096c03f0555047e2a181a88227181c30785f30025042e3a9862e81e73aec7568ab481d34afc91085208003000425840d7800245a2060c49909bd02fe728801e8167163403084be814f18d422e85b28147028c0ce819b182d028e48181a1127102562a38ac0810f2a441978aa08107333c8a58cc480f745e4511405f8b060684903805e80f326ec51e407787f20cea003ca19018a001c75a88210f8e223443881fb0105001e6928345025a07d40f680070c4a463c56f85e51432031472c86bd1f0a187c9788ccd20c212d48748079052a17dc2e98323021a421403b8f491e0a44cc0ae831680f3031450c834525e2349425a8ccd03da07d472c86bd1f0a021c7754077810e350a03ac217043202b4878406580020b5a02fc6d1103d01162ec8758808715dc33440018002010c02285fb00720002022c5dd0001010e3af91710086202c3af800104aa1b04426805f008a203202fc07700f20afc15c828f1069011603b80790575010e3af917100f601e42b887fe8003010c3ef8001008a066c3ca404580020b1403b8075008a058424387f0808b1a3c36b87d31ed6000600087b8805f066c00f402b8bae0c6a000c80900860114017802b00f601d403c82dd012a00044088823059e4034776884d04ea408412d8280800300ac017809505ba01dc03d807500f234ac16686c50d623e5c7768e07049a1e240b18f311f86000489e806500bd000603b80791a561b1c353807b000220bc38c882a800301dc03c8d2b0d8e1a9c362824d0d861aec166815100f617a4000881d0e32206a000c28f0146000403a807902be029c19984c5087e042a053c1dd112d025603b807b102620e442b8825057e483c36386a70e322152017c02b00ee00bc2518095102620e441282bf241e48bc89e4095805e128c015807700ea01e402f87d91a5647ac36285e9049a01960af883480bf01dc03c8065102100be015802f00f2017c053809500ea3b740b18fb3016620e40d2879e816701e4053805f01660b7441282d3201d02ce01580a7012a) (ReplayFast.packedGroup 6 0xde404c413b86f60262098c37f013104b620580988247154404c40479a8e011a00ec0070039047e2468144800f0ec4003411389021332087c5cb167104061cc84ab06ad035e08780de81670dbc05980d7238a000a07dc2dd01f60c4c14f84a5205903ee8108f8f08ea409207cc25d013103c67dd8f531f62149c55a40ef894e1f72000c00115b1001e000800681cf00040e940df80022b7a06bc0010a51033e000835e819b000487440c7800206c2062c001029902ce00082368153000406640a7800239ca052c0011685028e0008b56813b000464d409580022e5a049c00117dd023e000896c81170004503408780022e32042c00115a1020e0008b2080f70004599407980022e9203bc001135901b60008a6080d3000454e406580022c9a031c001157501860008a2e80af000453b405580022922028c00113e5012e000899a8077000455640398ab2033a013c00115c5004654781cd0d11000601d801104aa009c3278365238a00042608027134600e412a8054807700440258a590076012c4b2800106ca471454a848b0bba137495d403b86ca471402587f9008d0046000804b0022015c4b28a59154a1774898875f00c200ec15f8a2700a2003201dc00109820ccc01d4061809601a454a405780c2342c3b286470022015c1b280630b16127c687834314b600e404d833d14b9018e0008a4f00ca026a030c01100ae095403082bf00c62874034c09b000201962048ae70019018e68587650c8e09541b2858b093e343c1a18a290072026c19e8a2a80c3177412a800109820ccc01c83830bf9015e12a800109820ccc327895100ae37b2008c04b02a2004432782c104aa2962008c00109820ccc025801114b209546f68a1700af160c04d4011813600042608333002200ee1058dec8023000400884c1066637b42c080571a1e0d92008c00109820ccc025803b15a600442ee868c807700042ef85490076458a02bc04b152a095459f403b841609541c140018ed20d94025809b00022b2412a85dd144a160c02b803b12c6268c163886c8077026c000804b159209545128583004e00ea02bca250b06471401dc333201237b2000c01f06ca012c0008255001e1fe44b2803b156642c43af87031c22016c552403b809609542ee800f12ca0d940028aa50416124495d8a588003000401c83650136012c01d8a2708de1c4c3af87610bfe015c4b28d8b036a12648908aa5001a128c23c40578096175416383150d9a2a548e28aa4807700ec0fa836500c2015c0da919f235d018631b8533188a343c086840d00d1015e2ee83651a222cfc34a400186ca17e400091c5011e2cfc68f804b144e259473c8d26800300e404d801f00ae288454f8a3b156e1fa42ee87130eba42cc31b914103c6092496c9155030606d41f7827704e6257c57a800080af1c4c3ae90b321a60032028c48100a100d68a48b30803b37f4023401b8e4219a2008c2551451002e008861d003a092c23880110c3a0074122923f0496024c984821d05ce0eac077839b00ae0944005801b23a6390c20980d680170b9c17a808b00160ab4375917523b2340c1f480d6803b18740088883006a11b400e80171c9900d613e800f012e11c4036847100ca115c2df85c905c200d48b582d505b204a4235892e806b003403392bd00d1007630f861d08da48640b540118022187c206847102dd004607791f70016004430f82ff047605ba008c0110dd60ffc03440118c3e025c7108d9d044d003e001800f0932315c2c680351f4238b4059400f801e11c487c400f80c21cc462582c901f600442a08035003a46bc201809b1492003c571401180c21cc489081970006312c78a8deb00220fc48d7841904d214e2008c0610e6212640da801104510186001806300c101968ba82f280c737ac0da84990eda44840f384b306b1018613e827f1bd606d424c8cf7047e05ac8d780772241017e016822e809b3f8c04e4047a2121f8c89c804d018e2df45b840459ca21322021ce5d08ea39ea019cb65071e0262013c0c506c9008e0b98fc4801b009c0068c4b14d50036011800d157d00ae2f8863303550036006802700560d2451182c302b90036006802702a628f416785e9005609e42798557069207447048a2300f62a845488b3f05860402015ca3d00560b9c560809b02821e143238033008a09045114033804e0034185808901ce2a442a086dd013100ae55f8023947a008c2eb8a2314aa2b0c14781ea8047026c011857f059e17a42eb8dc9057a2952011c00d059e0b9c23f80332276008c25a804300c2004c0c682dd206a03c44974023804e0034019913b08fe008c16782e70c662a446c18d4f05ba00ac155403388fe008c01382cf05ce00341998633152200cc16e812d21dd008e0068023091e2a841d684ff027e031c021c2eb086e44e2011c3ad004e0b3c2f4809b0046011c02185410a862b042f89125157a01ec2049240808f0034193813f010d010e2c284ff14aa0af49598dd280471fb404d8585075a003410e85e92276021c021806514aa175c15e86690cce42f435c91db0045010e04380270be60b9c04d82cf09fe15042a18ac10346186c723831d05ba4112019c0970b1e21e420b86e280574a5c03987a309c9009e5638769158e00cc55f8a5500562b1c01c87130ebe1b040138b2d19aa46fc5ce402b958e))) (q (q (ReplayFast.packedGroup 6 0x111c3a7800b0e520a6c0008c4b037a0042007c02f001d004614680be801f000400786250c46182c2e080e9000a125425a849b003204cc625849d037a02ec0c98011062640ca007c0010c4600bc329400b96c200046258625001e113424d8005003e002c093805f017a02ac926821b10ed002e0008623001618fc24a8c4b037a39448a990f30e9e445400ec139027d002e0008c4b092a06f400292210016394200cc0010762106a008c001189643fc1da903a801f2db4226844b092a1d1420d80010896012424e84950c46005400280f9011a00040028c4b0c060332005c49b24da0492000c00b000a00040078dcb000e0ee41728013037d003e00780a705060a9c01392d0800300640008011003200740054011801e0b742b38259004e002c00280108033012c01d8039001647140028027003209642b38021206d012e00782dc8077002c8e280050026003c05382590ace407a01cc00b238a00146fe871500260a62017c00500250006017808f00da003c06780c70002175c05986190d920532017c00f00ad009e00780a28033172c1558fe300dd00460099036801f36ec0058003238a001c063800f0002175c00f80470166004452b808b1f0e01e2008c0b300160014028811f01263e1c04a400f80b6002e02a809b00da002c00c80a9001e004400080f50f02036a008c06d004e0b4c017800b0076037c00f80030022469c00c80a9001e051406d8dc90f06176435d863d0139009e017800b0076037c00f80030022006405481450096021c4e380948033006401780030076037c01380010023004401c4027804e01b4007800b00ce018201dc5e500da003c005814500c200ec02a82bf0bb21ad200cc02700c60064036800f005e000c0a2801f00ca0afc10480670002343c0868e4102310196005807b010603940324067857e116a031c01902a201b4005802f05ce019c034806b00c6073c03a817f24463fdc78190030de640c2035c06d001607fc136806b014a089402a406ba02a414410480e680d30064017800b00da026c033800f0006085c031810d09ce3b1c2a085590002088407380a50189018e00580632032082405240678016100c61782172416018e007800b2032082407380c4803300bc31b8499036a009c6f9802f0172003c033801900c5019e036800b0106089404340198bce1c046af400f805e0ccc0af800300d602ca005c055020200bc0a2800b010a003c006808f1c7201b2005c00b00d2026c204805500da0b4c02a85e905b60032005c101001a00641cb800b0b1e00bc0018077029e105c33d8c8500ce11c487e407780160514036808f007604dc1608085094e368200cc09b001602cc01781450032009c03682c10cca36d434c80010e36035a00cc08f0017163c01780030136003c0058d83012e054c00c8109001a0cd45d88397004e1cec042401980fe006403e405180960144673807682a70c0c3b8402f8076054c0478057028a209c36880a3058a00bc176415380da015c02a815302ba057e034848f0075057614782bd05ba028c0a2801f054e37ec33487090d7206640b985e91bba1f6a0a9c2dd014605140a9815d014e0a0c17d415d857a05141858c330bd237220a9c2dd01460ccc0a9858f061611f4153810905f2159c12c903682a7029c15e90c6829b4b8c00f4145813615dc01340cd824a033209fc1bd038503f67d5908f08ea4202002c0fd000a000a07ec0fd06dd03360de80ba800b44fc30f84332272348c692800501fa03342fa8a530e52389a066c0010bae02cc19391c5019a037c1f88ee30cfe02a433241239d1611d474940fd8be60dd407e913f0c3e348c09185f308660014394832a824717cc1d880fd06e9046606f8415004d04062ec803a8173312c02d803b189602e400f8107011d02e689090f9235e12640da81690322003c05c841723d234fa05cc76d1896069a05ace9d0232398a02dc263092a000c3d891c51a3e136402d84768143150405081010be2449405c80b52272028408085f10a82173429a826b0a7502d605a8101014218fc31191c50a8217c48928c2f241626945ed40b5816a0fe42a08101014217c489290de816b150408080a10be2454c89280b5001a04fc091830709360f4c6aa81bc827f0e8c0334123827e000c2a08101014217c48928122827f02d48a9800d074605340a2813f1f9611d47c141459cb611d473240b58a82040405085f1224a106c0e28423028a051c01480b4829b39a409f8fce82471eac09180d8828b150408080a10be244941a3833e820304041a280030a820a9c0a241018002175c0508403064e026c09191c5020201a403087a5029a023a080c0010136048c0028063001a009c8e2810100d105362a089410a7e44e2050c0a1069e0d141f840b9868a12f2050c09b017202842a18a42814302e4050834502a62e9a050c0a1029902e605080b9029b106c1a58ce4817302841a280b9238a150c6258675185e0b8c5df8a71059e416205ccc4b238a19d461782e314de2efc1028ad30a820b3c75640a1829a0d140ae83f11896026c05c8a6f238a00dc56980a10516259205ccc4b0bae150c2bf8a71238a00dc0508a970172259a0aec14d068a056e52181538136150c520414d8a820d3c92d8013221d05168a990411cea04fc81d409986ee02620a1c37d013105061c08098827f) (ReplayFast.packedGroup 6 0x5c002800f238a001c31180cf00f6003422584b50ba20a6c0fb82130a7e00940238067004e0074018802a805b015c3118621016600b41a3805f222500b63118450805703c47da40298102002409c826701ee01041088bbf014a01ec0604017802e006603680b1238a011a00bc00b0896170c8e2800500f6024422080370099004603c8018801300240348057001201a43d1801100d60d4c0164011801201a43d1867700320144014800900d21e8c03e80350026000c03680a5008a027c10f800d092e1ce467980b90186304400b8215010a193c034857506620f7c193804f00560044811403580320144004806900d600d40ba81fd00fa01646c1804f00ce1e8c2a080130006434414d80d30aea046c251803923aa1e6405f803a806b002403487a3005b00cc014c00900d215a403b8293005100ae7c98062805300240348012803b40a4900902c801301dc03f807b0192002402f919b017601b404b801b011a18842cc810f0a6e3f8c14d810502c61f92004c07700fe01ec004802d000a023425b800d00da188c05a844b00ba02f48e282af0e1e007200dc07b00da188c0514009805601dc03f807b0666002402585e9007201dc0cc8d5d105a01cc2518292801301dc03f800900f601b404b80290666066400d8a1f1472010c11e871c803701dc03f800900f601b41998199167a01dc03f807b012e00a400d87210bb20e9c384401b8bb200d4178801b0da100a6311861b0c4201dc04a84f3007e0ce475180290add00ae03b807f00f60ccc0cc8aa30bb202640558093005601dc03f807b02ce1c72015c02b218d02ae1618a24813301dc03f807b00c9024e5d18ae90b062cd2031c071006a287a004c07700fe01ec30d80631a0207241fd80090a71018e03b807f0f46019c03d806300aa026c09680c680c739c48158141205d017605a844b22ca058c05e403f80c63822018c0730062024c1c4403584ea026a010c00b000a061a00ec021003a12ac054402da2ba0172014c103225900868288e770132412a00bc035004202b4102802d019a02ac0148025002e00640098ed303da01f4090800503be070401f87b7193a00ca01fc1ed015a03b407083d9042d00d62b18021806a01ac0108fbf00a21cba010d15d0072008201ac0250052005c0d6807700fe186c79e8077004a00a400b81ad006a075429d403580ee00940148017035a14ec05780ab00ee01fc03d8013001a12ec002862101aa035c31180ad005a005c27b863b1f7e00d419883e5007d035e055814881ab033403b8029056a01fc3118168819f01f400c40cd81c603ac07c8013019a00a40fe81c0819b02bc07580e30066015c7df8513193a0374016833121f900768448e97013241ea008c01d002100d600e88368057007401a400180560002029c01d00a5032600e9004818f00748a440c5803a045205fc01d099102f6000801d03b502ee00e82d08173088c0004041803a010205bc01d0a1d00c600e8030816b035400040b3803a11f2058c01d239102a600e829e814f007417440a5803a30a2051c01d20e5027e00e8776813b00749494097803a3c9a04ad2690001024e00e88aa81234494000408fa4b60002046c01d0279022e00e820c810f438c00040859a5e0002041c1a3000101fe303800080fb1814000407b8c66000203cc603000101de2f8800080eb007441d4073803a29a2038c01d14cd01be00e895680db00740de406b8aae0002034c55b0001019e00e828280cb007453640638aba0002030c01d1495011600e804480bb00745aa405b803a0b7202ac01d05ba015202cc3db02c9015e00280138026006202ad1f120a1014600c8005238a004a026c01d1461012e00e8a328093129c00640458eee48b2021ca1f0b0e2a92004c001040a00242e68bda807f00fc0228043009204c40918e5e8093418c23a8f9a8087050409d8042808b01140a0813b1d010116749813120d500fe05a87d1028603f201dc63111c1000e00182dc8033006401cc01d23e1006600e80188043411482580b11ced0076625800080330b7481940158e0a0004157800305ba004c95f811700e201cc01f87a3207200142f98015015a02ac0a3829b0ba2016406480111b661e644a8401191ca083408e8641020e02da007c00b230a112a005c0010c46312c002849b092a1274006800f0c0e170c2ed85f1096a06f4005801d080600646178bbf050e004401084ab1fb100865348ab5004232dc5ca82cf021500867ed8fbd0a860eea008c47f0f560364048814b0022175c2a1830f14d10076007801d072a03e200ec0010c46003c30385c30c1e12740058495189600142f8828300262db400e90f2802311fc3d580910296175c27685870956004401082c322650086255842d004204543154021885a26dc5b1873514ad00460ac9132801f0004311805d000a008404f801f00421dec00885d1086e10d40268001093a003c24d8c4b092a06f41d886230c7e00340028283004e0552008c0110899009e0008b151896014c0f285d7004e1b9c4d8817b1301009e0008c4b004d00be2528fd4804f026c94781572292102408940218002004422684370ba207646258625004211f402640218002312c24e8495037a0014008849b006619d407f800d244e11340a481d91e3e19cc02280fa80230004301849d092a003c1d880050c3e)) (q (ReplayFast.packedGroup 4 0x6400e8471081a43d402d8039004201542d08ef11ff23fbc15881c700150086206805b08e209c400b800921ba118c75d80f300a600a4121401d8032026c00d82750012001c06885a100aa03ac010801d059e2854044815a80431eec70988ef1d3604ac7bd401d8032475200dc009033200e417786cf2166368c6c68a428033006c0418d60802f00240eb859d0535003e0028007001e022404d823d154a00142bf807114720b3c02d8a51002e0d740c48a9f011e0cca00bc12f02e639da007c00500c6019c045805b2045002e01e86f70195001e02d80391e65001600384c10016001400c80128017001400384c1096a001c024800d00ae001c02d8005003a003c00b90ff0016463200bc00500ae00740078007238a02a40178f77034a031400b8046803b016c11590548017002c00e838b070e46ec03f40179bb201d2003c039000a004c002802100e6001c8e28027002e009452b8cb5172231bc15e85d70b0a17a46e484850019005e00280171561009e005805b004e0e142284021803a008402b800b08a2112c1c28086804f002c00e807f0b86112405090568043009c0108017892a0074002801300a200dc00b80a701c600ca010c02700b6008400284b51d75009e0128005096a0014007805b1d750096938801d8c46114402b8347005a) (q (ReplayFast.packedGroup 3 0xaac0098011001614bc93181f90241002e001800780724162002c039000600042b19059000201ac0864001803e016c000800f0096018401c8005026a45ac00b80650d7e0032002c00100960a3c003800b000a005e04780b71ec50016002833300ca003414784a701de04a40c2400b800e003c083800100de012c0888019030a05a424c800d094e0192000c039000e003c083809b0016005c8b5805b02221764000816908fe1264006849f0fc210a47e281a514ae289454982bd01120c24564400192a625542f4828f0546192c35d87890da6368c90289670002027200bc00b1ca2016c01c80230017026c00b801b04ea) (ReplayFast.packedGroup 0 0x800300d2043402d80068007000400a80030072007c0028009231a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30708 : (runProg 6 (evenMask 217) (s30708,get4 s30708 0) p30708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h55 h63 h64 h74 h76 h84 h90 h91 h93 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7628 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5037,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5575 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3104,(R (R (R Z6556 u28 28) u44 44) u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4610 u120 120),Z7835,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5131 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2351 62),(R Z5735 u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,Z6860,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z430 65),(R Z4829 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1650,Z5242,Z1650,Z1650⟩,⟨Z2566,Z5934,Z2566,Z2566⟩,⟨Z3707,(R (R Z7032 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z723 7),Z4932,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1837,(R (R Z5461 u91 91) u120 120),Z1837,Z1837⟩,⟨(R u62 Z2786 62),Z6248,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3882,Z7298,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4248,Z7699,(R u65 Z27 65)⟩,⟨Z1078,(R (R Z5064 u20 20) u84 84),Z1078,Z1078⟩,⟨(R Z2080 u120 120),(R Z5634 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3201 126),(R Z6636 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z298,(R (R Z4736 u76 76) u91 91),Z298,Z298⟩,⟨(R Z1363 u28 28),(R (R (R Z5149 u20 20) u84 84) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2396 u109 109),(R (R Z5765 u109 109) u120 120),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3501,(R Z6888 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4856 u76 76) u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1703 65),Z5275,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u122 122),(R (R Z6013 u44 44) u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3758,(R Z7077 u74 74),Z3758,Z3758⟩⟩,⟨⟨Z774,(R Z4968 u93 93),Z774,Z774⟩,⟨Z1898,(R Z5488 u91 91),Z1898,Z1898⟩,⟨Z2897,Z6316,Z2897,Z2897⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7377 u99 99),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4380 u93 93),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1121,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1121,Z1121⟩,⟨(R Z2157 u44 44),(R Z5677 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3326,(R (R (R Z6697 u44 44) u55 55) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1510 62),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2454,(R Z5812 u117 117),Z2454,Z2454⟩,⟨Z3591,Z6933,Z3591,Z3591⟩⟩,⟨⟨Z623,(R Z4884 u76 76),Z623,Z623⟩,⟨Z1749,(R Z5308 u117 117),Z1749,Z1749⟩,⟨Z2666,(R (R Z6088 u44 44) u108 108),Z2666,Z2666⟩,⟨Z3808,(R (R (R Z7163 u44 44) u74 74) u108 108),Z3808,Z3808⟩⟩,⟨⟨(R Z809 u76 76),Z4989,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1949,(R (R Z5518 u93 93) u120 120),Z1949,Z1949⟩,⟨(R u121 Z2955 121),Z6416,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4080,(R (R (R Z7449 u28 28) u44 44) u108 108),Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z141,(R Z4500 u117 117),(R Z7801 u99 99),Z141⟩,⟨(R u71 Z1165 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5703 u117 117),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3376,(R (R Z6775 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4781 u76 76) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2502 u108 108),(R (R Z5847 u117 117) u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3642,(R Z6981 u55 55),Z3642,Z3642⟩⟩,⟨⟨Z676,(R (R (R Z4913 u20 20) u84 84) u109 109),Z676,Z676⟩,⟨Z1771,(R (R Z5435 u91 91) u109 109),Z1771,Z1771⟩,⟨(R (R Z2714 u84 84) u120 120),Z6172,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3860,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3860,Z3860⟩⟩,⟨⟨Z864,(R Z5013 u109 109),Z864,Z864⟩,⟨Z1973,(R Z5542 u93 93),Z1973,Z1973⟩,⟨(R u57 Z3021 57),Z6484,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4140 u20 20) u84 84),(R (R Z7508 u44 44) u108 108),(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4183 u20 20) u84 84),Z7641,(R u1 Z15 1)⟩,⟨Z1032,(R Z5043 u117 117),Z1032,Z1032⟩,⟨Z2044,Z5589,Z2044,Z2044⟩,⟨(R Z3119 u122 122),Z6580,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z268,(R (R Z4636 u109 109) u117 117),(R (R Z7843 u44 44) u108 108),Z268⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5135 u20 20) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2360 62),Z5741,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,(R Z6867 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4834 u76 76) u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1654 u94 94),Z5252,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2584,Z5964,Z2584,Z2584⟩,⟨Z3713,(R (R (R Z7049 u44 44) u74 74) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4952 u91 91) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1860,(R (R Z5469 u91 91) u117 117),Z1860,Z1860⟩,⟨(R u62 Z2792 62),Z6264,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3886,(R Z7325 u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4328 u91 91),(R (R (R Z7714 u44 44) u99 99) u108 108),(R u65 Z31 65)⟩,⟨Z1087,(R (R Z5068 u20 20) u84 84),Z1087,Z1087⟩,⟨(R u57 Z2089 57),Z5657,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3230 63),(R (R Z6652 u55 55) u99 99),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4741 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1449,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1449,Z1449⟩,⟨(R u63 Z2407 63),Z5772,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3521,(R Z6895 u74 74),Z3521,Z3521⟩⟩,⟨⟨Z547,(R (R Z4864 u76 76) u117 117),Z547,Z547⟩,⟨Z1723,(R Z5286 u109 109),Z1723,Z1723⟩,⟨Z2633,(R Z6028 u55 55),Z2633,Z2633⟩,⟨Z3763,(R Z7107 u74 74),Z3763,Z3763⟩⟩,⟨⟨Z780,(R (R Z4975 u93 93) u117 117),Z780,Z780⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5496 u91 91) u120 120),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2904 u64 64),(R (R Z6333 u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨(R Z4014 u76 76),(R (R Z7388 u44 44) u108 108),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4407 u93 93) u117 117),(R Z7775 u55 55),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5100 u20 20) u84 84) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5683 u109 109) u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3337,(R Z6713 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1553,(R (R Z5172 u20 20) u84 84),Z1553,Z1553⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5819 u109 109) u117 117),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3596,Z6940,Z3596,Z3596⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4891 u76 76) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1754,(R (R Z5421 u91 91) u93 93),Z1754,Z1754⟩,⟨Z2671,(R Z6108 u74 74),Z2671,Z2671⟩,⟨Z3827,(R (R Z7171 u55 55) u74 74),Z3827,Z3827⟩⟩,⟨⟨(R u1 Z817 1),Z4995,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1954,(R Z5523 u93 93),Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z6432,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4121 u20 20) u84 84),Z7466,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4527,(R (R Z7808 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z5118 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5713 u117 117),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3384,Z6790,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4801 u76 76) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1614,(R Z5215 u91 91),Z1614,Z1614⟩,⟨(R Z2506 u108 108),(R (R Z5857 u117 117) u120 120),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3649,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1790,(R (R Z5439 u91 91) u117 117),Z1790,Z1790⟩,⟨Z2729,(R Z6196 u28 28),Z2729,Z2729⟩,⟨Z3864,Z7270,Z3864,Z3864⟩⟩,⟨⟨(R u90 Z895 90),(R Z5018 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1977,(R (R Z5548 u93 93) u120 120),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6497,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R (R Z4153 u20 20) u84 84),Z7520,(R (R Z4153 u20 20) u84 84),(R (R Z4153 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4199 u93 93),(R (R (R Z7669 u44 44) u99 99) u108 108),(R u65 Z19 65)⟩,⟨Z1047,(R Z5052 u117 117),Z1047,Z1047⟩,⟨Z2055,Z5601,Z2055,Z2055⟩,⟨(R u62 Z3190 62),Z6596,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z289,(R Z4660 u117 117),(R (R Z7849 u44 44) u108 108),Z289⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2367 62),(R Z5748 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3469,(R (R Z6874 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z493,(R Z4840 u76 76),Z493,Z493⟩,⟨Z1659,Z5258,Z1659,Z1659⟩,⟨Z2596,Z5980,Z2596,Z2596⟩,⟨Z3733,(R Z7059 u74 74),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z746 71),(R Z4956 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1867 u99 99),(R Z5474 u91 91),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6280 u44 44) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z3976 u76 76),(R Z7346 u99 99),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4356 u91 91) u117 117),(R (R (R Z7729 u44 44) u55 55) u108 108),Z35⟩,⟨Z1103,(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),Z1103,Z1103⟩,⟨(R u57 Z2102 57),Z5665,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z6672 u55 55),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4747 u76 76) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1464,(R (R Z5158 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2423,(R (R Z5793 u109 109) u120 120),Z2423,Z2423⟩,⟨Z3545,(R (R Z6913 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4869 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1734,(R Z5295 u120 120),Z1734,Z1734⟩,⟨Z2644,Z6048,Z2644,Z2644⟩,⟨Z3780,(R Z7139 u74 74),Z3780,Z3780⟩⟩,⟨⟨Z794,Z4980,Z794,Z794⟩,⟨Z1926,(R Z5510 u93 93),Z1926,Z1926⟩,⟨(R u57 Z2939 57),Z6356,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7412,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨Z88,Z4434,(R (R Z7787 u44 44) u108 108),Z88⟩,⟨(R u7 Z1135 7),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R Z5690 u120 120),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3352,(R Z6732 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1564,(R (R Z5176 u20 20) u84 84),Z1564,Z1564⟩,⟨Z2482,(R (R Z5825 u109 109) u120 120),Z2482,Z2482⟩,⟨Z3615,(R (R Z6955 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z652,(R (R Z4904 u20 20) u84 84),Z652,Z652⟩,⟨Z1758,(R (R Z5425 u91 91) u93 93),Z1758,Z1758⟩,⟨Z2678,(R Z6124 u74 74),Z2678,Z2678⟩,⟨Z3832,(R Z7181 u99 99),Z3832,Z3832⟩⟩,⟨⟨(R u65 Z845 65),Z5000,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,(R (R Z5528 u93 93) u117 117),Z1961,Z1961⟩,⟨(R u121 Z2963 121),Z6452,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R Z7479 u44 44) u108 108),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4548,(R (R Z7813 u44 44) u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,(R (R Z5122 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2306,(R Z5722 u120 120),Z2306,Z2306⟩,⟨Z3390,(R (R Z6835 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4814 u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5224 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R Z5866 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7007,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z707 7),(R Z4923 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,(R (R Z5446 u91 91) u109 109),Z1821,Z1821⟩,⟨(R (R Z2743 u55 55) u61 61),Z6216,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3874,(R (R Z7279 u44 44) u108 108),Z3874,Z3874⟩⟩,⟨⟨(R u90 Z908 90),(R Z5026 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1990 7),(R (R Z5559 u93 93) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6512,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4159 u20 20) u84 84) u109 109),(R (R (R Z7548 u44 44) u99 99) u108 108),(R (R (R Z4159 u20 20) u84 84) u109 109),(R (R (R Z4159 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4218,(R (R (R Z7684 u44 44) u55 55) u108 108),(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5060 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2074,(R Z5626 u109 109),Z2074,Z2074⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6616 u44 44) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z294,(R Z4716 u117 117),Z294,Z294⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),(R Z5758 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,(R (R Z6879 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z515,(R (R Z4846 u76 76) u120 120),Z515,Z515⟩,⟨(R u1 Z1672 1),(R Z5265 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,Z5996,Z2605,Z2605⟩,⟨Z3739,(R Z7070 u74 74),Z3739,Z3739⟩⟩,⟨⟨Z758,(R (R Z4963 u91 91) u120 120),Z758,Z758⟩,⟨Z1879,(R (R Z5482 u91 91) u109 109),Z1879,Z1879⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6300,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z3982 u76 76),(R Z7370 u99 99),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4371 u93 93),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1112,(R (R (R Z5092 u20 20) u84 84) u91 91),Z1112,Z1112⟩,⟨(R u121 Z2123 121),Z5670,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z6688 u55 55),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1472 u61 61),(R (R (R Z5162 u20 20) u84 84) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5800,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3574,(R Z6925 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z615,(R (R Z4876 u76 76) u109 109),Z615,Z615⟩,⟨Z1741,Z5301,Z1741,Z1741⟩,⟨(R Z2662 u99 99),Z6068,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3801,(R (R Z7153 u74 74) u99 99),Z3801,Z3801⟩⟩,⟨⟨(R Z805 u76 76),Z4985,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1936,(R Z5514 u93 93),Z1936,Z1936⟩,⟨(R u57 Z2946 57),Z6392,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4051 u20 20) u84 84),Z7441,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4455 u117 117),(R (R (R Z7793 u44 44) u55 55) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z5696,Z2207,Z2207⟩,⟨Z3359,(R (R Z6760 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z344 7),(R Z4772 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1574,(R (R Z5181 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2490,(R (R Z5835 u109 109) u120 120),Z2490,Z2490⟩,⟨Z3619,Z6976,Z3619,Z3619⟩⟩,⟨⟨Z663,(R (R Z4909 u20 20) u84 84),Z663,Z663⟩,⟨Z1762,(R Z5431 u91 91),Z1762,Z1762⟩,⟨Z2695,(R Z6152 u74 74),Z2695,Z2695⟩,⟨Z3840,(R Z7208 u99 99),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z853 65),Z5006,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1968,(R Z5533 u93 93),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6468 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7487 u55 55),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4594,(R Z7825 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z5127 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2318 u61 61),(R (R Z5728 u109 109) u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3422,(R Z6856 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1640,(R (R Z5231 u93 93) u117 117),Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z5890,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R (R Z7023 u44 44) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R Z5454 u91 91),Z1828,Z1828⟩,⟨(R u62 Z2777 62),(R Z6232 u55 55),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3878,(R (R Z7288 u44 44) u108 108),Z3878,Z3878⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5032 u109 109) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z5569 u93 93) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z6532 u55 55),Z3071,Z3071⟩,⟨(R (R Z4168 u20 20) u84 84),Z7603,(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4178 u20 20) u84 84) u120 120),(R (R (R Z7629 u44 44) u55 55) u108 108),(R u1 Z5 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5038 u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2030,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2030,Z2030⟩,⟨Z3106,Z6572,Z3106,Z3106⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4614,(R (R Z7838 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5132 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2354 62),Z5736,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,Z6861,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4830 u76 76) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1651,(R Z5244 u120 120),Z1651,Z1651⟩,⟨Z2576,(R Z5950 u55 55),Z2576,Z2576⟩,⟨Z3708,(R (R (R Z7033 u44 44) u55 55) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z725 7),(R Z4933 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1839 u44 44),(R Z5462 u91 91),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 Z2787 62),Z6252,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3883,(R Z7300 u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4315 u91 91) u93 93),(R (R Z7701 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1079,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1079,Z1079⟩,⟨(R Z2081 u120 120),(R Z5635 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3202 126),(R (R (R Z6640 u44 44) u99 99) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4738 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1364 u28 28),(R (R Z5150 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z5766 u109 109),Z2401,Z2401⟩,⟨Z3505,(R Z6889 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R Z541 u76 76),(R Z4857 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1704 65),Z5279,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u122 122),(R (R Z6016 u44 44) u108 108),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3759,(R (R (R Z7078 u44 44) u74 74) u108 108),Z3759,Z3759⟩⟩,⟨⟨Z776,(R Z4970 u93 93),Z776,Z776⟩,⟨(R Z1919 u109 109),(R (R Z5491 u91 91) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z6324 u99 99),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,⟨(R Z3998 u76 76),(R Z7378 u99 99),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4387 u93 93),(R (R (R (R Z7765 u28 28) u44 44) u55 55) u108 108),(R u1 Z45 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2159 u44 44),Z5678,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3328,(R (R (R Z6700 u44 44) u55 55) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1515 62),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2456,(R Z5814 u120 120),Z2456,Z2456⟩,⟨Z3593,Z6934,Z3593,Z3593⟩⟩,⟨⟨Z625,(R (R Z4885 u76 76) u117 117),Z625,Z625⟩,⟨Z1750,(R Z5310 u120 120),Z1750,Z1750⟩,⟨Z2667,Z6089,Z2667,Z2667⟩,⟨Z3809,(R Z7165 u74 74),Z3809,Z3809⟩⟩,⟨⟨(R Z810 u76 76),Z4991,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1950,(R Z5519 u93 93),Z1950,Z1950⟩,⟨(R u121 Z2956 121),Z6420,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4100,Z7455,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4518,Z7803,(R Z162 u20 20)⟩,⟨(R u71 Z1167 71),(R (R Z5115 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5705 u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3378,Z6777,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z365 71),(R Z4782 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2503 u108 108),(R Z5850 u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3644,Z6983,Z3644,Z3644⟩⟩,⟨⟨Z680,(R (R Z4914 u20 20) u84 84),Z680,Z680⟩,⟨Z1773,(R Z5436 u91 91),Z1773,Z1773⟩,⟨(R (R Z2715 u84 84) u120 120),Z6176,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3861,(R (R Z7261 u44 44) u108 108),Z3861,Z3861⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5014,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1974,(R (R Z5543 u93 93) u109 109),Z1974,Z1974⟩,⟨(R u57 Z3022 57),Z6488,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4142 u20 20) u84 84),Z7510,(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4184 u20 20) u84 84),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z1038,(R Z5044 u120 120),Z1038,Z1038⟩,⟨Z2047,Z5592,Z2047,Z2047⟩,⟨(R (R Z3120 u108 108) u122 122),Z6584,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z269,(R (R Z4639 u109 109) u120 120),(R (R Z7844 u44 44) u108 108),Z269⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5136 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2362 62),(R Z5743 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,Z6869,Z3451,Z3451⟩⟩,⟨⟨Z462,(R (R Z4835 u76 76) u120 120),Z462,Z462⟩,⟨(R Z1655 u94 94),(R Z5254 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2586,Z5968,Z2586,Z2586⟩,⟨Z3716,(R Z7053 u74 74),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z740 71),(R Z4953 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1863,(R (R Z5470 u91 91) u120 120),Z1863,Z1863⟩,⟨(R u126 Z2815 126),(R Z6268 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3895 u76 76),Z7334,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4339 u91 91) u109 109),(R (R Z7723 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1088,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨(R u57 Z2091 57),(R Z5660 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6656,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4742 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1455,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1455,Z1455⟩,⟨(R u63 Z2413 63),Z5777,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3524,(R (R (R Z6897 u44 44) u74 74) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z548,(R (R Z4865 u76 76) u120 120),Z548,Z548⟩,⟨Z1724,(R (R Z5288 u109 109) u117 117),Z1724,Z1724⟩,⟨(R Z2634 u55 55),(R Z6032 u74 74),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3775,(R (R (R Z7124 u44 44) u74 74) u108 108),Z3775,Z3775⟩⟩,⟨⟨Z782,(R (R Z4976 u93 93) u120 120),Z782,Z782⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5497 u91 91),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2935 57),Z6340,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4022 u76 76),Z7390,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4408 u93 93) u117 117),(R (R (R Z7778 u44 44) u99 99) u108 108),(R u65 Z67 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5102 u20 20) u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R Z5684 u109 109) u120 120),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨Z3339,Z6715,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,(R (R Z5173 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5820 u109 109) u120 120),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3610,Z6941,Z3610,Z3610⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4892 u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1755,(R (R Z5422 u91 91) u93 93),Z1755,Z1755⟩,⟨Z2672,(R Z6112 u74 74),Z2672,Z2672⟩,⟨Z3828,(R (R Z7172 u55 55) u74 74),Z3828,Z3828⟩⟩,⟨⟨(R u1 Z823 1),Z4996,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1956,(R (R Z5524 u93 93) u109 109),Z1956,Z1956⟩,⟨(R u121 Z2960 121),(R (R Z6436 u44 44) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4122 u20 20) u84 84),(R Z7468 u99 99),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4539 u117 117),Z7809,(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2241 u99 99),(R Z5714 u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3385,(R (R Z6802 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4805 u76 76) u91 91) u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5220 u91 91),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2507,(R Z5858 u117 117),Z2507,Z2507⟩,⟨Z3651,(R Z6998 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1791,(R Z5441 u91 91),Z1791,Z1791⟩,⟨Z2738,Z6200,Z2738,Z2738⟩,⟨Z3866,(R Z7273 u99 99),Z3866,Z3866⟩⟩,⟨⟨Z897,Z5019,Z897,Z897⟩,⟨(R u7 Z1981 7),(R Z5549 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6500,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4154 u20 20) u84 84),(R Z7532 u99 99),(R (R Z4154 u20 20) u84 84),(R (R Z4154 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4203,(R (R Z7674 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z1049,(R Z5054 u120 120),Z1049,Z1049⟩,⟨Z2056,(R Z5605 u120 120),Z2056,Z2056⟩,⟨(R u62 Z3191 62),(R Z6600 u55 55),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z290,(R Z4663 u120 120),(R (R (R Z7850 u44 44) u55 55) u108 108),Z290⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5141 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2368 62),(R Z5750 u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3470,Z6875,Z3470,Z3470⟩⟩,⟨⟨Z500,(R Z4842 u76 76),Z500,Z500⟩,⟨(R u1 Z1663 1),(R Z5260 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z5984,Z2598,Z2598⟩,⟨Z3735,(R (R Z7061 u74 74) u99 99),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4958 u91 91) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5476 u91 91),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6284,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7355 u28 28) u99 99),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4358 u91 91) u120 120),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1105,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z5666,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3302 126),(R (R Z6673 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4748 u76 76) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1469 u61 61),(R (R Z5159 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2434,(R Z5794 u109 109),Z2434,Z2434⟩,⟨Z3546,Z6919,Z3546,Z3546⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4870 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1735,Z5296,Z1735,Z1735⟩,⟨Z2646,Z6052,Z2646,Z2646⟩,⟨Z3782,(R (R (R Z7141 u44 44) u74 74) u108 108),Z3782,Z3782⟩⟩,⟨⟨Z798,Z4982,Z798,Z798⟩,⟨Z1928,(R Z5511 u93 93),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6360,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4038 u76 76) u120 120),Z7431,(R (R Z4038 u76 76) u120 120),(R (R Z4038 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4435,Z7789,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z5691,Z2189,Z2189⟩,⟨Z3353,(R Z6733 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1566 63),(R (R Z5178 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2484,(R Z5826 u109 109),Z2484,Z2484⟩,⟨Z3616,Z6957,Z3616,Z3616⟩⟩,⟨⟨Z653,(R (R (R Z4906 u20 20) u84 84) u91 91),Z653,Z653⟩,⟨Z1759,(R (R Z5426 u91 91) u93 93),Z1759,Z1759⟩,⟨Z2680,(R Z6136 u74 74),Z2680,Z2680⟩,⟨Z3833,Z7191,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),Z5002,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,(R (R Z5529 u93 93) u120 120),Z1962,Z1962⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6456 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7482 u55 55),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4554,Z7815,(R (R Z192 u76 76) u84 84)⟩,⟨Z1186,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1186,Z1186⟩,⟨Z2308,Z5723,Z2308,Z2308⟩,⟨Z3413,(R Z6839 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4815 u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1637,(R Z5226 u93 93),Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R (R Z5869 u117 117) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,(R Z7008 u55 55),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z710 7),Z4924,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,(R Z5448 u91 91),Z1822,Z1822⟩,⟨(R Z2744 u61 61),(R (R Z6217 u44 44) u108 108),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3875,(R (R Z7283 u44 44) u108 108),Z3875,Z3875⟩⟩,⟨⟨Z909,Z5027,Z909,Z909⟩,⟨(R u7 Z1992 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),Z6516,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R Z7557 u44 44) u108 108),(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4223 u109 109),(R Z7688 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5061 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2077 u120 120),(R (R Z5629 u109 109) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3195 126),Z6620,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z295,(R Z4722 u120 120),Z295,Z295⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R Z5145 u20 20) u84 84) u120 120),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2391 126),Z5759,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,(R (R (R Z6880 u44 44) u55 55) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z518,(R Z4847 u76 76),Z518,Z518⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u122 122),(R Z6004 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3752,(R Z7073 u74 74),Z3752,Z3752⟩⟩,⟨⟨Z770,(R Z4964 u91 91),Z770,Z770⟩,⟨Z1885,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1885,Z1885⟩,⟨(R (R Z2876 u120 120) u127 127),Z6304,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z3983 u76 76),Z7372,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4372 u93 93),(R (R (R (R Z7750 u28 28) u44 44) u99 99) u108 108),(R u1 Z40 1)⟩,⟨Z1114,(R (R (R Z5093 u20 20) u84 84) u91 91),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z5672 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R (R Z6692 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1473 u61 61),(R (R Z5163 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5804 u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3575,Z6926,Z3575,Z3575⟩⟩,⟨⟨Z618,(R (R (R Z4880 u76 76) u109 109) u120 120),Z618,Z618⟩,⟨Z1743,(R Z5303 u117 117),Z1743,Z1743⟩,⟨(R Z2663 u99 99),(R Z6076 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3803,(R (R (R (R Z7154 u44 44) u74 74) u99 99) u108 108),Z3803,Z3803⟩⟩,⟨⟨(R Z806 u76 76),Z4986,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1937,(R Z5515 u93 93),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z6400 u55 55),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7442,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4459 u120 120),(R Z7796 u55 55),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2210 u44 44),(R Z5699 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3372,Z6764,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),(R Z4773 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2495,(R Z5839 u117 117),Z2495,Z2495⟩,⟨Z3620,(R (R Z6978 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z664,(R (R Z4910 u20 20) u84 84),Z664,Z664⟩,⟨Z1763,(R Z5432 u91 91),Z1763,Z1763⟩,⟨Z2700,(R (R (R Z6156 u44 44) u74 74) u108 108),Z2700,Z2700⟩,⟨Z3854,(R (R Z7244 u44 44) u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z854 65),(R Z5008 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1969,(R (R Z5534 u93 93) u109 109),Z1969,Z1969⟩,⟨Z3018,Z6472,Z3018,Z3018⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7488 u55 55),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4595,(R (R (R Z7827 u44 44) u99 99) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u20 20),(R (R Z5128 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2319 u61 61),(R (R Z5729 u109 109) u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3424,Z6857,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1641,(R Z5233 u93 93),Z1641,Z1641⟩,⟨(R u121 Z2548 121),Z5894,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R Z7026 u55 55),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z719 7),Z4928,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1830,(R (R Z5456 u91 91) u109 109),Z1830,Z1830⟩,⟨(R u62 Z2780 62),Z6236,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3879,(R (R (R Z7289 u44 44) u55 55) u108 108),Z3879,Z3879⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5033 u109 109) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5570 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6533 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨(R (R Z4170 u20 20) u84 84),(R Z7604 u55 55),(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4180 u20 20) u84 84) u120 120),Z7634,(R u1 Z6 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5039 u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2041,Z5587,Z2041,Z2041⟩,⟨Z3115,(R Z6576 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z247,(R Z4623 u109 109),(R Z7841 u55 55),Z247⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5133 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),(R Z5739 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R Z6864 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R Z436 u74 74),(R Z4832 u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1652,Z5247,Z1652,Z1652⟩,⟨Z2581,Z5956,Z2581,Z2581⟩,⟨Z3710,(R Z7035 u55 55),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z733 71),(R Z4934 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1856,(R Z5466 u91 91),Z1856,Z1856⟩,⟨(R u62 Z2789 62),(R Z6256 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3884,(R (R Z7303 u44 44) u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4319 u91 91),Z7702,(R u65 Z29 65)⟩,⟨Z1081,(R (R Z5066 u20 20) u84 84),Z1081,Z1081⟩,⟨(R Z2082 u120 120),Z5653,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3207 126),(R Z6644 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4739 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1433 90),(R (R Z5151 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2402,Z5768,Z2402,Z2402⟩,⟨Z3517,(R Z6892 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4861 u76 76),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R Z1706 u99 99),(R Z5281 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2613,Z6020,Z2613,Z2613⟩,⟨Z3760,(R Z7083 u74 74),Z3760,Z3760⟩⟩,⟨⟨Z777,(R (R Z4971 u93 93) u109 109),Z777,Z777⟩,⟨(R Z1920 u117 117),(R Z5492 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2900 u55 55) u64 64),Z6328,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,⟨(R Z4006 u76 76),(R (R (R Z7379 u44 44) u99 99) u108 108),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4392 u93 93) u109 109),(R (R Z7772 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R Z1124 u94 94),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2162 u44 44),(R Z5680 u109 109),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3333,(R Z6708 u55 55),Z3333,Z3333⟩⟩,⟨⟨Z334,(R (R (R Z4759 u20 20) u76 76) u84 84),Z334,Z334⟩,⟨(R u62 Z1516 62),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2458,(R Z5817 u109 109),Z2458,Z2458⟩,⟨Z3594,Z6937,Z3594,Z3594⟩⟩,⟨⟨Z626,(R (R Z4886 u76 76) u120 120),Z626,Z626⟩,⟨Z1752,(R (R Z5419 u91 91) u93 93),Z1752,Z1752⟩,⟨Z2668,Z6092,Z2668,Z2668⟩,⟨Z3823,(R (R (R Z7167 u44 44) u74 74) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z811,Z4992,Z811,Z811⟩,⟨Z1951,(R Z5521 u93 93),Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R Z6424 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4108 u117 117),(R (R Z7457 u44 44) u108 108),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨Z163,(R Z4523 u109 109),(R (R Z7804 u44 44) u108 108),Z163⟩,⟨(R u71 Z1169 71),(R (R Z5116 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2238 u108 108),(R Z5709 u109 109),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3380,Z6787,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4799 u76 76) u91 91) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5190 u20 20) u84 84) u120 120),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2504,(R Z5854 u120 120),Z2504,Z2504⟩,⟨Z3645,(R (R Z6988 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z693,(R (R Z4915 u20 20) u84 84),Z693,Z693⟩,⟨Z1787,(R Z5437 u91 91),Z1787,Z1787⟩,⟨(R (R Z2717 u84 84) u120 120),Z6184,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3862,(R Z7265 u99 99),Z3862,Z3862⟩⟩,⟨⟨(R Z887 u20 20),Z5015,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1975,(R Z5544 u93 93),Z1975,Z1975⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6492 u55 55),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R Z4146 u20 20) u84 84),Z7513,(R (R Z4146 u20 20) u84 84),(R (R Z4146 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4195 u91 91),Z7654,(R u1 Z17 1)⟩,⟨Z1044,Z5045,Z1044,Z1044⟩,⟨Z2048,(R Z5595 u120 120),Z2048,Z2048⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6588 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z270,(R Z4644 u109 109),(R (R (R Z7845 u44 44) u55 55) u108 108),Z270⟩,⟨Z1235,(R (R Z5138 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u62 Z2364 62),(R Z5744 u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3454,(R (R Z6870 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R Z464 u26 26),(R Z4838 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1656 u94 94),(R Z5255 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2589,Z5972,Z2589,Z2589⟩,⟨Z3719,(R Z7055 u74 74),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z742 71),(R Z4954 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5471 u91 91),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u126 Z2816 126),Z6272,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3939,(R (R Z7339 u44 44) u108 108),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4342 u91 91),(R (R Z7727 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z1093,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1093,Z1093⟩,⟨(R u57 Z2095 57),Z5661,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z6660 u44 44) u108 108),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4745 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1458,(R (R Z5155 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u63 Z2415 63),(R (R Z5783 u117 117) u120 120),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3527,Z6901,Z3527,Z3527⟩⟩,⟨⟨Z551,(R Z4866 u76 76),Z551,Z551⟩,⟨Z1726,(R (R Z5289 u109 109) u120 120),Z1726,Z1726⟩,⟨(R Z2635 u55 55),Z6040,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3776,(R (R Z7128 u28 28) u74 74),Z3776,Z3776⟩⟩,⟨⟨Z783,(R Z4977 u93 93),Z783,Z783⟩,⟨Z1924,(R Z5501 u91 91),Z1924,Z1924⟩,⟨(R u57 Z2936 57),(R Z6348 u55 55),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4028 u76 76),(R (R Z7393 u44 44) u108 108),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4411 u93 93) u120 120),(R (R Z7781 u55 55) u99 99),(R u65 Z68 65)⟩,⟨Z1129,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1129,Z1129⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R Z5685 u109 109),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨Z3341,Z6716,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1557 63),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2478 u64 64),(R Z5821 u109 109),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,(R (R Z6942 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4898 u76 76) u117 117) u120 120),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1756,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1756,Z1756⟩,⟨Z2674,(R Z6116 u74 74),Z2674,Z2674⟩,⟨Z3829,Z7173,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z840 65),(R Z4998 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z5525 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z6440,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4123 u20 20) u84 84),(R (R (R Z7470 u44 44) u99 99) u108 108),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4540 u117 117),Z7810,(R Z189 u76 76)⟩,⟨(R u71 Z1175 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2297,Z5715,Z2297,Z2297⟩,⟨Z3386,(R (R Z6814 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4811 u76 76) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5222 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5860 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,Z7003,Z3658,Z3658⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4919 u20 20) u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1818,(R Z5443 u91 91),Z1818,Z1818⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6208 u99 99),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3868,(R (R (R Z7274 u44 44) u99 99) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u90 Z899 90),Z5022,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1984 7),(R (R Z5551 u93 93) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6504,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4157 u20 20) u84 84) u109 109),(R (R Z7535 u44 44) u108 108),(R (R (R Z4157 u20 20) u84 84) u109 109),(R (R (R Z4157 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4208,(R (R Z7678 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2061,(R Z5617 u109 109),Z2061,Z2061⟩,⟨(R u62 Z3192 62),(R Z6604 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z291,(R Z4683 u120 120),(R (R (R Z7851 u44 44) u55 55) u108 108),Z291⟩,⟨(R u90 Z1316 90),(R (R Z5142 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u126 Z2386 126),Z5754,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,Z6876,Z3471,Z3471⟩⟩,⟨⟨Z503,(R Z4843 u76 76),Z503,Z503⟩,⟨(R u1 Z1666 1),Z5262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,Z5988,Z2599,Z2599⟩,⟨Z3737,(R (R (R Z7064 u44 44) u74 74) u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z749 71),(R Z4960 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5478 u91 91) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6288,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4359 u91 91) u120 120),(R Z7738 u28 28),(R u1 Z37 1)⟩,⟨Z1108,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5668 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3303 126),Z6680,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4749 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1470 u61 61),(R (R Z5160 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5796,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩,⟨⟨Z599,(R (R Z4872 u76 76) u117 117),Z599,Z599⟩,⟨Z1739,(R Z5299 u117 117),Z1739,Z1739⟩,⟨(R Z2660 u99 99),Z6056,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3784,(R Z7147 u74 74),Z3784,Z3784⟩⟩,⟨⟨Z800,(R Z4983 u109 109),Z800,Z800⟩,⟨Z1929,(R Z5512 u93 93),Z1929,Z1929⟩,⟨(R u57 Z2941 57),Z6368,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4044 u76 76),(R Z7437 u99 99),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4439 u109 109),(R (R Z7791 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,Z5693,Z2200,Z2200⟩,⟨Z3355,(R (R (R Z6744 u44 44) u74 74) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4770 u76 76) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 Z1568 63),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2488,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2488,Z2488⟩,⟨Z3617,Z6973,Z3617,Z3617⟩⟩,⟨⟨Z654,(R (R (R Z4907 u20 20) u84 84) u93 93),Z654,Z654⟩,⟨Z1760,(R (R (R Z5427 u91 91) u93 93) u117 117),Z1760,Z1760⟩,⟨Z2683,(R (R Z6144 u74 74) u99 99),Z2683,Z2683⟩,⟨Z3835,(R Z7195 u99 99),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z849 65),(R Z5004 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z5530 u93 93),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6460,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R Z7483 u44 44) u108 108),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4578 u120 120),(R (R (R Z7819 u44 44) u99 99) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1197,Z1197⟩,⟨Z2310,(R Z5725 u109 109),Z2310,Z2310⟩,⟨Z3415,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1638,(R (R Z5227 u93 93) u109 109),Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z5874,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,(R (R Z7012 u44 44) u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z713 7),Z4925,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1824,(R (R Z5451 u91 91) u120 120),Z1824,Z1824⟩,⟨Z2772,(R (R Z6220 u44 44) u108 108),Z2772,Z2772⟩,⟨Z3876,Z7285,Z3876,Z3876⟩⟩,⟨⟨(R u90 Z910 90),(R Z5029 u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1995 7),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),(R (R Z6520 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R Z4162 u20 20) u84 84),(R (R Z7562 u44 44) u108 108),(R (R Z4162 u20 20) u84 84),(R (R Z4162 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4227,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z5062 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2078,Z5632,Z2078,Z2078⟩,⟨(R u126 Z3197 126),(R Z6628 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z296,(R (R (R Z4733 u20 20) u76 76) u84 84),Z296,Z296⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5146 u20 20) u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2393 126),(R Z5761 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,Z6881,Z3498,Z3498⟩⟩,⟨⟨Z519,(R Z4852 u76 76),Z519,Z519⟩,⟨(R u65 Z1694 65),(R Z5273 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u122 122),Z6008,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3754,(R (R Z7075 u74 74) u99 99),Z3754,Z3754⟩⟩,⟨⟨Z771,(R Z4966 u93 93),Z771,Z771⟩,⟨Z1888,(R (R (R Z5485 u91 91) u109 109) u120 120),Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),Z6308,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z3992 u76 76) u91 91),(R (R Z7373 u44 44) u108 108),(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4376 u93 93),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1115,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),Z1115,Z1115⟩,⟨(R Z2131 u109 109),Z5673,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3319,(R (R Z6693 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1504 62),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2452 u127 127),Z5805,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3579,(R (R Z6928 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z620,(R (R Z4881 u76 76) u109 109),Z620,Z620⟩,⟨Z1744,(R Z5304 u120 120),Z1744,Z1744⟩,⟨(R Z2664 u99 99),Z6080,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3805,(R (R Z7156 u74 74) u99 99),Z3805,Z3805⟩⟩,⟨⟨(R Z807 u76 76),(R Z4987 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1945,(R Z5516 u93 93),Z1945,Z1945⟩,⟨(R (R u57 Z2948 57) u61 61),Z6404,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4069,(R Z7443 u55 55),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4472,(R Z7798 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2212 u44 44),Z5700,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,Z6771,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z362 71),(R Z4777 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z5184 u20 20) u84 84) u120 120),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2500,(R Z5840 u120 120),Z2500,Z2500⟩,⟨Z3632,Z6979,Z3632,Z3632⟩⟩,⟨⟨Z669,(R (R Z4911 u20 20) u84 84),Z669,Z669⟩,⟨Z1764,(R Z5433 u91 91),Z1764,Z1764⟩,⟨Z2706,(R Z6160 u74 74),Z2706,Z2706⟩,⟨Z3858,Z7246,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z856 65),(R Z5009 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1971,(R (R Z5538 u93 93) u117 117),Z1971,Z1971⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6476,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R (R Z4138 u20 20) u84 84),Z7503,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4598,(R (R (R Z7828 u44 44) u99 99) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R (R Z5129 u20 20) u84 84),Z1210,Z1210⟩,⟨(R Z2320 u61 61),(R Z5730 u109 109),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3425,Z6858,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4824 u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1642,Z5236,Z1642,Z1642⟩,⟨(R Z2556 u117 117),Z5918,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R (R Z7027 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z720 7),Z4930,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,(R Z5457 u91 91),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z6240,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3880,Z7294,Z3880,Z3880⟩⟩,⟨⟨Z943,(R Z5034 u109 109),Z943,Z943⟩,⟨(R u71 Z2018 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6536 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R (R Z7614 u44 44) u99 99) u108 108),(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4182 u20 20) u84 84),(R (R Z7639 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z1023,Z5040,Z1023,Z1023⟩,⟨Z2042,Z5588,Z2042,Z2042⟩,⟨(R (R Z3118 u108 108) u122 122),Z6577,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z267,(R (R Z4635 u109 109) u117 117),(R Z7842 u55 55),Z267⟩,⟨(R Z1232 u120 120),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2358 62),(R Z5740 u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,(R (R (R Z6865 u44 44) u99 99) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z453,(R Z4833 u76 76),Z453,Z453⟩,⟨(R Z1653 u94 94),Z5248,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2582,(R Z5960 u74 74),Z2582,Z2582⟩,⟨Z3712,(R Z7037 u74 74),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z736 71),Z4935,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1857,(R Z5467 u91 91),Z1857,Z1857⟩,⟨(R u62 Z2790 62),Z6260,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3885,Z7320,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4324 u91 91),(R (R Z7708 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5067 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5655 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6648 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4740 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5152 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u63 Z2404 63),(R Z5770 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3519,(R (R Z6894 u74 74) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4862 u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨Z2623,Z6024,Z2623,Z2623⟩,⟨Z3762,(R Z7084 u74 74),Z3762,Z3762⟩⟩,⟨⟨Z779,(R Z4973 u93 93),Z779,Z779⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5494 u91 91),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2902 u55 55) u64 64),Z6332,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩,⟨(R Z4010 u76 76),(R (R Z7384 u44 44) u108 108),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4393 u93 93),Z7774,(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2167,(R Z5681 u109 109),Z2167,Z2167⟩,⟨Z3335,(R Z6712 u55 55),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1520 62),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2463,(R Z5818 u109 109),Z2463,Z2463⟩,⟨Z3595,(R Z6939 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4890 u76 76) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1753,(R (R Z5420 u91 91) u93 93),Z1753,Z1753⟩,⟨Z2669,(R Z6100 u55 55),Z2669,Z2669⟩,⟨Z3826,(R (R (R Z7168 u44 44) u74 74) u108 108),Z3826,Z3826⟩⟩,⟨⟨(R u1 Z814 1),(R Z4994 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1953,(R Z5522 u93 93),Z1953,Z1953⟩,⟨(R u121 Z2958 121),Z6428,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4116,(R (R Z7464 u44 44) u108 108),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4524 u109 109),Z7806,(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),(R (R Z5117 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5710,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3382,(R (R Z6789 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4800 u76 76) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1606,(R Z5210 u91 91),Z1606,Z1606⟩,⟨(R Z2505 u108 108),Z5855,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3647,Z6990,Z3647,Z3647⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4916 u20 20) u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1788,(R Z5438 u91 91),Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),Z6188,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3863,(R (R Z7268 u44 44) u108 108),Z3863,Z3863⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5017 u117 117),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1976,(R (R Z5547 u93 93) u117 117),Z1976,Z1976⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6493 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4150 u20 20) u84 84),(R (R Z7518 u44 44) u108 108),(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4197 u93 93),Z7657,(R u1 Z18 1)⟩,⟨Z1046,(R (R Z5051 u117 117) u120 120),Z1046,Z1046⟩,⟨Z2052,(R Z5600 u109 109),Z2052,Z2052⟩,⟨(R (R Z3123 u108 108) u122 122),Z6592,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z287,(R Z4659 u117 117),Z7846,Z287⟩,⟨(R u57 Z1248 57),(R (R Z5139 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2365 62),(R (R Z5747 u117 117) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3456,Z6872,Z3456,Z3456⟩⟩,⟨⟨(R Z466 u26 26),(R Z4839 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1658 u94 94),Z5256,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2590,Z5976,Z2590,Z2590⟩,⟨Z3722,(R Z7056 u74 74),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z745 71),(R Z4955 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5473 u91 91) u109 109),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u126 Z2818 126),Z6276,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3974 u76 76),Z7344,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4343 u91 91),(R (R Z7728 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1100,(R (R Z5071 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u57 Z2099 57),(R Z5664 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6664,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4746 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1461,Z1461⟩,⟨(R u63 Z2417 63),(R Z5786 u120 120),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3531,Z6905,Z3531,Z3531⟩⟩,⟨⟨Z557,(R (R Z4868 u76 76) u109 109),Z557,Z557⟩,⟨Z1729,(R Z5294 u117 117),Z1729,Z1729⟩,⟨Z2640,Z6044,Z2640,Z2640⟩,⟨Z3778,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z3778,Z3778⟩⟩,⟨⟨Z784,Z4979,Z784,Z784⟩,⟨Z1925,(R Z5509 u93 93),Z1925,Z1925⟩,⟨(R u57 Z2937 57),Z6352,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R Z4030 u76 76),(R Z7397 u55 55),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4416 u93 93),(R Z7786 u55 55),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u74 74) u122 122),Z5687,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3351,(R (R Z6727 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u63 Z1560 63),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5823 u109 109),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3614,Z6950,Z3614,Z3614⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4901 u76 76) u120 120),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1757,(R (R Z5424 u91 91) u93 93),Z1757,Z1757⟩,⟨Z2677,(R Z6120 u74 74),Z2677,Z2677⟩,⟨Z3830,Z7176,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z843 65),(R Z4999 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1960,(R Z5526 u93 93),Z1960,Z1960⟩,⟨(R u121 Z2962 121),(R Z6448 u55 55),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7471 u99 99),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4542 u120 120),(R (R Z7812 u44 44) u108 108),(R Z190 u84 84)⟩,⟨Z1177,(R (R Z5121 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2299,Z5718,Z2299,Z2299⟩,⟨Z3388,(R (R Z6825 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z387,(R (R Z4813 u76 76) u93 93),Z387,Z387⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5223 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),(R (R Z5863 u117 117) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R (R Z7005 u44 44) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4922 u91 91),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1819,(R Z5444 u91 91),Z1819,Z1819⟩,⟨(R (R Z2741 u55 55) u61 61),Z6212,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3873,(R Z7275 u99 99),Z3873,Z3873⟩⟩,⟨⟨(R u90 Z907 90),(R Z5025 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1986 7),(R Z5557 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R Z6508 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R (R Z4158 u20 20) u84 84) u109 109),Z7537,(R (R (R Z4158 u20 20) u84 84) u109 109),(R (R (R Z4158 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4214,(R (R Z7683 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5059 u20 20) u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2067,(R Z5625 u109 109),Z2067,Z2067⟩,⟨(R u62 Z3193 62),Z6612,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z293,(R (R Z4711 u117 117) u120 120),(R Z7852 u55 55),Z293⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5143 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2388 126),Z5755,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R (R Z6878 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z514,(R (R Z4845 u76 76) u117 117),Z514,Z514⟩,⟨(R u1 Z1668 1),(R Z5264 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2602,(R Z5992 u28 28),Z2602,Z2602⟩,⟨Z3738,(R Z7069 u74 74),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4962 u91 91) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z5479 u91 91),Z1871,Z1871⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6292 u55 55),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),Z7364,(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4369 u93 93),(R Z7739 u28 28),(R u1 Z38 1)⟩,⟨Z1109,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R Z5669 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3306 126),Z6684,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1471 u61 61),(R (R (R Z5161 u20 20) u84 84) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2449 u109 109),(R Z5799 u120 120),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3572,Z6923,Z3572,Z3572⟩⟩,⟨⟨Z609,(R Z4874 u76 76),Z609,Z609⟩,⟨Z1740,(R Z5300 u120 120),Z1740,Z1740⟩,⟨Z2661,Z6060,Z2661,Z2661⟩,⟨Z3789,(R (R (R Z7148 u44 44) u74 74) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z804,Z4984,Z804,Z804⟩,⟨Z1931,(R (R Z5513 u93 93) u109 109),Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4050 u20 20) u84 84),(R (R Z7440 u44 44) u108 108),(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4443,(R (R Z7792 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2206,(R Z5695 u120 120),Z2206,Z2206⟩,⟨Z3357,(R Z6746 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z343 7),(R Z4771 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u63 Z1571 63),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2489,(R (R Z5833 u109 109) u117 117),Z2489,Z2489⟩,⟨Z3618,(R Z6975 u99 99),Z3618,Z3618⟩⟩,⟨⟨Z657,(R (R Z4908 u20 20) u84 84),Z657,Z657⟩,⟨Z1761,(R (R Z5429 u91 91) u93 93),Z1761,Z1761⟩,⟨Z2694,(R Z6148 u74 74),Z2694,Z2694⟩,⟨Z3837,(R (R Z7198 u44 44) u108 108),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z851 65),Z5005,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,(R Z5532 u93 93),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6464,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R Z7484 u44 44) u108 108),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4590 u109 109),(R (R (R Z7823 u44 44) u99 99) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1198,(R (R Z5125 u20 20) u84 84),Z1198,Z1198⟩,⟨(R Z2316 u61 61),(R Z5727 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3417,(R (R Z6852 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4819 u76 76) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1639,(R Z5228 u93 93),Z1639,Z1639⟩,⟨(R u121 Z2542 121),Z5878,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R (R (R Z7018 u44 44) u99 99) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z714 7),Z4926,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,(R Z5452 u91 91),Z1825,Z1825⟩,⟨(R u62 Z2774 62),Z6224,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3877,(R (R Z7287 u44 44) u108 108),Z3877,Z3877⟩⟩,⟨⟨(R Z913 u84 84),(R Z5030 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6524,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,⟨(R (R Z4166 u20 20) u84 84),(R (R (R Z7563 u44 44) u55 55) u108 108),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4230,(R Z7695 u28 28),(R u65 Z26 65)⟩,⟨Z1077,(R (R Z5063 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z2079 u120 120),Z5633,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6632 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z297,(R Z4734 u76 76),Z297,Z297⟩,⟨Z1358,(R (R Z5148 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u126 Z2394 126),(R (R Z5764 u109 109) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,(R Z6883 u55 55),Z3500,Z3500⟩⟩,⟨⟨Z532,(R (R Z4855 u76 76) u117 117),Z532,Z532⟩,⟨(R u65 Z1695 65),(R Z5274 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u122 122),Z6012,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3756,(R Z7076 u74 74),Z3756,Z3756⟩⟩,⟨⟨Z773,(R Z4967 u93 93),Z773,Z773⟩,⟨Z1893,(R (R Z5486 u91 91) u109 109),Z1893,Z1893⟩,⟨Z2891,(R Z6312 u28 28),Z2891,Z2891⟩,⟨(R (R Z3995 u76 76) u93 93),Z7375,(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4377 u93 93),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1118,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1118,Z1118⟩,⟨Z2136,Z5674,Z2136,Z2136⟩,⟨Z3322,(R (R Z6696 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1509 62),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5809,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3589,(R Z6931 u55 55),Z3589,Z3589⟩⟩,⟨⟨Z621,(R Z4883 u76 76),Z621,Z621⟩,⟨Z1746,(R (R Z5307 u117 117) u120 120),Z1746,Z1746⟩,⟨(R Z2665 u99 99),Z6084,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3806,(R (R (R Z7159 u44 44) u74 74) u108 108),Z3806,Z3806⟩⟩,⟨⟨Z808,(R Z4988 u120 120),Z808,Z808⟩,⟨Z1948,(R (R Z5517 u93 93) u117 117),Z1948,Z1948⟩,⟨(R u121 Z2954 121),Z6408,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4076,(R Z7444 u28 28),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4484 u109 109),(R (R (R Z7799 u44 44) u99 99) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2228,(R (R Z5702 u117 117) u120 120),Z2228,Z2228⟩,⟨Z3375,Z6774,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4780 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R Z5185 u20 20) u84 84),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R Z2501 u108 108),Z5841,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3633,Z6980,Z3633,Z3633⟩⟩,⟨⟨Z675,(R (R Z4912 u20 20) u84 84),Z675,Z675⟩,⟨Z1770,(R Z5434 u91 91),Z1770,Z1770⟩,⟨(R Z2713 u120 120),(R (R Z6168 u55 55) u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3859,(R Z7248 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z859,Z5010,Z859,Z859⟩,⟨Z1972,(R (R Z5539 u93 93) u120 120),Z1972,Z1972⟩,⟨(R u57 Z3020 57),(R (R Z6480 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7505 u99 99),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4608 u117 117),(R (R Z7832 u55 55) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1222,Z1222⟩,⟨Z2348,(R Z5734 u117 117),Z2348,Z2348⟩,⟨Z3427,(R (R Z6859 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z428 65),(R Z4826 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1649,Z5240,Z1649,Z1649⟩,⟨Z2560,(R Z5926 u99 99),Z2560,Z2560⟩,⟨Z3691,(R (R Z7031 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z722 7),Z4931,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,(R Z5458 u91 91),Z1834,Z1834⟩,⟨(R u62 Z2783 62),Z6244,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3881,Z7295,Z3881,Z3881⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5036,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),(R (R Z5574 u93 93) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6552 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7623 u44 44) u108 108),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30708 ok30708)
