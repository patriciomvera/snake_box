import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26712 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008906381418037302) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 1116998268757950528) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 1044957168468295688) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1693419988264583256) (lf 7305766433879904206896) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 106507) (lf 1117019160754192486) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 1130485979774369812) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13893198023) (lf 7305604288900155785236) (lf 13893198023) (lf 13893198023)) (lf 3326229)) (node (node (lf 1812127763) (lf 9150503889449974857772) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 1130500274902138922) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843297) (lf 1071965573032230934) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 711654513434574986) (lf 136354475212896) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144299327646) (lf 6493929528659879837704) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 136904835916005) (lf 828753601907441700) (lf 136904835916005) (lf 136904835916005)) (lf 3539327))) (node (node (node (lf 1597573) (lf 900825487650652224) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 125351037190230) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899512329) (lf 8559955859918876213260) (lf 4899512329) (lf 4899512329)) (node (lf 2105595) (lf 122058542874686) (lf 2105595) (lf 2105595))) (node (node (lf 112710479093893) (lf 7379517370382741323804) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 138001058545686) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564352197) (lf 882806691967041556) (lf 14564352197) (lf 14564352197)) (lf 3277089)) (node (node (lf 10537312403) (lf 125356540198966) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 138001998348358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 828753601236353050) (lf 15504007363) (lf 15504007363)) (lf 3539291)) (node (node (lf 88521223348365) (lf 7379562420672666271798) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695665) (lf 999887087333539848) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906480301) (lf 891813892295540772) (lf 15906480301) (lf 15906480301)) (lf 819749699509993516))) (node (node (node (lf 4630585349) (lf 1117002667811340360) (lf 4630585349) (lf 4630585349)) (node (lf 7046750245) (lf 1130484879457419272) (lf 7046750245) (lf 7046750245)) (node (lf 8560262138234951729288) (lf 999887087601975308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 3162371) (lf 130856380727384) (lf 3162371) (lf 3162371))) (node (node (lf 1433745) (lf 1116978477548650524) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1130522264061280282) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882121) (lf 828750302432985110) (lf 66526426882121) (lf 66526426882121)) (lf 3506477)) (node (node (lf 12416376981) (lf 126456722931776) (lf 12416376981) (lf 12416376981)) (node (lf 103916399583387) (lf 138004682817606) (lf 103916399583387) (lf 103916399583387)) (node (lf 13208400238713586335814) (lf 1071965573300666394) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3539307)) (node (node (lf 12819112095) (lf 918834386655871030) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1071947979906400264) (lf 14161600707) (lf 14161600707)) (node (lf 679987) (lf 999895885439959078) (lf 679987) (lf 679987)) (lf 12483387450))) (node (node (node (lf 13221798021) (lf 126453166162010) (lf 13221798021) (lf 13221798021)) (node (lf 96218878664867) (lf 1130531058946473992) (lf 96218878664867) (lf 96218878664867)) (node (lf 5167996941) (lf 891813890684928012) (lf 5167996941) (lf 5167996941)) (node (lf 3178765) (lf 999917877686108228) (lf 3178765) (lf 3178765))) (node (node (lf 139277) (lf 819749695953223724) (lf 139277) (lf 139277)) (node (lf 106114751766673) (lf 1130500274499485732) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558296054712647706) (lf 7305703369191469744150) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 3473729)) (node (node (lf 972865490509791368) (lf 13691076684) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564735) (lf 1071933686255026184) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 972878685319921696) (lf 1908841) (lf 1908841)) (lf 3539321)) (node (node (lf 10805829789) (lf 9150449853951027707962) (lf 10805829789) (lf 10805829789)) (node (lf 15369576645) (lf 130854232850440) (lf 15369576645) (lf 15369576645)) (node (lf 991351) (lf 999917875672842278) (lf 991351) (lf 991351)) (lf 15436177510)))) (node (node (node (node (lf 155655) (lf 864793387331960843) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 1117002666804428872) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 5903624713299868942348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905775456441) (lf 7305793455477668479024) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1155211) (lf 94568469331996) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 1130494775867523092) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 7969714097152671875092) (lf 16040714439) (lf 16040714439)) (lf 3277079)) (node (node (lf 14161191059) (lf 1026915279752085548) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 1130514568553513002) (lf 65424633159703) (lf 65424633159703)) (node (lf 141302345490593) (lf 1071984264730181654) (lf 141302345490593) (lf 141302345490593)) (lf 3342673)) (node (node (lf 1286173) (lf 15435907174) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7305586267904576503816) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425608) (lf 8560036937906308562980) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 819740903416971292))) (node (node (node (lf 1597575) (lf 1008911876090232843) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 136347495776342) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 7231799293808627335180) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105533) (lf 909834889216999492) (lf 2105533) (lf 2105533))) (node (node (lf 7527046280383705464964) (lf 8412535038512355262492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 138003608682518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14497235092) (lf 7305793440084505690132) (lf 14497235092) (lf 14497235092)) (lf 3309863)) (node (node (lf 10537312389) (lf 105565599039546) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 16846274744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13134604255219359170596) (lf 7010528444612839030810) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3391845)) (node (node (lf 846764701413228684) (lf 8265006136212335362102) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595480224) (lf 828752500516749320) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407076245678) (lf 130854233079844) (lf 131407076245678) (lf 131407076245678)) (lf 94563771711499))) (node (node (node (lf 2483200005) (lf 1026932874555457612) (lf 2483200005) (lf 2483200005)) (node (lf 3288637449) (lf 1130491476527284232) (lf 3288637449) (lf 3288637449)) (node (lf 58829979623499) (lf 999889286625263628) (lf 58829979623499) (lf 58829979623499)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 105564659515436) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 138004682457114) (lf 16040452267) (lf 16040452267)) (node (lf 1549304248956297288) (lf 6125057705276382412822) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3391803)) (node (node (lf 12416376969) (lf 13422477384) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029098) (lf 138003609223256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407277777095) (lf 7305649331493499338784) (lf 131407277777095) (lf 131407277777095)) (lf 3441009)) (node (node (lf 14966579355) (lf 1116992771199778870) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 7231916385199915925512) (lf 1613893) (lf 1613893)) (node (lf 2023635) (lf 882806693175001126) (lf 2023635) (lf 2023635)) (lf 13422362635))) (node (node (node (lf 319495) (lf 1026943869403299936) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 1130488178260787212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249052438445024641036) (lf 1044936278015803404) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 3293453) (lf 999917877820325958) (lf 3293453) (lf 3293453))) (node (node (lf 3288604689) (lf 864785692227010604) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 138003608797220) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321755) (lf 855785094336987158) (lf 6510321755) (lf 6510321755)) (lf 3195205)) (node (node (lf 972878685320413320) (lf 15301640278) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362592311) (lf 6493920521460625080328) (lf 4362592311) (lf 4362592311)) (node (lf 8121032807) (lf 999903581618815008) (lf 8121032807) (lf 8121032807)) (lf 3391869)) (node (node (lf 12953329821) (lf 8265042170506912530496) (lf 12953329821) (lf 12953329821)) (node (lf 125907840311429) (lf 1071961174046130184) (lf 125907840311429) (lf 125907840311429)) (node (lf 974951) (lf 122058140106794) (lf 974951) (lf 974951)) (lf 16644137080)))) (node (node (node (node (lf 286739) (lf 102260621656075) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1026932871938097228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 6493920523659648335884) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835801273) (lf 999917876343930928) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1155085) (lf 112160655638556) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 138003608666132) (lf 103915460059277) (lf 103915460059277)) (node (lf 630857) (lf 7305649324896429572116) (lf 630857) (lf 630857)) (lf 3195163)) (node (node (lf 14161240211) (lf 1116987273641803820) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 1130512369932877872) (lf 105015777091735) (lf 105015777091735)) (node (lf 140752589668512) (lf 7305631313796454940698) (lf 140752589668512) (lf 140752589668512)) (lf 3227993)) (node (node (lf 18143888187405) (lf 7527109351664846848054) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 6051225685288554807304) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136355080077512) (lf 7010555471708161441828) (lf 136355080077512) (lf 136355080077512)) (lf 1008892087498440732))) (node (node (node (lf 1335443) (lf 105560230330379) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1035953265466703962) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125705) (lf 828747003226963980) (lf 119310502125705) (lf 119310502125705)) (node (lf 25636552766) (lf 972886383511928902) (lf 25636552766) (lf 25636552766))) (node (node (lf 253963) (lf 837755299711893532) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 1130494776270176282) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587159) (lf 999907978860085268) (lf 48934106587159) (lf 48934106587159)) (lf 3195179)) (node (node (lf 10256777044238822162438) (lf 12483117114) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 1130522266477199422) (lf 16711688377) (lf 16711688377)) (node (lf 130307766132933) (lf 891813891624452122) (lf 130307766132933) (lf 130307766132933)) (lf 3359079)) (node (node (lf 2214846491) (lf 9150449851752004452406) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 8560027915313891016712) (lf 4765294659) (lf 4765294659)) (node (lf 860209) (lf 1071965573971755044) (lf 860209) (lf 860209)) (lf 1026915282369413164))) (node (node (node (lf 10000343173) (lf 9060434006) (lf 10000343173) (lf 10000343173)) (node (lf 1333122667527847972) (lf 1130500272620437512) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 927853687049044106) (lf 7453250294686092181516) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3449251) (lf 1071965575716585534) (lf 3449251) (lf 3449251))) (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 1130500274231050272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885001) (lf 828753600967917590) (lf 16711885001) (lf 16711885001)) (lf 3162431)) (node (node (lf 12416360585) (lf 126457259802696) (lf 12416360585) (lf 12416360585)) (node (lf 9224227823600260169882) (lf 138004683096168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805726941383) (lf 7305658338692754096160) (lf 135805726941383) (lf 135805726941383)) (lf 3391859)) (node (node (lf 8191210140627843104918) (lf 7379562422871689527354) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940559313576148996) (lf 8560081958509419560968) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056371) (lf 122058140074022) (lf 2056371) (lf 2056371)) (lf 704523))) (node (node (node (lf 1368199) (lf 123152416636939) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 1130496974353940492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713499443340) (lf 1071964472849498124) (lf 112713499443340) (lf 112713499443340)) (node (lf 3244303) (lf 1071984267951407174) (lf 3244303) (lf 3244303))) (node (node (lf 10805715085) (lf 9150449846254446313516) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 138001058676774) (lf 3959873587) (lf 3959873587)) (node (lf 6510321693) (lf 130854232965142) (lf 6510321693) (lf 6510321693)) (lf 3162439)) (node (node (lf 50031738724379) (lf 15033172058) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 7969660047360073564168) (lf 4228309023) (lf 4228309023)) (node (lf 7047274569) (lf 1071964474191675424) (lf 7047274569) (lf 7047274569)) (lf 3506557)) (node (node (lf 15100813457) (lf 8412634137495366893632) (lf 15100813457) (lf 15100813457)) (node (lf 47834058006599) (lf 7453376393276635529224) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798647) (lf 1071965574374408234) (lf 7986798647) (lf 7986798647)) (lf 864791188308672523)))) (node (node (node (node (lf 1106053) (lf 1035930178205564986) (lf 1106053) (lf 1106053)) (node (lf 6778298373) (lf 8412724216084984234060) (lf 6778298373) (lf 6778298373)) (node (lf 48933166964745) (lf 7305577262904345001996) (lf 48933166964745) (lf 48933166964745)) (node (lf 1121531562716496056) (lf 882809992917844030) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 95118293082253) (lf 10469851164) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 1130493676490096662) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 7305658332095684329492) (lf 1728595) (lf 1728595)) (lf 3522845)) (node (node (lf 1243008891726479364) (lf 112162400469046) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015642841239) (lf 1130531061630828592) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181492323) (lf 6493992588950267789338) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 88521223397525) (lf 8412553067204515938358) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744825) (lf 7305604282303086018568) (lf 141300197744825) (lf 141300197744825)) (node (lf 199018785882154) (lf 7969786163542802956324) (lf 199018785882154) (lf 199018785882154)) (lf 1116978477548142603))) (node (node (node (lf 1089541) (lf 109960223178824) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 9150621013826612281444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595131529) (lf 1071941383104970764) (lf 128106595131529) (lf 128106595131529)) (node (lf 17249018081) (lf 1044946176573243466) (lf 17249018081) (lf 17249018081))) (node (node (lf 81605370723245044590002182) (lf 8412580074508629049372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 138001058578458) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419557713788950) (lf 5903651740395191353366) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3375405)) (node (node (lf 12282224791) (lf 12885606464) (lf 12282224791) (lf 12282224791)) (node (lf 1414164371814629418) (lf 138004682801220) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1062975421309026468) (lf 999903581216161818) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391851)) (node (node (lf 4228112411) (lf 8265042165009354391606) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 7305658325498614562824) (lf 13624713411) (lf 13624713411)) (node (lf 974947) (lf 828759099599880230) (lf 974947) (lf 974947)) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 136347495612427) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1130512367248523272) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 999895883695128588) (lf 113263322349706) (lf 113263322349706)) (node (lf 3211529) (lf 130856783429694) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 136350985551916) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 138003608764448) (lf 4362477613) (lf 4362477613)) (node (lf 15101272265) (lf 1071950179869212694) (lf 15101272265) (lf 15101272265)) (lf 3350935)) (node (node (lf 14563942537) (lf 13690945612) (lf 14563942537) (lf 14563942537)) (node (lf 12953559213) (lf 6272523563778688778248) (lf 12953559213) (lf 12953559213)) (node (lf 8781695141208057757862) (lf 1071953479075233824) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408249)) (node (node (lf 10625756950164884652048) (lf 8265006138411358617658) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 891813890416492552) (lf 125907840311491) (lf 125907840311491)) (node (lf 1126035161941164210) (lf 999903582021468198) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 15033524320))) (node (node (node (lf 9731907717) (lf 125351439925259) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 1130511268005314572) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1071975467965939724) (lf 1695823) (lf 1695823)) (lf 3178773)) (node (node (lf 11879587985) (lf 9150485875051465343020) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1130514568285077542) (lf 12550824099) (lf 12550824099)) (node (lf 15034212510) (lf 7453367393773962166294) (lf 15034212510) (lf 15034212510)) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 16643981402) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 5903633718300100444168) (lf 105015911309487) (lf 105015911309487)) (node (lf 8121032777) (lf 1071975469308117024) (lf 8121032777) (lf 8121032777)) (lf 3408255)) (node (node (lf 2617548835) (lf 1008911876090413120) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1071965572092706824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781943) (lf 972878686393663536) (lf 16577781943) (lf 16577781943)) (lf 100064886964278))))) (node (node (node (node (node (lf 155653) (lf 1035927979182309430) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 8412724209487914467392) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 130856782987272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1693419988130267224) (lf 7453340386469849055280) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 221195) (lf 136348502524010) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 1130488178797658132) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 7969687075554907602964) (lf 14966972619) (lf 14966972619)) (lf 3162391)) (node (node (lf 10134659219) (lf 94564040491052) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 138001058709546) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321697) (lf 1071967772055519254) (lf 6510321697) (lf 6510321697)) (lf 3211601)) (node (node (lf 837756402579759242) (lf 126459138850916) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 864796144299262110) (lf 828744803935240200) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108608659657) (lf 7231871364596804927524) (lf 128108608659657) (lf 128108608659657)) (lf 123154362793995))) (node (node (node (lf 1138823) (lf 105562176667712) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 1026943867054456918) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047159881) (lf 1071938084570038284) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 1044939579503476798) (lf 2056429) (lf 2056429))) (node (node (lf 112711552966797) (lf 7527091322972686172188) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 1130507970141470742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14161584277) (lf 891813891221798932) (lf 14161584277) (lf 14161584277)) (lf 3162407)) (node (node (lf 10537312389) (lf 126456051843126) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 138002266783818) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 7305658335394219212826) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 103914654638221) (lf 7527136373262611120182) (lf 103914654638221) (lf 103914654638221)) (node (lf 7121298999747529801888) (lf 6125057697579801018376) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307430383788) (lf 972878685588357156) (lf 130307430383788) (lf 130307430383788)) (lf 837764092583575563))) (node (node (node (lf 1409392645) (lf 1117002668079775816) (lf 1409392645) (lf 1409392645)) (node (lf 3288653833) (lf 675614718748180488) (lf 3288653833) (lf 3288653833)) (node (lf 1044953874296258696) (lf 1071944681639903244) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 3187075) (lf 127558248497256) (lf 3187075) (lf 3187075))) (node (node (lf 1695889) (lf 8486511165991677591580) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 122056126406682) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 7010483406417541988374) (lf 66526963769417) (lf 66526963769417)) (lf 3522861)) (node (node (lf 10805764233) (lf 12885770304) (lf 10805764233) (lf 10805764233)) (node (lf 105015911276715) (lf 138003609108554) (lf 105015911276715) (lf 105015911276715)) (node (lf 13208400238713586335782) (lf 999917874867535898) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3285391)) (node (node (lf 14966595743) (lf 100061598629942) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 6494019600652427411464) (lf 15235342531) (lf 15235342531)) (node (lf 13651122103079349665842) (lf 8560081975002093977638) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 12885426187))) (node (node (node (lf 1105927) (lf 7114276875) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 138004682309640) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 909828289194442764) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195149) (lf 8560262135479863541828) (lf 3195149) (lf 3195149))) (node (node (lf 2214731785) (lf 8412535047308448284716) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 1130507971080994852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558296054712582170) (lf 999895884366217238) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3522881)) (node (node (lf 972878685320429716) (lf 136353133035596) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356244535) (lf 5903624711100845686792) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047274597) (lf 122058140024864) (lf 7047274597) (lf 7047274597)) (lf 3187075)) (node (node (lf 123705863954589) (lf 7527172407557188288576) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490495621) (lf 7305766411889671651336) (lf 13490495621) (lf 13490495621)) (node (lf 8121147495) (lf 1071975469710770214) (lf 8121147495) (lf 8121147495)) (lf 868363)))) (node (node (node (node (lf 155659) (lf 864793392365174842) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 8412724213885960978504) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 6051198665889813790732) (lf 1646665) (lf 1646665)) (node (lf 141303956185305) (lf 7969885249331675054128) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269899) (lf 8264916049926136627228) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 1130500273425743892) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 1071944682176774164) (lf 16040845519) (lf 16040845519)) (lf 3293463)) (node (node (lf 10403111059) (lf 94565114265644) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 138003608846378) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589668568) (lf 6272613645666841002010) (lf 140752589668568) (lf 140752589668568)) (lf 3359063)) (node (node (lf 18143888236565) (lf 136354877866086) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 7453160220494521352200) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093924) (lf 6494019616045590200356) (lf 136355080093924) (lf 136355080093924)) (lf 837755301926486044))) (node (node (node (lf 1204363) (lf 1026926277217255488) (lf 1204363) (lf 1204363)) (node (lf 6912663591) (lf 1026943867054456922) (lf 6912663591) (lf 6912663591)) (node (lf 128106595147973) (lf 7453160222693544607756) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941693) (lf 972885284000301124) (lf 1941693) (lf 1941693))) (node (node (lf 7527046286980976582794) (lf 7084387479601361141788) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 138004682424342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118761350267028) (lf 7969876226739257507860) (lf 118761350267028) (lf 118761350267028)) (lf 3457321)) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1130511271360757822) (lf 12953526455) (lf 12953526455)) (node (lf 107598678058756990325784612) (lf 999892586099720218) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424613)) (node (node (lf 846763051944411276) (lf 8412580088802280210486) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933327044768) (lf 7305649318299359805448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040706222) (lf 999903581887250468) (lf 16040706222) (lf 16040706222)) (lf 94567328858156))) (node (node (node (lf 4630683653) (lf 1035940073810214988) (lf 4630683653) (lf 4630683653)) (node (lf 7046832165) (lf 1130493675550572552) (lf 7046832165) (lf 7046832165)) (node (lf 58829979639883) (lf 1071946880663191564) (lf 58829979639883) (lf 58829979639883)) (node (lf 3285391) (lf 7969876249829001691198) (lf 3285391) (lf 3285391))) (node (node (lf 1302663) (lf 109962706092076) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 1130493677161185312) (lf 12819226791) (lf 12819226791)) (node (lf 15101272265) (lf 6493992586751244533782) (lf 15101272265) (lf 15101272265)) (lf 3440955)) (node (node (lf 14563860617) (lf 13422510152) (lf 14563860617) (lf 14563860617)) (node (lf 9224227824150620029082) (lf 138004682965080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407277777063) (lf 7453223284083444187168) (lf 131407277777063) (lf 131407277777063)) (lf 3457393)) (node (node (lf 12819095703) (lf 1008906378532306998) (lf 12819095703) (lf 12819095703)) (node (lf 42336097181763) (lf 7305703361494888349704) (lf 42336097181763) (lf 42336097181763)) (node (lf 2023603) (lf 891813892429758502) (lf 2023603) (lf 2023603)) (lf 13422911560))) (node (node (node (lf 581639) (lf 1026943869671735392) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 1130491476795719692) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 7453340366678639755276) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326221) (lf 8560262136579375169606) (lf 3326221) (lf 3326221))) (node (node (lf 270353) (lf 8265006130714777223212) (lf 270353) (lf 270353)) (node (lf 105564995960976) (lf 138004682539044) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869901) (lf 891813891356016662) (lf 6241869901) (lf 6241869901)) (lf 3227973)) (node (node (lf 1269787) (lf 15435874390) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 828743704423596040) (lf 4362592287) (lf 4362592287)) (node (lf 7047274569) (lf 7305793446681575456800) (lf 7047274569) (lf 7047274569)) (lf 3416479)) (node (node (lf 15100813469) (lf 8412616123096857378880) (lf 15100813469) (lf 15100813469)) (node (lf 15369543813) (lf 7305793433487435923464) (lf 15369543813) (lf 15369543813)) (node (lf 974935) (lf 1044936280029069354) (lf 974935) (lf 974935)) (lf 837769590141796363)))) (node (node (node (node (lf 548883) (lf 102263910252602) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 112157300277324) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 828743704692031500) (lf 5973286983) (lf 5973286983)) (node (lf 1153058410315186392) (lf 1071975470381858864) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 80999653353768227677749252) (lf 10469720092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 138004682407956) (lf 130303739125901) (lf 130303739125901)) (node (lf 794701) (lf 999889287162134548) (lf 794701) (lf 794701)) (lf 3244315)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1130514568956166192) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589619360) (lf 7969714100451206758426) (lf 140752589619360) (lf 140752589619360)) (lf 3277145)) (node (node (lf 51129505521685) (lf 837769592020877366) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926222913568) (lf 6125012661583527231496) (lf 175926222913568) (lf 175926222913568)) (node (lf 58830516477995) (lf 7231916400593078714404) (lf 58830516477995) (lf 58830516477995)) (lf 1026906486276390940))) (node (node (node (lf 1597587) (lf 1116998269764829248) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 136347495776346) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147913) (lf 7305604284502109274124) (lf 128106595147913) (lf 128106595147913)) (node (lf 25636552766) (lf 122059079745606) (lf 25636552766) (lf 25636552766))) (node (node (lf 385035) (lf 7379562406379015110684) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 765696606900404250) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 8560181044298291658772) (lf 48934106488855) (lf 48934106488855)) (lf 3244331)) (node (node (lf 10256777044239291965446) (lf 136351925076026) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136352328261814) (lf 138003609010238) (lf 136352328261814) (lf 136352328261814)) (node (lf 128108474179749) (lf 909828290133966874) (lf 128108474179749) (lf 128108474179749)) (lf 3424615)) (node (node (lf 2214846487) (lf 7527172402059630149686) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1071946880394756104) (lf 5033730115) (lf 5033730115)) (node (lf 24696913968) (lf 999917875538624548) (lf 24696913968) (lf 24696913968)) (lf 94567328989228))) (node (node (node (lf 11074084997) (lf 123154362794070) (lf 11074084997) (lf 11074084997)) (node (lf 1333122666856742920) (lf 138001058430984) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 927853687049044106) (lf 999892585160196108) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3482023) (lf 999917877283455038) (lf 3482023) (lf 3482023))) (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 138001058627616) (lf 1450033) (lf 1450033)) (node (lf 1777865) (lf 7305658333195195957270) (lf 1777865) (lf 1777865)) (lf 3244351)) (node (node (lf 14563844233) (lf 13422641224) (lf 14563844233) (lf 14563844233)) (node (lf 12953559227) (lf 5460866824533992112136) (lf 12953559227) (lf 12953559227)) (node (lf 131407143297191) (lf 7305676353091263610912) (lf 131407143297191) (lf 131407143297191)) (lf 3424627)) (node (node (lf 1318945) (lf 7527136375461634375738) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 1071953477464621064) (lf 13490495683) (lf 13490495683)) (node (lf 1859795) (lf 1044936279760633894) (lf 1859795) (lf 1859795)) (lf 737291))) (node (node (node (lf 1630343) (lf 1117015861950873696) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 1130500272888872972) (lf 1417261) (lf 1417261)) (node (lf 129756131049612) (lf 7969885229540465754124) (lf 129756131049612) (lf 129756131049612)) (node (lf 3260687) (lf 1044957173837004888) (lf 3260687) (lf 3260687))) (node (node (lf 11879456909) (lf 7527172396562072010796) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 1130507971215212582) (lf 12550856883) (lf 12550856883)) (node (lf 6241755165) (lf 7305766419586253045782) (lf 6241755165) (lf 6241755165)) (lf 3211591)) (node (node (lf 85231410240267290920763402) (lf 15301640282) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 999880490263674888) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121032805) (lf 7969885240535582031904) (lf 8121032805) (lf 8121032805)) (lf 3539325)) (node (node (lf 15101075617) (lf 8486421113790339317824) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 7969885227341442498568) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986667575) (lf 1071975469979205674) (lf 7986667575) (lf 7986667575)) (lf 900819990092513334)))) (node (node (node (node (lf 1138821) (lf 102261695397899) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 9150593979034708475980) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 7453151215494289850380) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153058409375531192) (lf 891817192172601406) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 1130494776001740822) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 1071950179734994964) (lf 6107619411) (lf 6107619411)) (lf 3178785)) (node (node (lf 151734014066692) (lf 12214517814) (lf 151734014066692) (lf 151734014066692)) (node (lf 100617327796375) (lf 130853695823920) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504023779) (lf 7010501423015074758682) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 88521223397517) (lf 8486340043499488362550) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 1071941382836535304) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630361895557480490) (lf 999895885305741348) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116978478823964700))) (node (node (node (lf 872488965) (lf 1026930675263766600) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 138001460928574) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 6272613637970259607564) (lf 128107668906121) (lf 128107668906121)) (node (lf 17249018049) (lf 130855441203274) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187979) (lf 7527172387765978988572) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1130507970409906202) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 6272586621870053474326) (lf 1777753) (lf 1777753)) (lf 3391789)) (node (node (lf 819742003734659206) (lf 12885639232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629402) (lf 1130514570432561222) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1062977070777794724) (lf 1071961175254089754) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3441003)) (node (node (lf 4228112407) (lf 8412616117599299239990) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 7969741112153366380552) (lf 14161584323) (lf 14161584323)) (node (lf 974931) (lf 7010555472807673069606) (lf 974931) (lf 974931)) (lf 12214255627))) (node (node (node (lf 13221601413) (lf 123151745499147) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1130514566271811592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1071953477733056524) (lf 1679437) (lf 1679437)) (node (lf 3227913) (lf 1071984267414536254) (lf 3227913) (lf 3227913))) (node (node (lf 1140957193) (lf 6863008545114027376684) (lf 1140957193) (lf 1140957193)) (node (lf 401453) (lf 138004682506272) (lf 401453) (lf 401453)) (node (lf 16711950553) (lf 828759098526138390) (lf 16711950553) (lf 16711950553)) (lf 3375425)) (node (node (lf 14564139169) (lf 123158993305676) (lf 14564139169) (lf 14564139169)) (node (lf 12953559197) (lf 6493884492663606050824) (lf 12953559197) (lf 12953559197)) (node (lf 9076843046387410583718) (lf 855785095008075808) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424633)) (node (node (lf 10625756967207516225564) (lf 8412580091001303466042) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15369543875) (lf 972878683709308936) (lf 15369543875) (lf 15369543875)) (node (lf 991349) (lf 1071961176059396134) (lf 991349) (lf 991349)) (lf 15301927012))) (node (node (node (lf 13490069641) (lf 125353654567012) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 1130512367516958732) (lf 26941055082509) (lf 26941055082509)) (node (lf 647243) (lf 6493929535256949604372) (lf 647243) (lf 647243)) (lf 3195157)) (node (node (lf 1204243) (lf 8265060173910305767468) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 138003608813606) (lf 12550824083) (lf 12550824083)) (node (lf 123160269275294) (lf 1071964473520586774) (lf 123160269275294) (lf 123160269275294)) (lf 3342663)) (node (node (lf 102815008792731) (lf 125359358771296) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 6051207670890045292552) (lf 105015911309471) (lf 105015911309471)) (node (lf 991337) (lf 1044957170078908448) (lf 991337) (lf 991337)) (lf 3441023)) (node (node (lf 2885984291) (lf 1026926274868330560) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 999917873659576328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2039929) (lf 122058140155952) (lf 2039929) (lf 2039929)) (lf 100064886997046))))) (node (node (node (node (node (lf 286725) (lf 100064887128118) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 1008911876761583680) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 5534689831825006821388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141303956299961) (lf 7969849220534656024624) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 352267) (lf 136347495776267) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1130491477332590612) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 6272613642368306118676) (lf 16040714443) (lf 16040714443)) (lf 3211543)) (node (node (lf 10403094675) (lf 1026915279752052780) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1130507971483648042) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288929) (lf 1071975468637028374) (lf 6510288929) (lf 6510288929)) (lf 3244369)) (node (node (lf 837755303000948874) (lf 15301689444) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 864796144030826654) (lf 7010438362724686807048) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904835915977) (lf 7305658340891777351716) (lf 136904835915977) (lf 136904835915977)) (lf 774704907143184412))) (node (node (node (lf 1204359) (lf 105558888153099) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 123152416637014) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973286921) (lf 6124994649384040972300) (lf 5973286921) (lf 5973286921)) (node (lf 2056381) (lf 130854635896894) (lf 2056381) (lf 2056381))) (node (node (lf 6346382602072256233604) (lf 819740900128636956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 1130512368188047382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564237461) (lf 1044936278552674324) (lf 14564237461) (lf 14564237461)) (lf 3227943)) (node (node (lf 1286293) (lf 12214681654) (lf 1286293) (lf 1286293)) (node (lf 9076626847213796245654) (lf 16846143672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 999890387076431898) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 720662262378037388) (lf 864791189785149494) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595545776) (lf 6272631650169745866760) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040902862) (lf 122058140057636) (lf 16040902862) (lf 16040902862)) (lf 837764098019508268))) (node (node (node (lf 2483134469) (lf 112156226453515) (lf 2483134469) (lf 2483134469)) (node (lf 7046832167) (lf 1130485978969063432) (lf 7046832167) (lf 7046832167)) (node (lf 1044953874296242312) (lf 6493992581253686394892) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 3195139) (lf 15973728440) (lf 3195139) (lf 3195139))) (node (node (lf 1302667) (lf 9150593952646429409308) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 138003608715290) (lf 11745452199) (lf 11745452199)) (node (lf 1549291054346977352) (lf 7305631311597431685142) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3424567)) (node (node (lf 12416458903) (lf 136352327729216) (lf 12416458903) (lf 12416458903)) (node (lf 105015911276699) (lf 138004682850378) (lf 105015911276699) (lf 105015911276699)) (node (lf 13208400238713586106406) (lf 6493992592248802672672) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3375473)) (node (node (lf 10671579287) (lf 1008906378532274230) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 828759097586614280) (lf 14161633475) (lf 14161633475)) (node (lf 2056439) (lf 1071953479477887014) (lf 2056439) (lf 2056439)) (lf 12886040640))) (node (node (node (lf 73735) (lf 136347495645195) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 1130484879725854732) (lf 102815948431523) (lf 102815948431523)) (node (lf 6241755205) (lf 972878683977744396) (lf 6241755205) (lf 6241755205)) (node (lf 3244301) (lf 999910181238816838) (lf 3244301) (lf 3244301))) (node (node (lf 3288473609) (lf 7084387488397454164012) (lf 3288473609) (lf 3288473609)) (node (lf 105564995961004) (lf 1130512369127571492) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765561280206010400794) (lf 8560081966206000955414) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3547567)) (node (node (lf 972878684649324680) (lf 737366) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356244527) (lf 6051198663690790535176) (lf 35738356244527) (lf 35738356244527)) (node (lf 66527500755045) (lf 1044936279357980704) (lf 66527500755045) (lf 66527500755045)) (lf 3219847)) (node (node (lf 15100813471) (lf 900825484362317888) (lf 15100813471) (lf 15100813471)) (node (lf 15369609413) (lf 7969849198544423469064) (lf 15369609413) (lf 15369609413)) (node (lf 8121147479) (lf 130856783233062) (lf 8121147479) (lf 8121147479)) (lf 16644104312)))) (node (node (node (node (lf 286731) (lf 900822189384204346) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 9150611991234194735176) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 6124985642184786214924) (lf 4899528773) (lf 4899528773)) (node (lf 141303956185273) (lf 999907980739133488) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1400971) (lf 105563585773596) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1130507970007253012) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 6125057704176870785044) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3326231)) (node (node (lf 12013723795) (lf 1116987273641672748) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 138004682588202) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709958062240) (lf 828750302701420570) (lf 123709958062240) (lf 123709958062240)) (lf 3490135)) (node (node (lf 18143888236557) (lf 16643981418) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 8559964864919107715080) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108541542600) (lf 1071950180808736804) (lf 128108541542600) (lf 128108541542600)) (lf 85767678558219))) (node (node (node (lf 1335435) (lf 1035933476472012864) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1035951066443415642) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1071939184081682444) (lf 110514274869385) (lf 110514274869385)) (node (lf 140754267504828) (lf 1044942878038360132) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 7527046286980775231620) (lf 7527109337371195686940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 1130491477735243802) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14094467220) (lf 1071964473386369044) (lf 14094467220) (lf 14094467220)) (lf 3522857)) (node (node (lf 10256632915856606773254) (lf 123157785346106) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 1130512370872401982) (lf 136902151184567) (lf 136902151184567)) (node (lf 13134604253569890156580) (lf 1071950180137648154) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457381)) (node (node (lf 846764701413179532) (lf 8486367065097252634678) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602263833815416992) (lf 7969732104954111623176) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407076245678) (lf 7969885242734605287460) (lf 131407076245678) (lf 131407076245678)) (lf 1008900883591462956))) (node (node (node (lf 4630814725) (lf 112157300195339) (lf 4630814725) (lf 4630814725)) (node (lf 7046733833) (lf 1130494775062216712) (lf 7046733833) (lf 7046733833)) (node (lf 58829979607107) (lf 828753600296828940) (lf 58829979607107) (lf 58829979607107)) (node (lf 3318163) (lf 7969885257028256448574) (lf 3318163) (lf 3318163))) (node (node (lf 1433735) (lf 11543429164) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1130494776672829472) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 7010501420816051503126) (lf 16711950553) (lf 16711950553)) (lf 3473723)) (node (node (lf 10805747849) (lf 123158724870216) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150619963546) (lf 15973728373) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108608413863) (lf 999889287967440928) (lf 128108608413863) (lf 128108608413863)) (lf 3482023)) (node (node (lf 14966579351) (lf 1026920777310224438) (lf 14966579351) (lf 14966579351)) (node (lf 11953832472922519257092) (lf 7969786148149640167432) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056419) (lf 909828290939273254) (lf 2056419) (lf 2056419)) (lf 13690830859))) (node (node (node (lf 1122439) (lf 1035951068658057312) (lf 1122439) (lf 1122439)) (node (lf 837765199746654346) (lf 1130493675819008012) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 999903580276637708) (lf 130305886822541) (lf 130305886822541)) (node (lf 3162383) (lf 1071975471858253894) (lf 3162383) (lf 3162383))) (node (node (lf 401425) (lf 8412580083304722071596) (lf 401425) (lf 401425)) (node (lf 105564995944592) (lf 1130496976098770982) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869853) (lf 122058139942934) (lf 6241869853) (lf 6241869853)) (lf 3260741)) (node (node (lf 50029859676187) (lf 868438) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576148527) (lf 7231790284410349322248) (lf 34638576148527) (lf 34638576148527)) (node (lf 860263) (lf 7969876233336327274528) (lf 860263) (lf 860263)) (lf 3441021)) (node (node (lf 123705863938193) (lf 918839883140268096) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412634141899923931268) (lf 7969876220142187741192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974903) (lf 7453340383171314171946) (lf 974903) (lf 974903)) (lf 837769595577647158)))) (node (node (node (node (lf 548899) (lf 1008908580441292858) (lf 548899) (lf 548899)) (node (lf 3020201989) (lf 1026932871938129996) (lf 3020201989) (lf 3020201989)) (node (lf 7047028807) (lf 7010429357724455305228) (lf 7047028807) (lf 7047028807)) (node (lf 1153058410315186360) (lf 1044957171152650288) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 81000833945388945089052676) (lf 123155772080156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 1130488178931875862) (lf 103915728511141) (lf 103915728511141)) (node (lf 794697) (lf 6494001592850987663380) (lf 794697) (lf 794697)) (lf 3375389)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 122057602801712) (lf 135802102669479) (lf 135802102669479)) (node (lf 6913040483) (lf 1071944682579427354) (lf 6913040483) (lf 6913040483)) (lf 3342681)) (node (node (lf 10478164982626875817996) (lf 837769592289312822) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691389105) (lf 6493947543058389352456) (lf 106115691389105) (lf 106115691389105)) (node (lf 199018786078794) (lf 7305703376888051138596) (lf 199018786078794) (lf 199018786078794)) (lf 1035913685531148316))) (node (node (node (lf 1597603) (lf 1116998270033264704) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1026943867457142880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906181) (lf 7453178237092054122508) (lf 128107668906181) (lf 128107668906181)) (node (lf 3129406) (lf 1044943977549987910) (lf 3129406) (lf 3129406))) (node (node (lf 385055) (lf 864776896402423836) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 1130496975293464602) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 1071965572898013204) (lf 65426780905495) (lf 65426780905495)) (lf 3260715)) (node (node (lf 84023517546408279781031942) (lf 109964048269376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 138004682752062) (lf 1531963) (lf 1531963)) (node (lf 1062977070778040516) (lf 122058139975706) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457383)) (node (node (lf 4228128799) (lf 900819986804178998) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 6494001586253917896712) (lf 5033746499) (lf 5033746499)) (node (lf 958563) (lf 828755801064947750) (lf 958563) (lf 958563)) (lf 1116987274648551468))) (node (node (node (lf 13221568645) (lf 126452897726550) (lf 13221568645) (lf 13221568645)) (node (lf 1333122667527831560) (lf 1130507969201946632) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 113263389532298) (lf 1071950179198124044) (lf 113263389532298) (lf 113263389532298)) (node (lf 3383707) (lf 1071975471321382974) (lf 3383707) (lf 3383707))) (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 1130507970812559392) (lf 4362477615) (lf 4362477615)) (node (lf 2040025) (lf 999890386807996438) (lf 2040025) (lf 2040025)) (lf 3277119)) (node (node (lf 14564139157) (lf 136352864600136) (lf 14564139157) (lf 14564139157)) (node (lf 12685107373) (lf 5534653800828964536328) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266394310) (lf 1071950180540301344) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3252619)) (node (node (lf 53330676293661) (lf 864793388808405050) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 855785093397463048) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859763) (lf 130854233096230) (lf 1859763) (lf 1859763)) (lf 1138778))) (node (node (node (lf 1122313) (lf 1117015860944044043) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 138001058463756) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 1071965572361142284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293455) (lf 1071984269159366744) (lf 3293455) (lf 3293455))) (node (node (lf 10805715081) (lf 900814489514475564) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 1130511269750145062) (lf 12282388643) (lf 12282388643)) (node (lf 15034212558) (lf 999903580947726358) (lf 15034212558) (lf 15034212558)) (lf 3227975)) (node (node (lf 85232590831888008332066826) (lf 15435874394) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405495) (lf 1071938084301602824) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258185) (lf 8560181050895361425440) (lf 7047258185) (lf 7047258185)) (lf 3359103)) (node (node (lf 8265006124671624773776) (lf 918839884214009920) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98530627489893313900199942) (lf 999907978054778888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130791) (lf 882806693846089776) (lf 16712130791) (lf 16712130791)) (lf 100064618528822)))) (node (node (node (node (lf 1204357) (lf 102263910383674) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 8486529206778466173004) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973286981) (lf 7969660049559096819724) (lf 5973286981) (lf 5973286981)) (node (lf 2056379) (lf 909831590682116158) (lf 2056379) (lf 2056379))) (node (node (lf 112711552868493) (lf 6863008536317934354460) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 1130496975025029142) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 8560081965106489327636) (lf 1728707) (lf 1728707)) (lf 3211553)) (node (node (lf 10537312403) (lf 12214550582) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 138004682637360) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 999889287564787738) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 86322065875085) (lf 837769593363054646) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 6051252706886319079432) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676941) (lf 8560081973902582349860) (lf 15906676941) (lf 15906676941)) (lf 11543085067))) (node (node (node (lf 1409359877) (lf 1035937874518523976) (lf 1409359877) (lf 1409359877)) (node (lf 3288653861) (lf 16846274677) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874296258756) (lf 7305631306099873546252) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17248821441) (lf 122060287705176) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187975) (lf 8265042150715703230492) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1130512368456482842) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 828747003898052630) (lf 53332287348809) (lf 53332287348809)) (lf 3440941)) (node (node (lf 10805764245) (lf 123158187999296) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814563866) (lf 138003609075782) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892455) (lf 7305793443383040573466) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 10805829787) (lf 918834385582129206) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 999890385868472328) (lf 15235326147) (lf 15235326147)) (node (lf 811091) (lf 7305703377987562766374) (lf 811091) (lf 811091)) (lf 12214951990))) (node (node (node (lf 11074183301) (lf 125351037190155) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 1130522262853320712) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5167996997) (lf 855785093665898508) (lf 5167996997) (lf 5167996997)) (node (lf 3260681) (lf 7969885260326791331908) (lf 3260681) (lf 3260681))) (node (node (lf 2214731789) (lf 7084369473998944649260) (lf 2214731789) (lf 2214731789)) (node (lf 4362477613) (lf 1130494776941264932) (lf 4362477613) (lf 4362477613)) (node (lf 16711885001) (lf 7010555464011580047382) (lf 16711885001) (lf 16711885001)) (lf 3408193)) (node (node (lf 14564139145) (lf 125358016593996) (lf 14564139145) (lf 14564139145)) (node (lf 12684992669) (lf 7305541231908302716936) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266164902) (lf 891813892027105312) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251)) (node (node (lf 10625756967207516225552) (lf 8486367067296275890234) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13758963909) (lf 122058139828232) (lf 13758963909) (lf 13758963909)) (node (lf 958565) (lf 7969885243834116915238) (lf 958565) (lf 958565)) (lf 15301640203))) (node (node (node (lf 900799099506311300) (lf 1117018061242564708) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068262641749675245580) (lf 138003608600588) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647239) (lf 999881590580625428) (lf 647239) (lf 647239)) (lf 3227925)) (node (node (lf 1543675923) (lf 8412634126500250615852) (lf 1543675923) (lf 1543675923)) (node (lf 837769598262853778) (lf 1130531060959739942) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123160269275294) (lf 7969885235038023893014) (lf 123160269275294) (lf 123160269275294)) (lf 3195211)) (node (node (lf 102814874558611) (lf 126458870415456) (lf 102814874558611) (lf 102814874558611)) (node (lf 7084410014100092207262) (lf 6124994647185017716744) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 860233) (lf 1071984265401270304) (lf 860233) (lf 860233)) (lf 3473791)) (node (node (lf 2886000675) (lf 1008911876090445888) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 8560262102494514708488) (lf 113812943986883) (lf 113812943986883)) (node (lf 13872496543863466164312) (lf 1044936280431722544) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1008906381149601846))))) (node (node (node (node (node (lf 548869) (lf 1116992772475125814) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 918844281186779208) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 5682263784414951669772) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136905775456473) (lf 999903582692556848) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 614411) (lf 136348770959466) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1130493676355878932) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 7305631310497920057364) (lf 14966972615) (lf 14966972615)) (lf 3227927)) (node (node (lf 12013707411) (lf 1035922479141011500) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161687) (lf 1130512369530224682) (lf 65425170161687) (lf 65425170161687)) (node (lf 123710025179297) (lf 130856783101974) (lf 123710025179297) (lf 123710025179297)) (lf 3260753)) (node (node (lf 837756402512576650) (lf 136354743648356) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 860289795624386718) (lf 7231799291609604079624) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136904835899593) (lf 7969741127546529169444) (lf 136904835899593) (lf 136904835899593)) (lf 10470121500))) (node (node (node (lf 1335431) (lf 105559156588555) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 125351439925334) (lf 125355869642884) (lf 125355869642884)) (node (lf 7047028745) (lf 6272568601973985820684) (lf 7047028745) (lf 7047028745)) (node (lf 2105581) (lf 891820490707484740) (lf 2105581) (lf 2105581))) (node (node (lf 7526974222789667537028) (lf 8264961085922410414108) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 1130514567211335702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14497235140) (lf 999903580813508628) (lf 14497235140) (lf 14497235140)) (lf 3260711)) (node (node (lf 1220741) (lf 136351656640566) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651826838) (lf 15973417077) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13134604255219359170628) (lf 828755800259641370) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375461)) (node (node (lf 846764701413228692) (lf 864791190053584950) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595545760) (lf 6493992579054663139336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040902830) (lf 1044936279626416164) (lf 16040902830) (lf 16040902830)) (lf 864785690750451723))) (node (node (node (lf 4630618117) (lf 1008918473160097803) (lf 4630618117) (lf 4630618117)) (node (lf 7046750217) (lf 1130488177992351752) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 7453223273088327909388) (lf 1663051) (lf 1663051)) (node (lf 3227907) (lf 130857454469224) (lf 3227907) (lf 3227907))) (node (node (lf 1433739) (lf 100067101294636) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 1130531060154433562) (lf 12819226795) (lf 12819226795)) (node (lf 1549304248486510664) (lf 1071944682310991894) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3359035)) (node (node (lf 14563942551) (lf 112163608428616) (lf 14563942551) (lf 14563942551)) (node (lf 105015911211163) (lf 122060287156312) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108608643239) (lf 7231862355198526914592) (lf 128108608643239) (lf 128108608643239)) (lf 3408241)) (node (node (lf 12819095707) (lf 1026920777310191670) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 7010555456314998652936) (lf 15235375299) (lf 15235375299)) (node (lf 2023651) (lf 855785095410728998) (lf 2023651) (lf 2023651)) (lf 13422878792))) (node (node (node (lf 188423) (lf 136348770959450) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 1130485979237498892) (lf 102816082649251) (lf 102816082649251)) (node (lf 5167947789) (lf 122058139861004) (lf 5167947789) (lf 5167947789)) (node (lf 3260685) (lf 1071967775276744774) (lf 3260685) (lf 3260685))) (node (node (lf 139273) (lf 7527109346167288709164) (lf 139273) (lf 139273)) (node (lf 97318457409680) (lf 1130514568150859812) (lf 97318457409680) (lf 97318457409680)) (node (lf 1558295504352788506) (lf 1071953478404145174) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178821)) (node (node (lf 972878685320429704) (lf 15033172054) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4362592315) (lf 6124985639985762959368) (lf 4362592315) (lf 4362592315)) (node (lf 7047274597) (lf 7305766425083811184672) (lf 7047274597) (lf 7047274597)) (lf 3375485)) (node (node (lf 10805813393) (lf 900825484630753344) (lf 10805813393) (lf 10805813393)) (node (lf 13758931077) (lf 999903580008202248) (lf 13758931077) (lf 13758931077)) (node (lf 8121147447) (lf 909828291207708714) (lf 8121147447) (lf 8121147447)) (lf 16643981323)))) (node (node (node (node (lf 548875) (lf 918836587893719098) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 1008918473160179788) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 6272559594774731063308) (lf 48933166964805) (lf 48933166964805)) (node (lf 141303956054201) (lf 1071965574777061424) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1663115) (lf 109961632350236) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 1130514567077117972) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510190665) (lf 6493992585651732906004) (lf 6510190665) (lf 6510190665)) (lf 3162395)) (node (node (lf 14161207443) (lf 9150620983040286703660) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 1130507971886301232) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564909216) (lf 7010483408616565243930) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178841)) (node (node (lf 15944730714125) (lf 7379535399074901999670) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 1071939183813246984) (lf 175926223028256) (lf 175926223028256)) (node (lf 136355080093896) (lf 828759099465662500) (lf 136355080093896) (lf 136355080093896)) (lf 85767946993675))) (node (node (node (lf 1597579) (lf 1035933476740448320) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 1117015860944044122) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107668906183) (lf 6272586616372495335436) (lf 128107668906183) (lf 128107668906183)) (node (lf 3129462) (lf 130855038550084) (lf 3129462) (lf 3129462))) (node (node (lf 253969) (lf 837755298638151708) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1130493676758532122) (lf 1433647) (lf 1433647)) (node (lf 14497120404) (lf 7969885233938512265236) (lf 14497120404) (lf 14497120404)) (lf 3162411)) (node (node (lf 10256777031044682629126) (lf 126456320278586) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 1130514569895690302) (lf 16711622839) (lf 16711622839)) (node (lf 13134604255219358924836) (lf 7305703371390492999706) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3539301)) (node (node (lf 1302559) (lf 864791191127326774) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 999889286356828168) (lf 1597507) (lf 1597507)) (node (lf 131407076245678) (lf 999907979933827108) (lf 131407076245678) (lf 131407076245678)) (lf 1008900883859898412))) (node (node (node (lf 9463472261) (lf 1117004867103031372) (lf 9463472261) (lf 9463472261)) (node (lf 7046832137) (lf 1130496974085505032) (lf 7046832137) (lf 7046832137)) (node (lf 99739700883462732043010058) (lf 828755799320117260) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3350935) (lf 999907981678657598) (lf 3350935) (lf 3350935))) (node (node (lf 1695879) (lf 11543461932) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1130496975696117792) (lf 16040583343) (lf 16040583343)) (node (lf 1843417) (lf 6494001593950499291158) (lf 1843417) (lf 1843417)) (lf 3522875)) (node (node (lf 12416458901) (lf 125357748158536) (lf 12416458901) (lf 12416458901)) (node (lf 9224218816401005428890) (lf 16846274782) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407143526599) (lf 828753601639006240) (lf 131407143526599) (lf 131407143526599)) (lf 3359091)) (node (node (lf 14966841503) (lf 1116992771199811638) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 999895883426693128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056403) (lf 972878685722574886) (lf 2056403) (lf 2056403)) (lf 1106006))) (node (node (node (lf 1237127) (lf 1035951068926492768) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 1130494775330652172) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129756131049668) (lf 7969876222341210996748) (lf 129756131049668) (lf 129756131049668)) (node (lf 3211535) (lf 130856783495238) (lf 3211535) (lf 3211535))) (node (node (lf 9731940489) (lf 8486367059599694495788) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1130500274633703462) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 1044936278686892054) (lf 6510321741) (lf 6510321741)) (lf 3342661)) (node (node (lf 50029725442067) (lf 16643981398) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341815) (lf 7305577260705321746440) (lf 4228341815) (lf 4228341815)) (node (lf 8121032807) (lf 999906880153747488) (lf 8121032807) (lf 8121032807)) (lf 3473789)) (node (node (lf 123708011454621) (lf 8265060184905422045248) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 8560172030501967134728) (lf 1630279) (lf 1630279)) (node (lf 7986798679) (lf 999903582289903658) (lf 7986798679) (lf 7986798679)) (lf 864791193073483830)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026922978950807610) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 1117004865827717196) (lf 6778363941) (lf 6778363941)) (node (lf 4899528713) (lf 7231790286609372577804) (lf 4899528713) (lf 4899528713)) (node (lf 1153058410315055288) (lf 130856783314992) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 81000834017446539126980612) (lf 125354795368476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1130491477466808342) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644405983100600336) (lf 828753600833699860) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3490077)) (node (node (lf 1243008891726479364) (lf 109963377180726) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015642841255) (lf 138003608895536) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181475939) (lf 6125057707475405668378) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 10478164980977407000588) (lf 8264979114614571089974) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389089) (lf 7010456377123196321800) (lf 106115691389089) (lf 106115691389089)) (node (lf 199018786078762) (lf 7453277329477995986980) (lf 199018786078762) (lf 199018786078762)) (lf 85769020735499))) (node (node (node (lf 7158066364012550996100) (lf 918844280247222279) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 9150612004428334268512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 7969687071156861091852) (lf 119310502109321) (lf 119310502109321)) (node (lf 25636552766) (lf 130855172767814) (lf 25636552766) (lf 25636552766))) (node (node (lf 647215) (lf 8265006121918684200988) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 1130500273828397082) (lf 3154468903) (lf 3154468903)) (node (lf 12618104419557713788998) (lf 999917874464882708) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3309867)) (node (node (lf 12282159251) (lf 112163071557696) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 1130512371275055172) (lf 34638576050203) (lf 34638576050203)) (node (lf 1062977070778040484) (lf 1044936278955327514) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359083)) (node (node (lf 2080595991) (lf 900819987072614454) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 828753600028393480) (lf 13356277955) (lf 13356277955)) (node (lf 958547) (lf 999892586905026598) (lf 958547) (lf 958547)) (lf 1116987274916986924))) (node (node (node (lf 10000375941) (lf 7114244107) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1130511267736879112) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 828759097855049740) (lf 112163810721930) (lf 112163810721930)) (node (lf 3178761) (lf 1044957172092174398) (lf 3178761) (lf 3178761))) (node (node (lf 7600842271574581133446) (lf 11543593004) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 1130512368859136032) (lf 4362477615) (lf 4362477615)) (node (lf 136904298930377) (lf 6494019608349008805910) (lf 136904298930377) (lf 136904298930377)) (lf 3309887)) (node (node (lf 12416458889) (lf 13690912844) (lf 12416458889) (lf 12416458889)) (node (lf 12685107357) (lf 6051162634893771505672) (lf 12685107357) (lf 12685107357)) (node (lf 9076870068535266394278) (lf 7305703374689027883040) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375481)) (node (node (lf 10625612834976808796176) (lf 864793389076840506) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13758931139) (lf 882806691161735176) (lf 13758931139) (lf 13758931139)) (node (lf 1728691) (lf 7969849215037097885734) (lf 1728691) (lf 1728691)) (lf 15033171979))) (node (node (node (lf 9740205138888510980100) (lf 1117015862219309152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1130507969470382092) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131000460) (lf 999910177346502668) (lf 129756131000460) (lf 129756131000460)) (node (lf 3326223) (lf 130857454780520) (lf 3326223) (lf 3326223))) (node (node (lf 11879456905) (lf 8486403088396713525292) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1130512369261789222) (lf 12282388627) (lf 12282388627)) (node (lf 123160269275294) (lf 1071961174985654294) (lf 123160269275294) (lf 123160269275294)) (lf 3260743)) (node (node (lf 85232590957989897477251082) (lf 868442) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372703) (lf 5682272789415183171592) (lf 106115691372703) (lf 106115691372703)) (node (lf 860261) (lf 1071965573703319584) (lf 860261) (lf 860261)) (lf 3383707)) (node (node (lf 1335331) (lf 105559156768832) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8560181037701221892104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130743) (lf 891813893100847152) (lf 16712130743) (lf 16712130743)) (lf 100061329932299)))) (node (node (node (node (lf 1335429) (lf 1116994971498381370) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 1117004865827848268) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028805) (lf 999880490532110348) (lf 7047028805) (lf 7047028805)) (node (lf 25502318684) (lf 972881985465417790) (lf 25502318684) (lf 25502318684))) (node (node (lf 95118293049477) (lf 7084369465202851627036) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 1130500273559961622) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 1071953478269927444) (lf 1728659) (lf 1728659)) (lf 3244321)) (node (node (lf 1220755) (lf 123157516910646) (lf 1220755) (lf 1220755)) (node (lf 7010591510958326464662) (lf 138001461477438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 6272640667264605274138) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 103914386186381) (lf 9150422830154240180278) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 6493974564656153624584) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676909) (lf 1071953479343669284) (lf 15906676909) (lf 15906676909)) (lf 819749693805658123))) (node (node (node (lf 2483101701) (lf 1035937874786959432) (lf 2483101701) (lf 2483101701)) (node (lf 2617548809) (lf 1130480481410842632) (lf 2617548809) (lf 2617548809)) (node (lf 972888033719779464) (lf 7969714092754625363980) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 141303889002688) (lf 1044953873154637912) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1302673) (lf 8265060165114212745244) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 1130514567479771162) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 7010456384819777716246) (lf 66526963769431) (lf 66526963769431)) (lf 3457325)) (node (node (lf 10134659209) (lf 125357211287616) (lf 10134659209) (lf 10134659209)) (node (lf 1414162721943142426) (lf 1130531063107223622) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273252903) (lf 7969885237237047148570) (lf 57731273252903) (lf 57731273252903)) (lf 3506539)) (node (node (lf 10805829783) (lf 8486421108292781178934) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 8560036922513145774088) (lf 13624729795) (lf 13624729795)) (node (lf 811059) (lf 7969786164642314584102) (lf 811059) (lf 811059)) (lf 12482723851))) (node (node (node (lf 13221666949) (lf 125353654517850) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 138003608567816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241755211) (lf 882806691430170636) (lf 6241755211) (lf 6241755211)) (node (lf 3326217) (lf 1071965576119238724) (lf 3326217) (lf 3326217))) (node (node (lf 3288473613) (lf 7379517379178834346028) (lf 3288473613) (lf 3288473613)) (node (lf 532529) (lf 1130496975964553252) (lf 532529) (lf 532529)) (node (lf 1558296054712647754) (lf 7231916392896497319958) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 3440961)) (node (node (lf 828750302433935496) (lf 126457528238156) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 864795044787617948) (lf 7969624018563054534664) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870067985174806694) (lf 909828290536620064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473785)) (node (node (lf 10625756967207516209168) (lf 864793390150582330) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125907840344261) (lf 1044936277747367944) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023543) (lf 999907980068044838) (lf 2023543) (lf 2023543)) (lf 15436144742))) (node (node (node (lf 1138699) (lf 126453166194790) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 138004682342412) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 6272586620770541846548) (lf 5302214727) (lf 5302214727)) (lf 3277077)) (node (node (lf 1812111379) (lf 8486421102795223040044) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 138004682555430) (lf 1499191) (lf 1499191)) (node (lf 14966964382) (lf 8560181045397803286550) (lf 14966964382) (lf 14966964382)) (lf 3490125)) (node (node (lf 6862900449933387776138) (lf 15033253984) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299327662) (lf 6272568599774962565128) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8121032777) (lf 6494001601647080685604) (lf 8121032777) (lf 8121032777)) (lf 3506559)) (node (node (lf 11208532131) (lf 1026926274868363328) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1071975467697504264) (lf 127007486189767) (lf 127007486189767)) (node (lf 1693419988264583272) (lf 130854233178160) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008906378532012043))))))
set_option maxRecDepth 524288 in
private def p26712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196a7b0ca5b1dae29627afc0e91ebe2b3279dc18903ad19263248f3a826b019c05c8f3702693d7e072815714993d7627f8afa9eb703b405c4f598eee1b1a7abc0e901ca29221eac61d0ba217140e083d5064a0e1a74fc7650cc51d3e2e1861f1d3e1d3a7aace890e4d3d4e02c80a49ea306c40c680b9012a3d3e33687630cc13d36044804f01493d2e09f81a68cef189402780510355193e37d80b90c9e19da7a4c67101713d1e05c83f70ce23d163aa86f49e8701a40358af69e8300c41384f3f9e522b4277ac08b1de93cf676b8b3c9e771a1c096464b8c9602e279cc7550d0d3cde34387550ce1192e32586729e6b06dc5544f338106021455a4f0d811206847844ef98ec61a0a10cc0eb15a1085610a821911a53bce05c8ec19e1a195a170c2cb00e20c3c11942278c4a188c30e82271df2022477982e105963b04152820704e13cbe30e8395061e0dfa170cef315d63be417085cf15fe08fc1208a6316a201b4027807d1e2710e421d84a69df703ac56d464b8c961a240964ef39de63be41138297163a3cbc5318f1304863bec57f4f31836e04b2794c19b1e313c4e7948adb0c3a3c4c1bf4f2f9e522b6c0ab8b289e5b160c1124f299e5203544874f2b84862c72351c7630d453ca60e98ef9044e0a5c31286210c3a0e1c1c1832b07593b06160861d1de63b041c14ef9844e3be4160861d1e523bcc1c14f29844e3b0477cc6250c46187415482ad011a0b1c78e42e1844e1894311861d017602fc060838305c23be41548f27855a3c7610082709df3089c30e80bf01820e0c1708b1d1df2189431080f101de0eb478e8a629e4b120c27f46f18ec61bc2791c7650cdd3c860e0861d05820e6c1c14227844e2ca2321c6430d36076278fc1d701723c3434d4f198c3a3c5604581829e173c2c0c6808914fd089e30e8f1507aa089c58e8395070602fc17143d58c3a07041cb8382844f089c58683d504ea2bac13b8a7f1e2a3c645318ef30c3a0e1c78ec30f1e37090c57f4f1980b2022431280ef043e02940188151034e071c77f4f158182031c1138b0d07aa0b0458e827515d609dc53f8059014a0b2c57f80d100b2087c0188eff1e2a090c0a88a629e2f1a243a186a69e2b18940d381570486298a33dc7650cf50f5678b8b29072a2c7477983d50c3a0884575823d15fe3c5418783869e2f3bcc30e83831e2b0f5416582c115fe2c7411e822115d53c4e1cb8b289d830e5459442278c3a023411346a9811e3b02326c64d0d513c460ab8a629e1f1dac39c4ef58c3a3c3a113c2c704d90886110801f044d243e27f8b4e87ab0f5477a890e9e1f042c0c34f0d8ec619b2785c189031606345498a7f1e13015c0524f0396823b5c5a24ef58c3a032c0668386921f0f5477c8ef505960b0457f8b1d0486298c594890f00fa05747814ef587aa3bd277cc61d1def02fc06083868adf07fc11943d587aa18842e2856f12230cbc30a456f87aa15bc3088b28921b1df43a5c5b30ca7194c3a543d587aa24342b08361122216cc3a286558caa1dd431a491185be23c41958b28921b15842b784bb06c22432487c6230b9a014c02a8538921b178431888f99d1617f21eac3d50af62d421eac5cd0c4614d45a885c507aa23e42b8890f1df6155a1eac7b7121a24441ef83d51df115be77b856e969701cc1db84048adf15bc78187b511f22d2c3118413083a10942488b411672298c4808ed700aa11cc077807c9e0f18c4782c7750caa1d9e3b3861e9df3240422b8449168915be77c856e9e07173c780c3e1094d3bfe30e8efd8116061a2b7cefb169617342e2836115563bf45a885570ade12cc5a78b41039e241e24384fe8adf15bc4834efd947a1584746c5e11d193bee1878b289df30c445944ef78c4217141c0c32f0c2d0dfe1c080d106fd3bd630e83871de7073c5a74ef181a60e0a105c20904161762777c4d11ddb16143094eeb8bc218ca774c3dd094d19463ad86510dbe0e32773c5f70c760cb430b46db8caa1b6a772c5ed0c653b8e0f38125034d18062ed86008ea71d4c2e147178eee1c5a770c1ef0a251c2e3bb870a9dbf18741a5834d05f209aa76ec2c504d53b6e2ce83e508dd3b6626686390c2511461df84509daf023c24083bf08b13b56765841517e53b4e31c861a869f18741aa834e9da318741a74ecf817e030c27b4ecd839a13da368c7630da13b2e211841317ed3b2603984009d8f1d0c3444ec58bba14bc102c61f0e561d743b64203840608142ec4ec380e612042004ec18906116265bc0730c2617d42044cb18916035a63eccb718fa12cc6584ebf838613da75ec63b0c353aee2fa86189d7302f406581f49d6f135c30d4eb585d63ace06881f49d6316442c685f50c2e18842ec4eaf80da03dc03e4ead80da3aae21c807c9d5303e41cf82ea89f30b0c2d64451811e120422844f589f2034c27a4ea786ba18b2752c4eb08923a8e26f8ea18c3e1c5c74fc7770ecd3a76164826c9d37081c1344e998892166274bc5db0bfe14a474ac7590e531dac3944e938b4218b2748c4eb08921392747c4e909c13a362ff86311d171d5c744c7770ee93a1e31c832f1d0b136c30b4e8382220602740c5db0bce180273fc49d093e00da73ec2f106c60ce273dc207058a08ea73cc4e90936137a4fcc9f9097e13044f449f993ca130c4fc4251845609422fec5db0bf9) (q (ReplayFast.packedGroup 6 0xb540e9812b204207440ba81af01a201945588af302023f9c32d8fcf0d0e29bc0c4818b0eaa2a243698a6b13be2bb415c8b2b866e0dca16ac17505aa405a57ac0d315bb03442d549dfa0020a34577824915b9196e8108ab1010605d407181af01a2031430e818d03ae190435083370e862bb4333826d04e600ec04946418202020c791817285ab074c81080e3035e034c06880cb00ca189431083051576277c041810105aa06240d48af503ae0ea434f86a120021d543a18b050c8e196c3438673056e04bc05c864100ee005c20583f1075e10045964641817e034401f8faf15c50b5618289df02563f0c3204175825618741c4817505fe0dfc16a830515ea3f0c4ef86418c8200ec01f8a7715c63d4c121900a8c83408455d81010106074c09581d101c6034c06580c500ca188403b86570ec6190400b83af08b213d4597851307660ed45958b2d085210024efc0d1018a18740fb81fd13bd2bd630e82ff06fe0c1407181af03123f040ec869f0eaa196c57a8fc38816034c065841708422cb47e18b2a9f83074c810861d05fe0dfc0958fb103a12bd631281d3204206a40c4861d05fe0dfc1828abb0256038c0328077007e090c57a900a9e471a443b2869d1f62076216ac3890c3a05d417f837f06d22bca0bac38901c640840d780bf01a201940ba83651562020c7f386830d121d8c3a186610ce63f0405c82d515ba00fc1248aef15e20b8c80182731e4629ba16ad0211562020c1c480e3017e034416a8aef1ea60b8c537827300763c8a7e0cafb039e2bcc1c58fff15dd0d9681080bf01a2090c1b282eb156d0d960d7824300ca3f9c34487430d4e3f6c11f83649f7f14f42d74f23831a024a570cb0d1fde2baa1b2c0d301a22b840fe82b7045a14f42d78b1c82eb0e240e990210c4a06a40ba8365010618940e99021035201940d783651fce08fc12186870eaa1a4c080818901a205cc57a8ae1162e095c0e78ff495eb03448008fbf15d22b7c0e78f2315c50d9681080d1048608fc7e08ab682eb18940e9902103520624071812b035e034c06280651562020c0808fe70d061a2434387630e861d5432b86730d2605cc0ba836515f23b5c22a846b15ee2bd420b804100ed0d9604181af0ba2171457d81cf06522bcc36d8365089602e2811c2b905622c3a810c1c9203f034c06885ab169d407606980d108fe2cf45a7901b8aa616ba80bc0d301a216ac57f4ae58aa6405c572824d167d40661c482eaa02f034c068854b0b5d405630e83671329404e5678fef159540462d58b34a01f0e24806c27305c5402e5878305153d3c8e08081b7010a0cdc18281731fce3ce43494f1d802e02e479186448d6f1c8c35b4ae18c3a2b84580808d1e39401e8038ac89fdf08047f75009857a16aa803c33716191bae3aa86eaa00b080415446fb8db21bea801c2af01e6400457682b915e60e54175500181121874143826c9fff11e457f8ffd858616aa7a7cf4f01713fee02c828d1ff3080410f4ff78cde02e27b8c61d1ee204b404580fb03093fd65808337161d3fce0468fb49f6f3edc1c94ff181e60b8a7f7c61d011a0a1413742e183fe0b827f6c33702e53fae03280db1fd52a1e01d803d150e29947a98a8a9fd7024c03b8fe99ec619927f3c10102593f9619b825a9fc713a424d84e09fbf03e47ef4fe180e215ba7efcef50ba217147908fbb06513f762d58b1c9fb703447e64fd9810a096a7cec5db1f39060e04586250c3a0afc17180bf01e6060c77f810503593f5e16c83928eeb1d5c3bb87750bc218ba7dac61d1f693f561f085349fa716ac56d4fd18ef21b263b586c89f9f019407181b303ae04b479c869e9f9b02fc1754fcb8c423ef27e4c0f31f5d3f1e07c82ea9f8b1c2436c866a9f870edc2004fc1955e3efe079829705c53ef628984f49f770afc1754f53811203cc14b8f529f7307cc2894fb78eb61b7a7dac207058a09c27d9cab104862ada7d8c50109e93ebe14b82e69f5b0afc1194fab8bfe3ea630f87590ed61da27d3c3e50a711aae3a686aa9f4b105c760c0b91d8201da7c9c01d009e06b40c24931924a24c41b78f929f471894310814d02a20e9a7d0c4cf09513e7e06880d30b562aaa2b7c2bf0add3e4e7c989318c3a24c2775ceeb0ead3e4e7c989249f3b17842ff4f9b83922cca7ccc7790e331dac38c4f978f0218ca7cac5810a6d3e4e77287790ed61b247c4475b8eba1d6a33ac67501713e4655d8ef515451c3638687250efd277e1388b048db70e2430e86db1f2126be30e89df0db70dbc1b389ae8d8f0e3436d86c69f230da44ce4f8f8bd618ca7c6c08b0c3a09bc136803101a23bfa7c5c105030d2a567b88a949deb071477a419d81161874082819d03093e26178836f06753c360788f0c9dd71ddc3ba8eea950b089c1678a851f0f2c947c2c48b0b553e0e54281cf16493e0624584fa9eff3dec1c34f7d8c3a072c18883869eef03bc7a64f09859e16aa542cf77044d2a0e0ff821e94d702fc0628f0894d329ac5418a65031629a2541c191031a2a0a535ca85155a063c5354f7382ba3dca7bbc2cf0c3a3ddc1678f7b81a616aa7bcc4790b553dde1c3832b07053dd60ae85cf1ee705442544f71825a040407e8a828d5f1d8c3574f6f96123b5c5834f6d8eaa1a927b5c12d15393da607280df147d3d9e11e824314953d9634f8f638eaa) (ReplayFast.packedGroup 6 0x9dc5714a3d800601da4efc02901ad275e7be8b248db709c457d8201047e2ba2320c61d03a302341648271006a121422c416f8c3a2c240468fb5059205ba0bac2c90b5505be1388af9040208fc573400581ce05d481080d301a200140b78abd20363f0a0b7c005204205d47f98f33035e034c068806502de19040df81c1038628f40e880b90cde1d9434889d720362c3455586db1669275e5528b07165a1b6e080833702f119060d78a6d039e073457a86db0c82277a36dcaf5000a1b6c53b8af501a2034c0ba800514da073c51e816f20423fcc79981af017e019405c866f0eca1a4435889d694f3001c03b4a7795ea277a536c17514da2bd406880d3000a089c51e4a6d95ea05d400281d102de40847f98f33035e019405c82270cde1d9435886911e6606bc5368177161a0cdc59a4a6d835e02fc58689d795b62cd4785833704e605e4008825a82df05bc0e1901e82df00140ba81af01a6034480f81cf039a05bc53689d72036190659a83371556190456d49d7839a073c002902102ea3fcc79981af15ae3c8c4eb4a6d9fe62c1c80d8b0c947b28f415c8b2d20362cd251ecff3160a2c1c80d8fc093af2a945838b2d02023fb20b7c16f15ea001436dc47b1e050c1e3aa864682df407c0e781751fe6275c0b783019f822cd20b7d01f13ae40840ba8ff31e6606bc03280b90cda19bc33887630eca1d5434d86b10d0e277c56d816f09da05c40c481cd039e0014183902102ea3fcc79981af00ca062c0c68a6d20263f9c24d84f50a02077417f8a3d166a3c0c36d8593060129b65408a671ea629da4efc1751fe62c324ebc189000a0c1c0ba80d301a216bc80d8ad7031a29ec7a98ae483a32cf480e89de800b2bd41138f8308fa2bd4183902102ea3fcc79981af01a2032c03283611f8202e433787650d221ac44eb8005037e29e45368f9f02e62c3400880ff0202096c540827303a23c3454c827914cd29e6799900702f204045554a6d831240840ba8ff31e6611f40d7806515ea3f0405c89d70cde1d94358830702e22c345368a79159629fc56f8273150d2b7e06980bf018a188c05280ab0042016c22c846e95973d4c53f4a79831e2a4a536c0cb01a202fc0d7817520423fcc799830708fa2bd47e080650172275c00281bf03862c347e9866f0eca1ac41b080d3018a188c0e88a6d201e4044543827314d629e48058472950f40840ba8ff31e66096c0fd8aea94db00ec80a41d18ba217142b78ea9064500160ba8ff315ea2c34002902102ea3fcc799847d035e019457a8fc1017219bc3b286b10d220c1c05f80d1066e05cc008825b04e60b9a002c005204205d47f98f3308fa06bc0328af51f8202e433787650d621a440e8833702f2004c008825b04e6105c7ff41d1831240840ba8ff31e6611f40d7806515ea3f0405c866d0ec6195c1838acf082e06345388f5315be00fc03b4005831240840ba8ff31e6611f40d7806515ea3f0405c86730e861b5433787650d620c1c169817120062b2c80a8005007e2a1c56f8a6d03a2096a80ad02102ea3fcc799847d035e019457a8fc11f4929de54e8a67153229ac0fd8a76a02701940974acb831a2b3c56581fb04f2096a808c0bf018a029c53e500f82ea3fcc57a8fc108fa0c1c8108f33035e02fc06880cb00be015c5388fd314f1402e1dc8458a00705d47f98fc1035e02fc06880cb03fe08cc17f901906e53ffe81081751fe63ccc23e81af00ca2bd47e080b90ce61d0c36a86710eaa1bd418380bf01a2032c1fb853d1fbb08e417182ff07120dca7e9c065017219cc3a186d50ce21d5437a866f0eca1ac420883b107ee14f411a823903ee0bfc12d900f06e53f3e00f82349f8740845644fc185722c327d7c2ff04651b4e7b18704860f0c1c06980d11fb9113615c8337002600540bc844d04bd0c1e06980d10b561b4c56d81c3169d0c0618383010e9d277e76b8b428da7034c06885ab044e1b4c1c58b348da705d406980d10b56089c310862503a60ea416d8ff315a24084311861d166a2b245868ae3054a07fc0ba8ff32042401c56481af01a2032c032823316520bfc18983731556277c3694f9fa04205d47f990069e7b2d0423f8b44963319b405c4ae387160cdc4724ad1a0460ad4582417581a603442d581748ea32c642a48b108d6b2bfc15d8b3482eb05d45a743d59e7a2d0a0bac1cd1f3e05d480b86b50ea20f524ebd0210cb7034c068865a8ea340844eb823f04860c1415d81af01a60344032875115a2404c0fe833706e61b4c3aa86a5045a3efc56d47518486070c5718b25073e2c5a1eac3d51f051ad606886b501a60f5480845c38ed61d442e14f8381a6034480843d582ea04ac06980d107aa3f4a35ac389202e05d481089d70d6a2b8e05f80d104860bac58b46b581060c1415d81af017e034403281c31fce1a243a186b5048608fc568901305c62a260fe833714ef09cc12d49df8eaa1a1c7f349d7958a070c55649a786d2264a341c36920290d9630e89a706de275a0bacf8302e90b562d5822683a309cc535417582ea038c81081af00ca0b540e8824306ca2aec58781011fce3f3c3418189031a1d8c7e18a770cae01dc7a9803f15c50d960e882d502ea408406980d106ca196e2d58ac886cb06bc15d823f03a6034c06880650c4a18847f386870eaa0d9436983a906e616ac19b8ae083a3))) (q (q (ReplayFast.packedGroup 6 0x1224784425d82de0974795848b09122cf212ec16f04ba00142278a7b02de0974227817705aa05e457942d5810601940b7825d056a02e433787650d621a4416a833700210b560b7825d089e16ac16482d4889f12241218af684bb05dc5888489201e2bbc0bcc7510b4905be0b78227089e001453d816f04ba3fcc0bb817884bb05dc571816f889e3c242278f2b000a29ec20b8177010601940b79023017219bc3b286910d620974008833704862bca12ec08300ca05dc81180b90cde1d94348866d0ec6195c12b825d1fea28f20b7c177159605bc7c182b315e505be565844f0106019405c82d50c820b247df816e959705dc5878b010c820b24590444f889e2cdc0bb8acb1fe6113c1138179963a0c040418065017219bc3b286910d622c34008833715c9004612e808302f2004416d825a889f2b2c06a80050c3a122c2278a75204a3cd2227c48b15960354002861d089e0e1c1878b24889f121406a817701060194581848515963fcc06a8177010601945828b01056a113a59bc1b915c92b2e0bb8ae302ee122c5654b2d84862c3a590c177010601947c1844e9607408c227c44f01712b9e58082d584862bb20bbc00505aa05dc23c847d08f63c0c8078ae7167529ee27f8a7482ef05dc53d8aa3800a243a53dd00305a91bf62448b2082ef05dc113817705aa3cbc2458b2482ef29ec0bb81b914ea121c59641778dfa2b9416a8ff30dfa0c040418065017205dc53dc2d5000a2c0c0dc81b714f62a8a581c6fd15ca0b547f986fd0602020c03280b90ce61d0c36a86710eaa1bd433787650d621a4406182bf00e209747e1833702f2004c0088a8704b614f41398fdc94f72c7c03883131f5a00c409d46fd8916122453a86fd167929d60dc8b328dfb121424582d51fe6020c03286fd01722ccc3a7c2b916151bf616a82bf089f2a040b7c6710eaa1bd433787650d22275c543816f165d0b5600282d508f211f427f83d485ab113c3a782c105a9113e22782270e9d113e3a78f2109161bf4244861d058200141c18395089e2c8237ec1b115b1113e3a7861d058200141c1839515e21d3c242861d058200141c18395010629ec15b8a8116460ed44eb861d058200141c1839504ba020c37987650dfa113c2308b03162629d253dc005058218741c382ff00ca02e433887550dea1a9453d8a87002a08b253dc2c115011d3e53d874f000a406c27f4a7b94f611e423e847b1ffa3c0a53dc74f000a29ec27f4a89811a0af406b4455811e115253dc74f09161ad453d8417200129ee24580830372019405c866f0eca1a4433687630cae097453d43d588f60f523a7c74f205529ee7e18337147b28f40bc474fa05229ec596848915c9117e22f874e94f711e4814825d010601940dc8a7b0d6a02e40bbc66f0eca1ac434881b901063c0c7e1844d0cde1d9437e8691037211e406180c904ba020c7818fc3089e0cdc22d845d08c205dc59c8a7f0312016c0534a7b837211e406a80c901061874242848916762bdc15d80b90cda19bc3b187650cc21a4435886fd1512113c003844d160e2c4c1368a7b04e6025a544c2bb01860324041845b08ba118459b8a7b1626016c5838a89015140a6814902b9ffa2d3a814cb3320522d3a813c065204d40a60dc847d0106019481480b905762bea814c48501aa11f433786710eca1d5434886f502de2a04543416f837209740418013076a05e419b816e8db702e479b812e84bb1b6c002825d09fd409e03b800707e9409618e8386a04303cc80b501f811e116212ec25d0db6406e2458ae49fa700ec23080950cc61d943818fd284bb039c12e501780e20afc06b5015961a2c4c53f425d8db60014792825ca023108424b4ae7811e11641dc802908aa188c15f8ae701ad097636d800504ba11e427f500f859a406a12ec25d0db60014805d00109fd400e15f85aa8ea3090c1238750966b06e40418b34a003121c2458b4084bf030c06a82e684bb1b6c12f825d1fff2d147f6c48b1e570b342d5425d8db600147da825c84bf3cac12f8a768e731ce43b58fcf8ef218ba795c6db1fda0afc12e8f85168909760388f2b0572020c0dc8065017219c43aa86f50cde1d94358866d0ec61c0419b86db000a18744eb8fd30a7a116c22484611f9e207412e84ff04e6030c24580a914fd3fb636d825f168a3f9e2458ffc84bf3cac15c80830372019405c866f0eca1ac433687630e020cdc36d80051fa6112412f84ff03fa122c57f4fd3882e3ec424b4fb581aa13fa795c6db1efa2c340468fb515fe3cac7e1cb0d011a3ed457f823f15c13e7e23e847b16753e0e15a82bb15dd3df60028f23891613fa59ac101060a04d253cca7907ed2c4e15e90008db71b6c5a74ae781e611da4efc9df08b12b961138b3495c73cac57f4adf8076025a56bc0c305d51b6e36d848515ae16aa36dc6db15af0b0c1668acb962e090c57d46db8db616aa4ebc47b00ca0ed44eb4a8780ca275e20b83f68db72d0c0648489167a2b2c59986db16162a1c4eb8f34950f18740028387082e2d0c1da847b00ca2a1c17f8b4308f6039c04180650dea1bdc3aa87430ce21a2405c82b715f60c747f38aa89597122459e8417076a032423d80e7010601940dc86db16160ae454cc0b90ce21d5437a8a8787ee2a0629e85a68db718747da86da94e7039406d8a7294ef2c4c1218af894db) (ReplayFast.packedGroup 6 0x19fe33f8fe7158919fe200867f132601cc2448907058617442e283290c46243c07b80d7011211cc599861d066e1fb4409881d101e2aa4224830515f1264e2e885c5065211647998fe7121e2ccc7f38ffd066e29dc30e8aa915f62cf41828993096605645a44a779e8611e45548afb15b2040418280eb0c95243e0028a5e8cff3f9c585440188022b24487840114e6050c2008f330cfe29cc5a7890708b22b9419b8f4308f2030c57f8adb03fa03ac05c866f0eca1a44358825b04e63c2c0b980ff027e2a4a539c00514c510067fe848b080200140a18a5e880310047fe475181d62b6237ec0eb15a91a0e00280eb149119fe5868f231615116622c82b9056e2bca22ccb031609100620080c3089f0b0c17544018c42122c31283a7000a052452f4005950a00121b2c0d709162c5a008c7430cfd0016002801115e605e65728fed166500462278b2d000b113c008800502f20d947f98a790c9210042238f03011e001430e86fd030e29cc019810508b211e40328b0d0d062a4a324c4851e55100679283d486cb113c0bc8365011e001430e8401030e00cc583845888031bf41b2c011000a121480f80331dfe3eca0bcc1790dfa3bd4590817906ca3fcc37e861d011600140c3810501f600cc018844f14e63bd47e0864900ca1d4459d8aa7151e2c2401e8085080202e423c84ff1685100603880650cda19c43b187550cae1a1c03b812d08160bfc200475182f20d947f986fd0c3a022c0028187020a00cc2278a73163a3f043248065010e1d4405c8479121d100611980d508011d4633687630cae01c40328a93168200f403b824f08162d442a684048c9305e422783651fe61bf477a8a73163a2c8437e861d011600140c381051f820fbc79e8065169e19245848a8f0d07021401e8fa48c933f040328087017219b43b1869b000a3c640c48fd314f619161c581d686cb05e437e8365160e2a2a1b2c44f02f21ad437e861d011600140c380fb00623bd4539836509fe05e45a743658c3a0354138868282f30d94795844f06ca19140bc808b000a18740c38025006619245778af7081215241278afc8c93113c1b2864502f2022c002861d030e00940198243089e2c443a8840882f300440bc8ab08c8b0d9479583650c922a2c2278a730b560b243228a769517004400284ff07a929ce00280e301ca3cfc5394645876a11fc0438f83000a019405c866f0eca19145738f5d0c3a022c0028187020a03ec03281fd002e00f41218a8a8c930d94795844f00223eca1b2c44f00220014032861d0192033c06a84790916122407383d50c923bd40c3803101f609c453c836516222cec5528087017219c43aa8687048604b47d78af686cb113c30e80d5019200143248187006209c453c81050022122c1ea80cf06ca08d429e8b2494f3408c5688b0086cb113c53b8479089e3e0c008848b07aa039c06a83648c93004424583d501ce122423c80d5156e2afc55e82b506c9113e2278ae5089e2a8c23c80d5019e03242278011000a019430e80e714f240041ea8ae31fe63f0437e8ef5030e00c407d8105046a2ce42238ed71ede2a9404280b91f5a19c417f864896733fcc7e0801107aa039c23c8065091a15345868085017219b43b1865701ce01945498b51007a109c03b4ae3802229e480083d5089e1ad4073847901aa032400280650c3a1bf477a8187006203ec1388683088e3b5c7b78af7154a0214182864a8d0711e40328ae30d052b2e5658afe8d0711e406a80c900ca1a0c5768a9d010e0c1405c8f371ed529e606a80cf0192113c002861d0dfa3bd40c38031020a09c47e08b07046a14f453c848316422c9620b80e708f20354064806505aa1a0c5478085007a3b0253cc44f0dfa2c1c067861d019200140c3803101aa08d429e82711f82105c0738479002201941ea8b0d010a02e433686710ec61d5432b86f514f12c1e30e80d5019200140c3803104e203ec77a8b07164306ec5554b079f82039c23c8065161a2b8e04280b90ce21d543438aff00ca2aac565c305025929ee56d8f2914fd1bf60088ac8889f004400286250c3a0b0c53d82c30b561bf4008848b07aa122423c80cf0192039c161800500ca18742278abd010a0ae477a818701722a9407d86710eaa1a1c0968acb060a2bda37ec48b090a2d0c37e8ff30022122c1ea8479019e032407382c3000a18745718187006208d429e874f05a92b8e37e8ff30022122c1ea847901ce0b0c55a82b906c91bf624584851686004424583d508f2032416180050c3a2b8c0c3803104e21bf415c8b0385762bb237ec0e70df92b8e008848b07aa11e407382c315620aec1b24a7b9576022c78c8187004a041453d848b166529ee53d80d69597004400280650c3a2af477a8187154a00c407d812d05fe3eb253dc0f301f206b251ec6f10cad1bf61618364889f0044002861d157a113c58346838022001430e8abf1612113e7a0818687ab06ec5548ef515890d9654082d580ca021c32789d68023039c008425d89b2142a0bbc68306c905be76b855e8023004423e847b07aa3df4781401182de089c0bb816f04ba3fcc1808ae50372020c03280b90cde1d9435886911fe6004212ec17702de3c6a008c16f02d62c34803801082ef05dc58e816f82de001430e825d059e0e1c16a8f2b061e1bf216ac17705aa113c78442d59622)) (q (ReplayFast.packedGroup 6 0x152c56346d5933a2af403582cd000a291c03881ff046605440a482ff152919de0bc8abf026a3fcc564899d157a0ed423f82cd15762ad415c8005148e3ccc2268ac7082a19dc5568157157119de03581b501d62a622b5c56b14a905e60bc81350cee055c59482cd1f0d1ac621885548cef1d4409a444d857e152c2d34179889a05e409a444d826a11347ff8b428cb707fc111444d826a1d447f9844d161a0cdc32d8b4f0cee1a4605f80c309fd19de3108b4f00e2299a32dc6230c3a0144027867700aa29a423a88af11621124456444d826a267416686d50c4218941d4875103723fcc53c8f331e56030c245865b161626bc58b804f043219bc33887650eaa1a4435886f5089a169c4ce89af00e214f42a58a6d081601f2536c47b07ee16c459f4751921e3fb453946d58ea21b5409a8a7301ee0afc312862105d629dc1d347518daa04d415f8f848e9f0014527868314b2298415c847b00d60ed420a8f468dab2ccc5a78135057e243c07b82eb1fe61d3c536899d135e1d4436a4a6d857e3de24d7c06b16792676244900e8dab29d47f98f33017219bc3b286b10c4a18841d380f7057e3fcc799807105ce09cc1958fad03ee3f94585425b957200140ab8a46826b04d436a825b159126560468e9c8dab2b1409ac13515ca096c599430780da014c03e425b89162b7427f4135860e096c09a43d586ce0f5212dc25b165119fe243855e84b700147884135860e2d1412d80d1018a04d4183861d132a073433f826d05a20a3458e899d15fd19fe2e885c50652188431283a91f062c7456d81770372020c1c580e9135e112c5558067017219cc3a186d503722bfc58683051655096e1838b45026a0c1c12d8b1d132a19fc57f84ff011a187406a826d051a267611e8aea932b0c1c5a7467f9f6a0b4604686250c461874793826c84b704d41838f830372020c1688b1d0cfe29cc0368995011203bc06b84871e862c3419b89930cde1d94358825b03fa2bfa12dc0ef009e0224311825b04e602a42378ead0b622d424cac135060e188431283a9163a188c30e82a9161a265409a8307163a2c340fe80691f0606e4041899d0eca19bc10c499d866e020c358825b04ee29fa33fc1350c4218941d4865b121e3e0c33f8afa860f04d418382c91ef6188c312808d05921874136827104020ab4013800514da122c06b80ef133a2942536cb1715f608f4574499d800a3d9c526430795ea0c1a4cacacd14da29ba183c3071e462d0a473c1490651196e31286230c3a0aa45858b1715b229b453e4307860e3c8c57d4307826a0c1c32d8f2311cd264e23d8f5a91cf01a47c181b911ce2c2c19b81fd08f603d40418b1701da02e433787650d221ac412d82731e9a3c340c48a9101fe05ca473c6250c460aa42398b0b066e29f430e846111ce09dc58b465b826a0c1c7c1865b1e4619fe07780690372020c585833703fa086433787650d221ac412d82731e9a19fc0c4817302022aa210cc47b017203b410c467f81de18947a58f4c8cb71894311847303523c8c585833713390c1e791890e826b0c1c32d813514f62b922b5c157163d04d653d8b450c3a0c1c06880c50ad609c401a85c514f604d406980cb0b9a173c539867f0aae100c218880f885a129a2b5c307132617442e2880f065229ec09a8a73038602fc0658995009e100453883370b9a17142ab86230c3a2bfc5558b51060a266c1ea846f0ad610b44c74a8b874e0baa53dcaf5060d29de0ae8fbc94e3070c05f80cb000a1884527804f14cf13d403e8a4b89b2144a4cac6250c46187423981a914960cdc1ea8a67060a2b344ca8a6e94cf187454b899514cd292e5678aed14e22a74230818d060a228a4cec61d14fa2b644cac18d08c222b21eac61d133a26542248990826b0c1c0698ffd15ca0c1c0698ffd168a0c1c0698ffd0d6a17140d785d1101e0ca44c981c307aa2c4c2e285cd0abe3cf404180050c4618745318aff15562d0456d9007060a0404075899d132a266c09a84490a7e0fcc4c88b51131e10e423743d59e7a3d0c31184730c3a2bfc5558a7f07aa0c1423083371321264e18380d32055203e18380d31ffa07345a743d5810640545708adb08c203840228f50860f0f5456483d515ca0f5440783068cff03dc013801f080310cc03e43078372020c1ea84010cfe2d1404682bd0c3a09b413982711e8607dc12b8083155640545708b4102020c1a33fc5c507aa3cf47a1861d0802023415e82710062009c136827316263fbc2e889930cfd0f56200900909162b1420090090912122c599808307aa100404682bd0c3a09b4139827116263fbc7a18fe71f3e19fc5258b431fce3d0c0418b130c3a023415e827103ee09b41398fef1552040459e8ae914fa0c1e1da804508c2038404b8017060e199233fc0050cfe296a525c031004e17442e2899382920c8409d467f800a29345258a3f0576011423080e11e9e025a200c40107aa2cdc56443d58cfe2aec7f383d48cff3f9c53a44018cfe1004407c3ef101d22ae1828afe903b0c1457d480fa0162d3a200c67f15ca19fc5a2880f0cfe2b242e885c508020ca45a7881d09fd227644e83691155207619b861d103a264c4ca481d866e29cc40e899395fe0c14555481d8186033c2e285cd0abe188c30e899d1336112457f8b41132214fc239846f16a2013c755480f961a) (ReplayFast.packedGroup 6 0x101e0398406800b00147b0466f877e3b0a336c0531d5d198e0388e7a8c8b001452e4643800a29622c9c00514ad15be0028a508ad7001452744b1800a293222fc005149111660028a44889b0014523444b800a2952204c00514c10f562ce862c82e7020c07f818b02e50eae3a686be87471684152436586b23a4a181c0c10b59096e2d0846e843314cc1f641af80e610220cec1c309fd061e39186d682f30eac31483a282ef0c2405c861d05820e547e68382826b1d8c34740b981722c8c09a80b9163d04d609a8ef5017205dc0de85d10b8a0c8c0bc861d0116061c012803104660b345944179826a05ac2e885c51dea02e419189310c4205e431283a502ee06f4794862307aa11cc22c4177826a05e405c830902d617442e28ef5064624c43108625074a067458f867702ee3fcc53c4177826a05e405c8309033a05ac2e885c51dea0c8c49886210c4a0e940bb844b0cee06bc77f80d103920c0c10c8ad2835f22c40368ef50b9a17140188105046608dc0b180c1059a01f421d86b0833b04d4458806d01723bd4311825b017e01f41b2819d035e058a1b2c62308e5096e09a88b100da02e477a808b0c4a188c30e8f19030e04140d6816301de01f40d7c43708dd02e60bc8135000a02e40ab8a5b14aa021c0de8f19033206247948ef5000a29445228f69147e290415a80670376010c0d780930cc61d943378992835f001413982771f1a293a05cc135000a06bc05c8a5502ba2cc47cd813502d63e4456a8179161e2cbc0d980671fe629e478c818904b502e600280b914b605747e58b42817305e40d78ff314f204d405c815102ba0c0c1b280d10392407456c821983762c5c074838b00ce021c045861d043206140c48f1e8433019c038803101f608cc17f821902590d9623d83650899086634487430ce60862226cfcb15b10d9609a8f19031205e47f98a7901720c0c0dd8067010e0d94074838b1e3d0d9609a86251e3206b4077808b02f22c7403882cd06c90c0e04381791fe629e409a8ef508be0c0c23f844c88bf01ac226caa5133a2aaa05ccef5000a29447ab8a45149206ec1c5844d000a3bd45228067010e3c640c481d70d421d0c33980b908f213fc52f444d8392297a0d7c005035e3dd452a425b81d2021c4c985050c8619b20d7c0050b9e06bc7b98a5a835f04d40bc8ef50ba2171419486210c4a0ea40bb816b1262112c0d781511dea096c7c18087060606ec10c86710eaa1a1c22f81c90962062422680fd152112c60dd8ef504b620747b8445f9dea096c045861d1e32061c0c480fb089908660438218889b06ec33686710ec61d5434d8687025a0c145778acd1ebe1912181cef5152e2a7c0da80e9071602e433687630d36075c0c48aa903923c620d7c17702d624c422580871f063bd412d808b000a18745268a511eae2914524830503760e2c05c866d0ce21d8c3aa869b0d0e060c52081051e7606120c1c0fd025905e60bc8071026a3bd404585d10b8a18740c181bd030e00c47d68323073e3f7a0c1c179026a060c58f800514aa01c407b82bf089a3eb40188ae51dfe034c795418382f20afc7f98071026a3bd431285d10b8a188431181af074e0c8c0c1856f06030aac07982ea835f04d40bc807106063eb40188eff039202fc0d780d30c3a022c0c28b4303120afc7f98ef520060c04555806705d60e2456d847b010e03ac78f430382f20afc18180f708990c0e0bc8135000a296c1818a62889b0cac1754303800a29240da8087057e3fcc038808b0c3a2674226874f0a7a16bc11a80d30062061a0bcc13502f23bd42e885c5065200142b581bd1e3203e4794816b12623bd418181e907aa117c311847311562d1222fc61d0116061c012816b1262188c16180d708e6122c5a184598daa05da1eac6a515410c260028a5286070e7c0ab8177000a188c5268a5b148a0c14224847307a905e609a8179165e001452a808b0c4a18741818b13057a09c40188185035a054458f4303800a2954458806d01ee01f4205808715aa05ac7c881b315e63bd412d85d10b8a0ca44988459160a164c37e847b017219b433887630eaa1c043438b1f08f606cc0028a55147605440ae8a8d166203f4282812d025e125c18183090962117a33bc6f502ed05e609a817901ee022c312861d0cee2c4c15e8271006206140d68fa305d519de09a81790cee1ad43128621115e0e9c3a8817901ee22b2458c05111611d4607b8ef50c4a188c17682ab033a1d42456c08b0c3a0bac45680d11f1522c604586250c3a3e4a455c1771556112445583d4915f05e40a88ef50ea32d1455581bb15263bec07e8750915b189417582ed01a20a5c0d68f188ea3096c0438aab08f602e433887550d0e2b2a37ac44915421a941ea4677858604d40bc80f70c4a188433b8a8a8dab11241ea46a5860a2bc21eac3d5134519de7ba817884b7019c0348a9a82f33bd40458005149a296c5248a45057606d41828a63010e01a4002861d05861a0c23d80b90ce21d543528179045a07dc0fe8271149d05e61618a80826b04d40bc8abf1592267455e847f076a19dc12d8ff31e662aec55681b5133a2af40358ab505722adc07480b90ce21d5434386f50cda1d8c34d838b059a001452380710ba217143a881ff0daa08cc11a83230a7a07740a583f707f612f45604751956e0b3455785a70496)))) (q (q (q (ReplayFast.packedGroup 6 0x3a362cf862c9d07022404682a90546167c59f4e818996129a1adc089011604940d541ef86b6022404581ee9cf7176c1b78e8c8d971b2c19d4e658bce178c4014cb195661e1c19887e90faa13b465887bc867f096419f4cb18bce32162ed8cb08d971b2c3ad8abc9877145c2944b45811a2d1461d818d031e321261dcb4501120234607818b1875342e06380c5011e0e1c05c4cb19f522af20f7c1ef035131fe0f48125034930fe22484de985f022404581a895670d6c044808b03d206a2498c0c5005604ea19fc08d01160cfc559893096a31c8c366474b8e961ad25a7c6b50e26149a5a2c089011a022c6178d0b032231fa5a1c2a91683031c05d82ea967f006c0168224967b00ec03b8fe90e651cb6396877a9677031c05d82e69673194c35a4b37831e30fa59ac2c5040e08d2599c2bf16552cc602d80a8896f16e42de84b6841b083410785d8965f17641078ed0965b02141588674965707fc11a4a69876e29a2592c1010db52c8e73085051add2c860e3834702fd2c7e2f48630963b070406b4b1981f22c5e0e180d6962712242034b11857a0b9a587cc6900863292586ce950bfd2c2e230845d182d2c267d48e80960f16cc329875e95172a2c1fa4b059f32138236cc6d90cbd2c0e02581189603023416380d695ff0b2c11946db80ce1b6a57ec06115f714cc1124af980c200da57bc5210bf21762579c5390b3a167c0564aef81aa030c11a801f00f92bb60e2810b02752bae2cb836104ae0d2252bc71f0efe1c743918595068b16e431742ed87060d1452b42e585da03041724ae986ea0bcc1a44607814606b2287c57b0aee261a1d6c3310c7617dc0f983a7075a0b041c381cf0a1e136c769450f83e618ec303850e95cf14542944ae38c7618b2570c10502fd2b7e1ee84ae95bb174c29a4adb858e0e1256cc48b0b592b56198861695a3149c392873a959f184c2e38536959b0d9c19e4acb8ece2b1e3848598958b0f842574ac18bc22af62bd85fe95771ad4391859a957304a42564ab78a3e147401b419589e20652558c5c70a712abe04380850b3107b60f681e301ad2ab609284a895570b741404aa986aa18b2553c3530c592a96100826a953f021c0428a9e95471d6c39d4aa19f5218020cac083010207540ca4a9f8a2e166a54ec62b08dd2a6e1db84291d911a760eb869d01252a6602d80a6952f01741124a959d3e1bca546ca8d17a52a4e021806701ba2a440c186619df21982548c19101252a3e15a838b06e5118e06f8463008e025a546c2b517d12a2e51e8076950f013c0534a81838a042c0bf4a7f8b4211d253ec0c3018216aa53dc0930d3a076253bc0f714eb01547564a7183760c140964a6f81c2011c233809694db014c21d807c8aa311f4732454f8066041c08481af0a9e15442ec43c387860f042ec4a5b81f2296a534c42b0805299e03781cb01ad0e761ce862c94c700ec210846700ee29867f4809494af0e0c1c2835714ad297e16182e294bb0b0c1734a5b87360baa52cc38514af0bcc7684a55872a294e16082ea9493073c5244a518a0a125a527c3b107e9040e081813a8d3b3a7c34e4a4d890e06ba524c2cf1961291e2438406948b0edc520c4871d9128fe23380949477063c08c49af8a0a07624c9c12f1e2e08b214fc2a1053e18b2498cf590ecd22c61db8ec8915f00d41f648ad8dae116c1e748ab9df219e240ec2cf0b591dde0e784f68ee70edc0d74771804e087a3b7c3b107ed0a9e24480d685470a9c31582a28edb1c0424b476b83ae1d7434f476580861d923b4c53304411d9604987638cca1d7633e81188eab187c371838e877b0ef41dd85d8864f0b3c1c2431f863e172c19342d588fe0b523a9c0851fc91d4607390108e9f0aec59a474d81023faa3a1c5611da91cf607c8eb4830706cc0c1440180e6100239bc1b320251cd623e8a868e67020456f4731884a3b2a03bc06500ed14ae2ee852a8a5b177429640978102025a1fbc06b07ed024e040809287eb01ac1fa43fb80d60fea1fcc06b07f108b6034822c825f019c097413180ce04c2099c067026504b6033812c812b020404a45ff8bb617fa301c5db0c0514be2ee852e8a4f177429345298bba14a2396c75d0ea51cae3ae87328d8b1d7436247258eba1caa35fc76b0d7d1aee3b586ba802f1d5400b47118eaa1c4233ec7550cf91b963b18b188dc71b9437146cf8dca1b3a361c6e50d851ab637286ac8d331b9434c471f8e4a1c7a37fc7250dfd1a5e39286968e471d3439e47158e9a1cd2389c74d0e591c263bb87368dfb1ddc39846d98db21c5237ac6d90e111bbe36c86ee8dd31d0c38946a18e861a8236bc7650dd1187e3b9861e8dab1dc430f46bf8ed2187a35ac76f0c3d191e3b6861e802f191c00b46b1866e06e415c83728d4b04040338f3082e706c40b9468f80e23eb2344c5f51ddd1a1e0468edc8cef018475640ad811202b2054c089015108ce038823288a7023c2294457811e115a11dc071047508de0388236846b01c411a423980e208e2138c08d04e109a6046826884d70234135426d811a09b2339c08d1d3509be046826e869718741a5440380e6100a09dc06f0275029e04480a6814b022405240ab811202aa03ec06d00f90d4630e8350869b18741a643498c3a0d22338c08b1d050606045818082ff022c0bf418581160612202c0730809) (ReplayFast.packedGroup 6 0x55643684b7094a1c2c20b806d02aa10345eb415590da055425b486d8e16105c06780cb00da21b427e8bfa8e172dac25b8b630e1601cc0aa885496e30d743d64b6b896e2d8c039806d02aa2f625b1c0cf019601cc43684f71cd11c2e24a82ed10e61c2c25b486d892a0bb443688728e171c2c436c4c110a51c2e252886900e601b40138bf30a56157411f870a90d301cc0388f351bb91c2e2128dac8a5710942138e6a896f102c039807100da00a400c8b6319322dbc4368427196612dc1f685330e1512de24a8b6300e601b45b784271966328c2128caf0c2214ac439842110da01c464c83e510a612dc434470b847e3242295cb6316d512de2f285fd0eb21d5c394870b096e08fc2954b6b80e601b45b78425099e32ba5b1c41700da2dac5b98b6302b6104c5b84b7380da01bc0e98161099e01b47938b729df71bdc7a28ec71e92002c0974ed58a3614da5dfcf11177d3ae62c8858f0a3614e2719c0cd017a16442cf82e69a231454293455d8a662a5a2acc55d0b8e1562676c5331da933560c88762986730cc688818f187930ce0c8818b186532a62d080a308ed2c960db8b248ec71d8c04a4ba189fa2e825c6c07300de01b45c6841517110bb626a82ec96db010403b83cf0dae1962436c07310da105c2108ca890db01cc0368b6f081a2db242ac4170842389a3fac5f7065a1e2a1a1c07300da2fec20b8e6885db3c9c176807100da00640138bfb1bc208fc1238e3d1b6639cc197886d04490bb6039807100de0bb431d8ee706623c9c6e886171c6633b42fa87f485db21542fb80cd019601c4037806d065e059c18f83251d720e0c1a182ec90ab01cc036885519aa110c2c28f328feb12cc3fa4cd590aa033405e807300da00640138cd5044a1f1c2098425175608f41758bca9bbf0b7c1c94cd580e601b443687310fe608ac41e85f51ddd21b62c08efb092a21b2664c4b3199121562fd80cd017a01cc038806f00da00640138cd50886161c11282eb1bbe3cdc5be8bb50966215279bcddf08fa3cd4038806f01ce3cdc66484b3098e1ba47654f3780e201bc124803f199e01dc259865d0dd2131a6efc07300e201b45dc8d859b0a09246de4cd59e6a033c065807300e2335427b8dde99ab033c065807100de20e425984f719a93cd6039807100da104c2128bb89df716042c38efa8fdf0b7c3f74f338f7208ac3ef4f31847a08fc5e64f2f87620f32794c6590dae0f32436c7fd045621b242ac2df10451fd642a822b0fe93c9e06780cb09f937966f28e6f0a7e39da791c0cf019a01cc03885f51e4316ac2ae4aa98c3a2aa278fc3891e153c6e1b48ee51e330e3478bc6e30f013c4611e8bd08c0f0d743034f0b819a02f41754f03848608fc6c74efb8fe608ac41e4eef80e601c476ec51b0ab53b5600c802704493b2e32e86f7082e409a547c1b5151d3b0e2e985d704213b061aa834a9d6b0084014802f006a39fc2554eaf8912100a756c54d16550c0e06183029d570ee42294e65841608ca6f5c3570c590f1e1e385d8997b0adc1164c7f821e04ea614c0ef00f92ba635a87230b292b46391871c95870d4c5744ab380e208d401680d6954f1d6439485269263187455348878bc617f2433c4af093a0fb241fc5f70b1a184a40ac4d11dd1204e28b85268f83070458047398f8216f42dd87390b29203611382cf0b4d1f0652b87c0900b146c40247e18c4e11da3eac51715a216523e0c4e909bd1ef61ae85a101460aa23d0c369071d1aae02d80ac84a309443de43ad874a0b4c2d9425183de094431d83591a163a3412880c70f8207bc1ac8cb10192031435583ad0fa91aae31d878b0c2e13442c642518f42031c0f7835919620324044808d101a162c2cf85a905520aac1698213018e00b411982511102201c1158dd484a339942ff875f0d561ef412887e0901b1e840638cb1019216a472347f98e4a1d223dbc56d11011e862bd87a10ac232c42be856d110220fc26e8ebc8f431f0465880c9018e03143d085f5070e15ec403836f0b5638923d0c57b196215843c581ef0aee15f443e88430b3e146c7ea479b8bea1e2e31d86148d9718ec19fc4d50c2d07be19f86cb103e1fb42f38abd03de176c7d441ef8f3620540f7878b09da204a3cdc4e910251e1e6f58c6904ee37f2365c33f0fda32c431d87a10d961e1c30a879b10321e9406480c701760b9c16d822b0b5237123cdc8150b0a125440647878192031c2fa84f50b5e3912365c4cd196218ec49880c7018a3af430b85c9070e07cc0bc816714ee129a19fccb10f0e1fe431e833f099a185c06480c7018a17d42d7838706de389219fc7f90f0e1b2c43387b703de1e6c178817109da0cfc44348058b0614d2400c2170a5d1fee230845d18511fe63c38cb10192031c06287d589ee0e1c1b78e208f43031c3c4c02d04651e1e3c387fb0112022c3d08c7f0f111e860b8880109d20324062808b09ee1fe47f1871f15861b523c3ccb10ff607bc3c481710faa1e82365ccb10d962acc3c387890ff605c43eac08d0116349c12c88048f0f24c46588ab30f0e1f542ed80c7005a022c276817105e232f430f86cf06760c141198d208f0b112473c46cb9962031c044802d01161eac11987850f420bc42f38931011605c465e8d21060a1b2a3c2cc7f0f093a762f08c849d3715cc55e85170eb21ca429384651909)) (q (ReplayFast.packedGroup 6 0x73c193418380ce060a200c0f70801290e31c8eb68c83020c0438abf010a2ad43208ac8941b18740c280331e2a034c80f81c7017123e60e4811090e7013c6144673858a19ca436c61d1a1521a62de84e490ab122c16480d690a7121c54d47fd83fe08ca3f1c2f306411f4631387fc8d731f443e486b909221f3235cc7e30d711ff625385c90c2d1f8e2d082db0f391f5e2f5862e8fa302143e987d70f9a1f4438e872310a51f463e987d70f9a13ac041808709ca126c3e847d78ffa1f5c3e984cb0106021c2ce8ee90fba1f8c24c8a9f0e7e1c7c27348539d321f8a3fec7d3010e214c38e87fc90a71c8c24987cd0b3a1f7454f87e28ffb39e43e847f98b92184a35cc7e30ff21e740438081010a0a0456386b88ff3167c3ee87e3153e15dc78787470b651eb615f82388f2300c400e82248f070c3411b477183fe08da3b5c5d50ab51d0e05b83f88e63175c19246c580a62a0a343c10302d119a60fe8cbc8b7f19a459b8d128b4f17e428d855489f713ec3a145a581ee0baa295c4fb0e622ff227dc4170a5510562be857b14190f2e3fc85b28223044477e43a181de2a1a111c20104450e7e2ec83bd070f148c01b43438bc223e43174341870e0e141a98ed0861715247574269840e1a1a0cfcd8504863c9a0aac48309f504564448217112d018e2d280d50b4d0126318877b0d8a1cac18585bf0a8500a615f8234802f0d0c037806d073e0f2c00b8029082e056c5bc4029802e105c0aa839f00de01b40148b550322074c02484cf022a06b4799402980da0e7c0378a43099e12ec22c83cb002e0554205876b082a2e3424a861116e621cc5c0802900c61e440c98fa90c0500a65c6806d00de01c45be840b005200641f68533047a2dea031c06d073e01bc20583cb099e2e34308845916e62e0424a80a305b61eb2024c39f002e01241e484111bb901261e584cf02b601bc036839f002e105c5bc8b8700da0e7c037807116fa0f2c00b815508fa2e3424a80eb19da2dec02481f904d22e04159834116aa067c0318b7706ba062c3c84341892a05540c8827b16e23cca134c62b00de01b422c83a080c709a405e806f00da018c00c819f015202945bb846b034603fc5c58b79076a06c478e4269819a01bc0368027010a02040418b7f16aa2ddc148834104d11dae20b8ddc896b066c05343f18c5e3a2c300439f86860e7c1f8806d00e2033c0658bbd099e13f21f8c343099e0fc41a183cb02b60e7c03680cf01962e821f8c017092a214c25a801702aa0d0c20a84bb092a0bb443985fd0ec21b8c3c180eb036603f4031877107e21dac16f81dc8ee30bb443982bb19211dae07581b308fa0fc432581dd060a0e323aec1ad03011cce7ec86b716590fc634f869b1e721b941f8812e8d67064434ec0dd0d3919a60c8818b186d0d0e00b8413068512de36f846d8eb63e721a1c0cf019613fc1a143cb96c60e7c0368017082a12dc038806f17ba141c24a82ed10e60f2c3fe831f06c232421e5c2ed10e601b40378b8300e22edc1828c90873f105c00b437380de059200bc0731dd6005c42a8eeb00e6005c1b984271c690dce03980171dd601c46e58019004e08fc57d8da0802f005c775807306e60e7c651839f10d23baa1cfc15b002d0dce1cf8f0a8433068c31640179dd60554039846d1aba1dac6ab801710da0a74697401780e601c46a8803d187a036c00b82190cca024c1398771047e352210cc01700e601bc66280fd007a1d7200bc073187a01bc66280fd00e2354401e80cd019602f40128189186605fc19a82191ace06ec15d830514e21a2c11f81871a920dcc1c482e304e60a1400b8d5284330094065817f066a033405e8073072a2c846a9900d002f01c40398d5103fa0adc06d80810816018c01480191fb21acc35b80170cd208fc39982471a92116c1e58d75043235aa3b5ceeb08da01cc03882431aa111b6775807300e201bc236876b1a4606cc669824319c1348e775815501c600f4039807100de12540ec869f0cfa348c1218cff19a5348e039806f19c233fe07e81188ed72d8c20581551dd611b4213842519fe03f478f876a99ff01cc036864300de33f46918cfe8ed7038c01e81b30ed5348e3088b7288db05540c48eeb0842348c2364d2f80e601b432183a09a47032c012818088db062c0c4807300da190c05e8071003230cc6918d311a7a029c23683a1048634ba79ac4cf0a253cce24a879096c7055408a806f00da057a0cfc0cb017a009400c819f16c60292793c23f1b291dc600c87709e23064406e80949dd701b40398eeb17e928ee0218a3a9dd7033c06584fe9cd717242544cd58086037466a4e338ba612b2705c2ed10e53776037806d081a2e1a659c27b012d2fde28d8534979b1d7c3014b739c660e86785839d87420e725b5c369163d1c2e1ab81808abb053c28644b780e62dac20b8bcc82ab157420b84b702aa1c2c2ae8bf7084a01cc5b98e3097ef18f45fb841700e63c2c651c4251c152fde20b8869848621a25e6c4251c6115763858155096e01cc03680270e862dac5e68bf310d22fdc20e8beb0aba2eac5b9863d1e16326611e8bca979b2dac039806d0e86009c2098bfd081a2fb42ae8bad16e601c40368bbb0c7a3c2c11e8bcc99233bac7ce4b73829e144a5b5c07300da2f642098bda96c70d540bf486d819a02f4173470b899e) (ReplayFast.packedGroup 6 0x145c7c3849b0e59099e2ee835716fe3c54174901504cd170e2f585ed12350ba628b85dd119e231c46685ed0b862a0a133cf571da22b6c13380bf01a60ba42d58e169e2b145c2ee893b122a24e42f68ee50b87126c3bc8f0f0b863c5480750158bae404e092901189aa12a2807c5170b2d2dfe4bb8b7f09d23c12597c61d165e3d5a1c6d007071917c628c85438be208ac2a1500d87ba3e92805c485078e407a804cad10b290a9e03982a69b4317746d049f5892627d2803c6530dc1400e223846e921b24346144ffb8b661d1c7fd8744a003120c22a4fff85b616ca7fec447079211ba7fdcf0f1d123c7a7fbc71709c13af626e83311d7923ce2be88f29feb016c0d54fef865e18627f6c14f0c2d2b6e7688adb06953fae16e85b291d70b6c16f88ea9fd30b6478d4fe780c637fa575c7470e8a3c3c744862f0c6a16e45754fe58906114a78ac2571e2930de224846904f230dc26f40498bda012276fc0c51dbd3f7e044808f08e53f7617d83489fab022c06280c7070a3f2a7e9c08b005a3d5a0bcc17907c20f941ccc3991f1b124c7c1c495128d30f67718b310355130e61e84c3097a25ba61ec955097e2522573c979097e259256ec5190b2d05e67bd81788af3129c3138adc873325c44b3895b12fe3d6c2248f8282f304940bc434392e2256c748897e82f305e47d284af09760d0c7e68399131a25e44b1844918790e662ed8ae686870d0c4c08579129905e67c6863f1f1a16741ab812503d212bc25681ad034e174c2eb809b1f4e14d4536817915da057c7fd8399069105e6195817886870d0c4c04fcd89de13a44ac4fcb86960d3404682fa9f87022c046834c9f830d5c17d803702fa3d5a35ec2dd0d7935a62828d6885f70be417d80369f7f079c0d680ef02c13ef633d8ff69f6f04941ab81ab1eae3b8c00f80a89f6b0b741c64fb38ece1c5c7484faf88921ce2503c495140d3c7e28c8aeb163d16ee2dd83610b2e3a3c12b8f1e9f5b160430c4fa98c761a227b0c4bb1ec13e9609284d3095d3e8e0b5834a9f3f172425086129f373c643184f3786ea3cda7bcc7751f392b2e22484eb15961ad43b382570e463a247bc8348971b17843ba8abc82f33adc561837503362e3415e81789f332c1c7ce4f699ed21d9a7c9c55b0aae3e462448ec89dbf03440e78ede99a716746694f8d8b3a37aa7c5c3611ebd3e1e2f6862e9f0b12fc1a14f838936295c26f4f7d8406087a7bcc3611ef13d7e2fb82f306ae3d7a35ec3570d7a1b7c1c6839306c2074c1a481ad04ae02441404f7b89aa3d827bcc5950b7218c27bac4dd1d753dce36e83929ebf0d241348f5e873f187401b82f9073d3dc631d89309c2f0b7470b4f6f8772115a7b5c5e91ed33a243174f6780ae02927b0c125095d3d7e19787e2945f0da47c74a1b945e13ac2748a1a945f28bc2778a169ebb049425648c588d612ba460c8c1145e13b446248c189d213c44604f5b92b613ac4b84f5984d20d227a6c5d30b923d327abced106960b1c1354f5192e613a44bd48959ea2225427689709ea313a427888929e9f27b44f784eb13f927b627484ef13d922de50c84eb145522d645a84e9116d3d36118855e9e970f245864f479d2a17f27a0c4d309513cfe2fc839e9e7b3cf44ad84f311293cf627784f111210176030805d09593cee30e82f30bee17625c6cb8d04d53cde19587e28ca319442ff4b0d961a204a5c6c51f17193cce119855a9e4f0e4c25d81d30a193c7e0b5834c9e3b03c40524f1585de3b4252cc18114b20d32788c2f315860dd42fb832d04d20c82775c22b0a891bf637e87568a8314642a04ecb85e617e41924deb8c3a37aa1e3c3c5078d3ade1a982f306ea0d2a757c0170fe53a2e02c80a695ef18741798af694b3060452c4ddd837a07041a64da18a2e3616102852895d3145c5744d758bea157a6b5c0c3203d359e2f58f069aaf034c1c24ab987ce2ae2571c35915c51cee39d87251025354e26a84a69aa3176c2ee89869a93005c4204821802e208229dceb90a752b262f28ac89a7b0af41384d31806200cc13880d5203d342e06880d31a1534be16381c70705348e31c862c9a273edc300486983c2035a3bfc71f0efe18ba2dac8690b6a16dc2cd8abb95a21392434c76715761c5c4344d0b84e215a601a901e88db15a4614846d0ef5221e2b4888699db15e42fe4cd387be2012085c1c50216060265ec369124932ce2b985b299470d843184c918eb217fa61ec73912f130de2de8aba97bb160428d8bdc97ef16045fb4c298bd218ba543ca870b6608f42a14bdd8bea1552295c93506d2245a27dc4fb0a551a1e34381668a830fcc2a04ba18ae60d0a5c6c2010a712e2e2af85570b0a3b225c3c4d70a152e0e030847696ff3e3c4b643e987d22de610e8538965b17b41b48b2c96ef1afc3ac8f9c96e715a41a147c7802e1f1a5b8c2bd05d52d8e3ac85fc95472a8c2cc4b218bba2c825aac5750a4d2cde10382c504e12cb611580489643145c55d4ae78bc22a82564c4bf154129ee06e8a7a958f039c765454f8912153a16ac0e705a928ee07f8a3a808b01146594a3f81c228fa548c0431521139e24d84e6957f13a42714a6381c2298a3a9c2b90ea51d3601d874c8f0708243c141558392055255ac1c903012a7e0218f1095370b0c75446cb86621b2a543c56315cd2a0e1b48ee494e3))) (q (q (ReplayFast.packedGroup 6 0x28dc6e0824f177928de1228247179d27861668234936327841b789b094670d9c3198fd1067928c6124823d176d28a65ef8dfd0486374a50fc1ad0356078477e4a13814611ca4d3c367134d282670f8df9071635824facdb91e062f124cfc36906ce267a083c10702121762396c5e10e59242e2c085f50ab521a60f3886891af07041c146038c0636e41238bc4916f0cbc190488385be3c6a420c367163d1af603780cb07060c7a301c245049e2eda2c4c91506de24a2296c22b122512e616f874a841f0b7c4a241ed813612ec2c4809b097605e425c852d0d7a026c25d81ed0a5a083c4c6452d8136180c296420f82f20bcc107452d82f2026c25d84b903da0bcc1ab884105e6026c25d852c907f074c28947b5890e110a0f6c09b097607b40bc84b90c061af64a984c112d9180e2f084bb0ae604947a584ae83db026c301898d097605e41ab81ed09722102301c09b097605e41ab861d1a4607ac509409b82f2026c267858982f218f4770409b8136175c4fa8aac813727d404d85730b12250c46b86bd0c0516262b98517024a12bc30183c9154d12e61ee8ee9095e127425c862708ee11bc0d086a90a1912e6289850b03421aa423841e384ae242a04dc83f05e6078c2ee83570136220c41f82f30136078c2ee8357116d05ee2e484a6813720fc17983571fa6078c4fa8179024a40340f584a9095e069c0d687b5093212741f3817b01363f0428684ff120e122c7a6858900fa058427d812b09722822509c6270a2522de4bc8acb12c520fe4fa81e3066620fc45b84ff0916390241fc179107e1432505c49d13ef0f5c253483f83d605e20f6c3570bae129c7748ab907ae35247ea82fa83c740540bc863913ea07b40f1452d82f2083e31c81ed9ebe144c0bc83570c3a348c2d1837906f618e42fb8617061e3f4c29686390ba6083c41f87c703da142c24584871ae9083e31c83dd170e12bc483814d087d078e0bc863906ae187469189f50b46078c285817b09fe03542458487070a144c1a4819904d209ac25484af041e0f747cf8d750b1927d626781789217111c2cd4909818202fc1c24883946628a44848a1e9083251446c890b12a91ed644188330f6a242c42041e382f20d5c56d8edf03c614424f6c1eb0a25277e28b8594868b12141a242c185820e12328c5e50ca127265838602921715d416e8aeb0b650f2e10b83ca921313ac48548b786ae05ec76f462f9fee1d9a25cc5eb097218ba396c5eb0bda2722300c5f50c72135c77644c38bd6126c582862e868718e426b851284cf18e426d8ad482f305e41338343098628dc4ef872d116e288c26086008e5b05e41a18267098628dc1f8c5e107e118068068a0a898718041a1817913be13a439689cd158609a42618a211e6e12fc2fc8b7314611cb626189df068605e42f384e9144212fc1f8460189860d0c0bc872d09860d0c0bc89df09d227fc4848a210bc212fc30086bd8eb6049435e49df9d3a130a396c2f31ea21cb44b448f58bb62b22396c4bf11e9130e0bc834304ce261a1a1c4c312fe0d0c2eb872d09762ab24e1c59515a2138a4e0c4eb1f65255e2e9849d1f250e1e29083869217126c36a8d670e3e1c361b08fa309c10d0e485870d098617744b38971093613044a6900d1eb63edc0b58ea10685242e261897f0e5b1c3426188d112ce1794396470d8986099c4c044b98e1a12e22ddc5731ef114b62548199165d130e48585bb097e23344b6890b0b7627041338517097e13a42ee84c31ec240341e486d50c8e255c37f871f0e4a30dc29645bb9382242c2f084e90b75238647085289383242c1338ae71741242e48582670bba26344b7849b1d4a258c806849512a9242e1338978920715842ab48f58bb62c2449048e18e262f3239dc73b201d1dfe0fe873385621cca396c2170ae619562fe8e95187516ee2ee8aa084cf16ec133817912f516ee13385bb12fd170e1798f590fc50f2e2bb82df079630ea2ddc26711a216ec78882170b8619522ddc2670e5a3d7c1b0893d11a216ec7c789668e5b24f446882dd1e36247a1a2c08f13bd099e1a282668cab15dc31786359eaa30ea1a2c6cb0b92404a174c3450b2d099e0bc826705d225cc4ae8faf130916ee16c8f1885d3099c174863509d217741ab85bb0d7e1de45418493142627047c58f8e8c6b099c1748fcd11c10ba61ab89ed0bba0ba44fa85bb89d2177435f87670ef21c5c38485170c6a16ec317450385be15dc2d943918dba3f5a133c39104ce05ac32a81790a0625a232ac17912e50e46133816b0efe17741c8872d09d2140c78286548e5b240c48585eb0a2e18bc3bc87291ef640341e48b5511e90e462ee839109d21cb21c8c2dd11c225dc1c885eb12c923862ee86bf0ef22a0c3eb89c31ebe0d8431a477f8bba1dfc274893a8eff0ba4396c7670e2e3a3c24c901285d33c141744655950618d47c588e08a0717ac3bf8fe2872313a41ab862f0ef21e0478786e3201e095c24a850307220d841b48f5f069226dc2eb881485d31f5c4fb426784ce13d41ab817905d10bbe2f58f6885d324fc46989691ea217ac16e862f0ef21afc58a8b4d1dc6297a133c4f50bba099c2fb832f1ebe0d847bd84d516fe0f2430c856110261954393426786ae099c1b0834b069a0bbc17c826b057a0b243968cbd1c2e0ba2396c5c30bba24ec4a189151272) (ReplayFast.packedGroup 6 0x9d45ad436384ee09e45d341ef8fd21ec41b181ef0ac21e9440185af105d200e063802d0a3617d479947a58f620d8c40388030b5f031c06485af0f4a2fe2401c0c7019216bc401836917d1201e06480c70b562f723d2c53f04750d8e1b1881f0f4a0d9c81990371cb11e9640f8561100e032406380c50112023440c86270c5218e415484fd0b56385c3d248198ac2201c05d801b00fa13742b686130bea2062403c08d01160d345e1862b0c52201a40fc1ef0f89201e05d801b005a01f426e821f159d0d8e0f78363106907be044808d102e07bc2cf835905510d8e4038561071221b440f836310d521b601180c5019202ec063878910da0234045835117860ccc2eb85cb1efa321a435c3890046031406480bb018e1e242b0884911020ccc4ee48498176008c06280c9018e1e242d585588f6340ec43587b117491dae2e5876a8f63032406380c5004602ec044801b011a00b4045856100fa1e2426e8ebd070a0bac42485cb0bea21bc1a8815702a2069411287b1168a1e542b387929093158405d801b00fa137404780891e823c84424861290df023c2fa80890ac23b4c30d88499092189c239486ba07615845d288618bee02ec00d807d09ba3fba424c84b10c2158c42448618ac621ac43d8faf10bd212e437887f10c23ebc425480b86621e2a11dc0c7019216b411d47ed866e202c1b487ec8477031c016823b178140ee81b903318053c8606480c71e4140e60c681d8902f023404588169787023404583550699205e1a9834c8f63022404682a30aee21ec3d88259102d2e962bb887c96b32d645d2827b178540de06480c509fd40d617582a2a067032406385aaa063134456f42fd806a00cc17e502f8b3a14d2719c3e51c66037a7a3cf47102540b623b84730792111c3ea48b5916a13c427689fca0570f7423b4b798b3e0fac5bc5029855603cc05350278a3e086c06f502587ca32a2811c4f10d7d40760a38322a037405c2ab413181fa04c280ac97b042e234251eca3d10711b9e37383d0a01f1bc43734e9983762b2a55dc0e71515270e07784428b7b270c2248e990b7a2aea4e1c44909d6270a31ac6350c613fde6e98cef060a388a5e6c2d317993f8e10b8c3a9fab0f1480f4107820e00da7e6c5d90abe082c7e64fd384ca0d3a457c01f115d3f36165831704653f0602b80ac9f77146c2ce8f3f87ca14d26e1c59f0a6d36261f284a69633122c58c4bbf94623cfa5d8cd89177e2ec26c4cd89048608fc6ce4d899b1209246e14b8980ca019c0358b889f7311f47074fb7806a00b4013801f06ae3f726e0c04f1b813ece56183b901713c5e02f84a6987f126c61f4e7d8bce2af24eece1b0a7e371a4d6c9dd06de26b2644c1ff063a2bfa138c2c904e11b1e73e83630d8d321e6438da71bfa08f46e94c87990e092c1208db8990f363c1228d808f433c5c3d04c8199023062641cc1d190606346444c81990e06346404a398af628e27d3c217130d231e4908217118d3df60298f7c947315dc2b68a388f131e2406b4fa3807e01da7cdc02f07d93e66080812e952f080c54b4f958d22035a77dc1b31df53e2e103854b046932fe0da8cbe9ef328342264a6794ce059a7b2c2bb0dc93d8625984c49ebf0ed423f83f69eb700ec03b4f59839a31fa7aacdcb060a386a7a8c6ef0cd53d360298225043e167c29a4f4b8c72144a4d7c0eb135d35a66b48e529e33229c11588c297ef146c7ca42c5840e0b141194b1f81ee3eea240c481077e06ba528cb1f05be3c6227cc2c315ae13e2480c41314a123fe1dc8fe491fb0b3411c48f391e615ec48048f391e615b42bb88ff11fa1a241f0862717ed0eb61b0874707591c5638a877c979b145c3898723179a14a27a0c63909ae184a78ac26302f1382e0de817e94d3082c11b48518a9a29a241cc47f076a0fd2330ca9f0cc2060a176c83905da12ec1f8483985da0fc417685db1c16005c039806d097e20e442884e91e2a2dda176c2ed0fc93c562b084429e2305c47f14f03824a3d0277dc0e303ae3d9403b432580e201bc2ea85c706492f36807821304ae0a92194c07300e201bc2fc8bcd0baa0ca2485c51b00e601c44854e0b971a382a543c5150ef21dec3be87290e56194c5434eed8af60b6c7cc480587c22012563c47d158d29fe0518a7e87d316841f440df8b3a3e9a022c0df00892a4606e8a90977b167c5de4e878bee3a1a325c0670c953b8e31e8fb89dc3019c77d4a8b8842010403b4737958e105c76387370026000c5454b2581062c9276fc5dd0d7d3a9627586469d43084c12b82a296330b0c58c4e9586ce3e6a23ac089011e11d26e0c0ef015135d628e83db0a69359e1b3892a9a9317542e383228d3b010c0da869c986f073c1c14bcd8bf2156a47ac4ef11e92ef628f821b0a6d2e860de8efc85ef0bdc77e448d89ea12325bfc03702fa3f2a5b9c1c115b509fe12c827e96ab01f40b04b2f87ca11da584c3db093a12b2582c08b011a3b42575c62903592b460478ad095cf0da41b388da950b2a1405c4a3f808e28fa56ac1c71df92b461dc8036959703f40974ac9858e09c2561d01f0171114e1e284529573133c2574aa7859608d2550c367071d26c62fc8a310bb1267e4cf89b094bf0d9c4c749f593ea2ea47818d80821f043c2ec4a3185ea297a35ec071019a1af24faca3113e9297e17b8036946f)) (q (ReplayFast.packedGroup 6 0x3022117c22f18420a141178c21105e308c1178c21004601b401fc87b058600fc06b428581ee20ba126cc1118160af4142422f984608bc60c8433061616fc60f422f845e30443ae87b7180a207c604887f101e061e23e81b3082612cc0c3800f0499061e2098186861f10cc2a68aef080d08be40f8c0910c2308c40f8c0910f610040eb8c19045e306a0ebc4850586213a0bfc17f180d061e0d984b3101500e623e840d0edd000e60980390006304201cc2b9010a0c7407182ff00e20194012887b049e09246098c211816061c0ff847903ae00e403b830f182e018418a403988f201c401280390082305c18acad110a2306c23f8c1883af0e2c32b81d70da20cd4547430f8816104460c8c1f0a9a291a0ebc02510f6195c32e86d10d421ac40eb884b180d0c363d68c1300070bfc189830f062a0c3460280031829200e166854b15651ece1db87b28057120c75f4025983e00ac401802510f60ef47ca480390f6035440148e584862d4a401c4ff183d154e760826906a10ef6611803f8916307a001c1bb00ce21fc001803f0cae3d8c3788ef9025a004c611899d183211f439a88430a7a200a01fc87f14ca2a2c60b83bd00ee102c20b8427183230842a68404800706ec0038003007e04b4605868d16661bec29e87350aa5237660a81bb180a06d40a28c088803122443d82c3109e006c0118401184120de071807690173b841fa45bf80421004608875d103e302407483bf1836021c1db8c17078200cc43d84710b7e11ec4058c1d0a0a107424b88370e021b9442481b3036230546028c07148e04ec57b8ad490ff039c075887e91031034527487f9812207c5a9487d8a96308a43dcaf518450a1614282e690ef072c09d486f83fe2bea436ce7f0bb121ae1668c22801b002c0068992830f0e2c372869b0cea061c17f8313151e1ac46028335180e192c0eb80fb10950c760d981b5180a0c7460a45538aa63062087c31d0276043408745538aa6308a430c01b011e02ec0118c1b184201f4219822f1831213e03680f701ad212e0c4817e909306d415a86e49087021415c8f4886070ef457c422f845e03ac035847b010e01b44218c110eba0c0c7a481b50362305460f8c070116308c53e8a48908701b407b8c1f108606d40d88c15180e022c5248c22908729dc58580f7101e03ac035847b010e141448087010e0e1b9435082af20320772181c30303661edc60243038eba01ac043847b01d61b9438083b51e8a0fdc29e880b01d611ec60e8901161610e4171830318451d7615782b10566303c6068f8b184508be209880e841308bc104820703fe0a8c1aa834914b60824103834f00620d543ae4835872a304a417c5b11821207e0ab8c129033120c7ea4817885a0b8a407cc1d1017057460947ed8fda304a401cb35181d1fb60a28c0903622bb460347b78292304a3d9c42b061502661ae809903591ec62548aad15c11ebe206841717d91eae2828d4c8f4b14146a247a18f4226ac1b789da8f430da41b389988f2b26b41b4836713351b6e57388dd06de2392327c55311f9180e4d4836f13b1075e07181d68aeb0d542ba45bf88ce117460d45af836612cc09945a981b62cf2126c6db1dc2004c1fa42418482369c6e9823f17bd0906126824704822ea2126cd81049a2eda2bac34f038e0d221bec6031451092e1b38369132d08ee5d8824b04760df45d8824b04762e9a20dc36914bd092e5d8824b049a09045da437d848a2e8a1b1c32f063d0d0607b82e380aa01f2011c57b004509462df8c82843f132c562407f8f422a0a011c02304a201fc427849310ed01fe011808f011211c476d83dd10fa15d4421402f8892402426f402380fe032401781af019200bc03f8ec91f52031c06286890112189c815856109a240cc2fa86190c5201fc0648251004602ec00d808d005a0cbc17587890552155c10f85af0ba616a4407836284a301fc064802f0fd23b2430081ae83df1774574407f83de031c05d87e904a21e5403f82eb1d0501fe1a082510176031c171824d049e0194047808900fe006c046802d0116087c1be8d8f1b2e34646ca8c451b1608d4189830f08fe0ed420d80db0a7a332c6c883f7036e0ae43274795868217dc2b0862912211e2e7448a828b53031c05d82eb04750df606380bb003600b41be43418046031406480bb018e1e24128801b005a0e141a08bc306fb0b8c10f823a868340dc1288023018a032405d80c70f12091c06380c5070a02340458db71bb21fb469242518ac21fd41a08cb10f3609421a0c0c5018e15843fa808d0116205c1a085cb101508ee123824f049a35fa0f7c23b03de1ec42b087b70bee3b642b088610192031c2d4837d0ed716747ef437d805a031c11a884b06fa2f022d7c7b30f5e1eac7d788f286fb14fc5fc423b83de1ec42b090330b4d07be2b0884903de2cec0f7823b011a022c2b0837d04a22f0c1a783950b5e172c3c5888086fb2d040f7423b818e02ec00d807d05d6158475e87b683df15840f7837d04750e5e6198c8086fb031c06280bb003601f41c28ebd0fd108ee0f7876b0476031c062825106f908ee3b581ef018e0314044808d011615841c283410b5e0d4c2e5888104761e2c1cb8c2f048a1e545ad8b95031a2e7a3b5c1ef018e00b42b08233018e0314046808b0ed60d021b1c089011a09d65ac836316ae) (ReplayFast.packedGroup 6 0x11ec7334a5f830e383a52dc05303fe0f841124a5584e61b12527c053044928a628981c30a150e5602c822483770e540db81b30376343a1cac395036206e46614395997e32e21a8c39506a122064408a13952a29ba42ac08d10a9165622e859482ff05fc03e410780da014408349db86fe0bec56d49d9890a3aaa4ebc3c30abd1b262678d888b83134c56f439b8c560e6a19dc6c90e320cec2e08e8e934b0edc253499d81ea0c1a4ccc01b1f35265e1998162931b18a444fc51303a601fa1c7c4b7071d227644e836706de227a489c36906ce244a089c113070d26260ea8aa0930b16c46ac489792f6225c0ea893e85730aec15c8db4821b043443b497f86de3b924bbc11f024e00da4b6c137177d03760d880dc830f03ac0c34961836604ca4a9c4eb187d07b629281ec8137149404d4401865e1002440c47d1101075e04781d692870224810492581b63d6a271c639170d06860d084e2922317142e680630ab6122476b8f09017122661ab8b7e910f17d45c54835899e3b8a417c0f1153112d607884b481bb037481c481f836e3e623d7c05b077211ac1f642c985922a92398c5c90e610b5616a84130f5d0b5616a841d084a2faa16ac2d51cb904a626686390a1504860948121070d203e16582388ff3134c56244b9a006137a133c82f12ee25b425c826712fe1fe4407881f0c4e2012407c99d1312018c6148b4d1e091fe6133897f110e250c4078779092a265c4a944b984ce25fc25c849312c1177e26a87f9202512e625c891112a512e680684b88ae326340bc44dd8ae2177a25cc89909ba135425c89250c3512e6133897f09e2221c4a189850bba158425c44dd84ce25fc41a859d09ba171c79f44dd84ce25fc30984dd103d0e0626a8380931b16846f54925910e250c197892492ef099c4bf84e912ed221e443882f905e2632443c96d0bd60cc448889531d7a221c4cc482f92da1794133897f097e25dc27489a512c220bc3ac87191cf2111c76d880e924b220c49249ad8bea2f7476e8ed5059a1ff24d4c4450ee6110a443c5850f3520be67688870bfa254c4178988934b099c249897e933b099c27a499b8df600e24ccc5610b0e262446e8984932f30a47c78989197a264e19787ec9223099c24a897e91e7075403f48358b0e207e24a89528a8b08c41084267971a26341338e871249099e2a28b8d131a099c4418942901f3b7c4c245df8be6203a2a2c81f171a26342ef85f70bea24944b6898918521dec395854512a6203e1f98eea8a8b2e344c685f5131230a43bd872b00c6203c4b685f7124a177c40f84d7045623742a289850b0e34242598e74903f2e344c68835171a26342b08f41103d23960f5887e91bb2a1c614487f899a3d2a43ec5eb1d29203e5c6898d101e073443dc4cd1d0e040e63f8103095121ae1e984a690c304940b44851899e2ab2427cb070bfd203e4078639131a178431e894305be2af43b086e31e4e203c31e894305be18e44c685e11a26074c267850c9097176c5bb48358bea15b44c4482f8ae6334c4c2481f8afa254a407c4cf0a15202e2d08aa8900714542a147ed8b0a3dd23dbc5810fe91dbe4a889350ea6245a169c4eb05a51d7616583488be315b42f8475386d2294239bc5db1f551c2e35f85051ee5025602383cd1ea2025237cc3671f1d06960d681a506ae0442368c47d0e6d07660d981d88d6f152c47e46b18ff633e21e1c3c31d9102ae07880aa8d1f02ec06281f48ceb096456e45978b2e2d4419c4669820a06022dfc1bd0301138e078841180ae029a203c9a71349100626e85f70c310ef61ae81a6871b0e342d9439d8b420a8c156835503a211ca1cdc47708e60ee480f43958e160d2218ec08f09062c5a18ac353074d0bde17982f6861b17242eb832285ab1ebc2108bf285a7112452b84e2807f01c401f42a78b3e14e2144c3691f690a162d08178849b189c237422f8b42284a104c2cf163907ee2358f6e81e703cc1438b108007000c53e8c2282ff0304119402b8a0e00aa01fc1ff0605000e001803f181a08bc472403f90d6000c169803f105e308201fc87d10f60ef45594003845e2d4c608803f184205fc0018c0d0a9a0c32001cc1102fe01cc43d800303f611ec6118c1b0586023c06b41fb8412000c0fd8c0f056e02141178b53182621fc608817f00e60a9c032887b1e923db433482ff18460b0c2278cb101ad08266098c1114aa2372001c003182107ee1178b53047e09320bfc00318320a9c43d8209183607ec607808d1512405c606828900de30141178b53050a0b5415d817e850b06cc0dd828483f73064153822f16a6082460d89d70df2193418a831d181a0adc33481fb05aa0bfc3f68c04863b000c01f8c2110f6200c611420984120c52144c87b1e162a22104c00310f6023c80b8c0d18320a9c61182c301ae01bc60281fb02ea303a0fdc47d045e2d4c43f806518260e5460a88dd060a210c7b6866882ff20d460a4025858a3f84155400381aa0b9c23c80d5045e2d4c032802510f609cc18e862b05d60a2414c8c0f181602140fd823f181a304c7548395181206b460a80e3036a000c15c86750f5a1a3c35b82090ea605fa18ec0d505d629941ce8c12850b0a1460a4315889e308a153c53d00c6308a123c2c3054d00fe01f822f16a601c41238c0c8617082c11a403f9846008c01f42858736))))) (q (q (q (ReplayFast.packedGroup 6 0x39b46f1853f070239d21d0c3bb074220ca1ddc4bb104201cc03683bb0ac215cc22083e110550eee41185eb075f1dd42ff43a19046208406780cd0c0220b42d6856d0bd601cc03783811ce212cc68443818b0e23744154373824a058218dc5150ac6149a18bc05f1fe90c3e5408f3715d90bc6036837285c30bc448f42b19b1e18446cc428f8b0e0f8426885790c250a2e2fb838084ff03d40ac82e3095d083e2e484d11e0106ee28f81ff0a6d05fe1d0825b1eed057607080ed18ad04ce63481911ac90406361827e816f15dc20a40b58a0a35ea014c05303fe00a403e80c101862cac05a830f11622aca05ac053005201f405a80c31e5502d60ff8053005205fc03e80c1165614f406c80c3017e267443985a7016a21bc05b81bb02ba0404616813319f5040623e8413030e12cc1fc8f450e0a083c0808496841f12ec28084f7188204cc591415d805221cc63a8053005201f40608b2b03fe05fc2d380b70376057468041bb8976014c01481ff02fe01f443780bb041d0576014899d1aee014c014887303fe05fc03e80c11656169c43782ff037632d40a88e36816f0a2c05b815102a638c205bc28b005221cc05b8c7302ba318205bc28b005226746bb828b016e014c014887303fe05fc03e80c11656169c43782ff196a06ee0dd86608517014c01481ff02fe01f40608b2b0b4e21bc05b8053005201f40608b2b03fe05fc29e899d10e60a2c14780390dee3b1c158815102a63192158c2ff0006060c621428f851600a44398c6f02ba317a145c1ff0052014c0bf899d00fa03640608b2b0a7a02d405b82ff010204cc145815302ba0a3c3488d6e851f11f40d9864b01fa3282145c47d05fe35b40d9864b01fa32ac0a88e2a826700e408386f30a4a3a7c32d827314dd02de029802900fa030459581ff02fe169c05b88810a7a21cc11285250a6630b467d810788ce011c20683b10072403c1e740b794aa02dc67e815d19d502de014866d133a21cc644813f0292052c5048caf18e639346b981910d3902d6014866d016a1fec029807d01822cac03681ff02fe169c2a386c5051e0a2c7f985f910e62b7405d82f310d902d636280b500a600a403e80c1165607fc0bf85a70a7a0bfc4ce80b70266041c6bc8153044a322c29980fd1ae20ac40964107805221cc029807d03fe05fc13980c1165614f4083815102a63902083c2ff044a14cc0838a93030631c4158c99b0d19041e0018cad142600e205bc0290cda02dc67381491bfd02de029802900fa030459581ff02fe169c1588ff304e602dc15a86e7020e32240a48e24820f0c6c029802900fa030459580bb03fe05fc2d385470bf214f406c899d10e630b467b841305c20c5c7e68163020e0f141d783bb1a061ac4335846319f51b9e0a5815d19e10c6e6828c891ca90ac61398053005207fc0bf82ff0cda2674439831b05621b9c440c14902963902158c881056237cc62a8d5502a62a4c64d48819c26316c6ac81531526327a373c0290cda1b9a18dc053005201f40608b2b03fe05fc29e866d02660c6c373ccd90562339a18dc053005201f40608b2b0a8e07fc0bf85f9017619b40368c89063629e44364133816e02d417f84b302661a3437d841307f100a602981ff0dce00a41578f2d16551fee70782b11be1114e040808718690f1604785d9078a041a17bc48308a506ee72f846718e904066b88467188500a601486e700a607fc79687708053296c373830f1102054457c814d0052014c0ff87fb166a08d455389e101a2297c72082ff02a2040408282f706a23bf2080c0ed025606ec562810108fa38da080c0670c963d240808f391a8216bc68a4ac5810a020c6964a5f94be384a52dc6e700a607fc7968b328dcf22040a880290256296c0ff8ac50ee22a9c3734afb9ac6319c0c68d3495f3054c440c0290256296c0ff88810ee208d455380c115f229b40ae86e695f3296c2574af786aa0d2204bc47b08c2125c7e2809695df132c2574ae79cfe12b2570ce050966380252fca5f1ab12a2e2598e0c910307fc0298f2d158912ae72784b31ca508a625988808053296c0ff802904522acc0ff805300da1dc411a8137044a031c55b8f4c845300a452d81ff04521dc455384ab02a21b9a255c02904521dc40ff8aa714b61b9c0ae8f4d0ba612aa373cd491e9908a65628029805207fc570823504521404129c0d501a213da114cae1045207fc4f08d06845307fc5708235018e1dc403d8a6d14b6014c107c06d027e083a014c1ff15c208d4063877100f629b452d805300da2b9c014820f826e3ad401b402995c21dc402981ff15ce08942c38525046a0abc4f08aa7166a00a403d8a6d061e158452d840b042608a403a8aef03a6058c19586e704a61ab43b08f9d041d1b9e5458ce119ba31ec66b8cdf1f7203ac0da804b010a0ec437286e695df2b840ff89e119e2055c6634ae980960f42573c1ff15c208d415789e1154e2cd4014830f029a04fc0a88ceb19822b9c674838b19b52b9e23e806b19ee03ac0da81dd0d361b940428cd895c3014c3fd4add966e0aa256ac1eb07792b1652d81ff1567014c112851b1e99044e2e981128ff707fc79646b18ff61ac42338c2a8cd719943358f450dea0fdc24b8cfd0a0a3312552c5a108ed2a560d9812c8b4f07fc2d38224951f06cc4d74a8b80ce01ac6704a6588fa) (q (ReplayFast.packedGroup 6 0x179c2bd85ff0eb2176c35f888d09da24ea303ca6b1e1a3ddc34344d985f2099476885750cd1026e04d84d90397072c2fec6290d6113662bd809b024a17ec0f1893909b213043f244d98bce04942fd81e307d617f43ac872911f50fae0f5835d035a027c3038851099e219a0f1c1eb09b2265c57681a70c52144a0e5c1eb024a133c3fc81a7095e2bb41f58fbf16a9026e2f3857b013627e40f18c90813715ec2f38785013624f42bd85e70bfa1d6438c864707ca16747ae8499039624ea323c49513ca23d44f1409b927a15ec2f387850c8e125404d46478bce17f43ad86468f0b2d8c0f1cfa507921ca438c8813201a20f44f88a0313f61e144ff409b8af617f43ac8f0f0bf61f6c4f581e3013523a616d88e892030aac69e82ac845708ac4a0422f9952159411748fb927e30ec46ec2171191195624a88fa83c7195428b8f4704260f240f147ef9d0218a454e881904b91b4643788a31d4a2292323c5db1e9e191a31ec44104ca3b0a28ec4050782129a059c4cf0fdd02c62f480b0801b02cc00644b981d618f2229c0e30da10f6628e83d88633020c229410d863204320e5c4e90971043e0e5810e909315dc54347b18b0226b2058c57711b90036058800c81d303a4424411182221ec2017c4eb005d16f627585bc8c7b11f448044159f8618f20f1c41503c629fa4acc4ed12b11af62e486bc92ef19bc237496d9f3a0f143af490b8ce22b6a454c8a909da2732473c2770b5122ce28a834882432ab47d281210b9210b42ad43bd824a0ef2450c6270c520a9244cc44110d7134c25484d310d619aa41dc83b054903c607882a88fcb17ec3f24881928e13ac4a5486f89e613b44de43d987b240ba430cb3510c121b62788c8489df13bc177486981aa06ba430c235057e0a92398c0d30916142c398851090ab24b41b3893c907b0f847d2483b9d160aa2419c0c301a607d2185c30d0615057e0af8163095a134c171482d831e350a328c4410ca120ae1f1844500a212ba1bdc8e706410de61bc837b01ad0f5e41184a9094e0f5c3354823893a110433583e7095d148629185208243174c09084a88a43174c290866b0951208624e89a48ff70a941ca82a88fe73c5c25447ef83d62182082c10503090e3e092838e862b0dd418a47e58b7602dc7ce89bb0eae1f7e7448f868f173e743c5875686770dbc772817106761de20d4c35d014606a23edc7db12a907ce0f98f348fb702dc4958e7b122d0c5e18b80a30dcd106e20d89a108360dbc4e847cf8bba2d3a3e3c44109511f0645984f113d11ee645084ed136d1e260608eb28eeb063c3a64731899e07d2373c4a9093e287a192c32508c2117462f43259c52119c6314317895212bc24f849d07da0c5c02d8324862f0c5c1f646c5929a13bc4a3441586ba1052180c30105490bf617e83c28d7b174c2eb89d68d63133c4f646ab8bca1cda00bc01715cd1a7600b88548227005c089466b802e25da330c01712d9196e00b89da8243005c090431d802e0c721c3c017070d0c0e00b83028413005c1044651802e26c2325c017156d18f600b8fdc8bc7005c3c445a7802e2c622bcc017113115ce00b88688acb005c5684547802e28c217dc01705f5149e00b8fca873f005c1cf4525802e1f0228ac017151112ae00b8b0088c7005c52440d7802e035a01bc017006d110600b8e7e83db202c0f64101820230ea20ac5a101460aaa1e2c653179a16ca080c1010e5d02b605686ab00ae12b21c0cfd7200e3faa192cba103590bb600b8089006e39fc4fb41df806209945d041db81f22dc200bc0170f8d033622e84de817b36cc5fd823f1bc1005e00b82ec809308ac2b68048815f32545b4823f191d01ce0ef80af03b5005e00b80718c7a07cc525406f847e333a036ced9099a39aa013c59f1d4d006672d8ddb0a7e394200bc0270032005c0378073044a0c9419780cd017a01c403682eb0b1608ea194c5e3109d01ce3e3807300da134c1f0843e864b1f1c03785f9064a160c777432587020b7c00b806f065e1f94038806d019a02f417580270032089411d856107020c9432887ce864b0e0416f806f06c20ca42b08017065e1f943e7821f8bca213a037c06f0f8d032e2558cf480df01bc00b833306860bb2037c017064a1f7c0378017029e032c05e81f51f42074c10f8aef079217241998f410ac20f1436e87291a221f6a1e2cddf070101be037806d09a604940b081eb05d90e3e26981a515590c9619985851e450bc61ae859f1a45033e0578076802f005c3e380cb017a01bc03684d305e2059c09281f4802f1f3c036806f0f8e13640b381d30702005c03880cf0f720c7c39886bd06c2129c765838f07c21f7c2b287da802f005c3f240cf8702033406582ff06d20e1403783c519d212cc70f401780e201bc00b8731064a3cec35e4017819e005c2b0838107e32a0c3be865305be16ca1e2c07300e201bc1f840cf819e3aba1ddc5f50c2d033e00b8585019a033c2d680bd05d60eec3f78dfe87770e0400b8585019a032c1c280cf0b5a0da47124017878a033406583850702005c1dd43f19eaa33ca1ddc3f100e601c43f9883b06d2242c1dd89dd10790fc679180170fe620f42b183ba878b290c17643bb80e201bc7fb438187020bb21d0c24917750e061d0838107e220ca1c0c821019e033403980710c02135c41685ad0bd2) (ReplayFast.packedGroup 6 0x166e224859b1d211a3e16d88ec8bc717740b4852f0e5e1c943718ddf13c63a944f3435b80361354062c49d0b92174c10785811f26127c2eb85cf0c2612bc313803f17ed006e2eb85cf0b92032400d820f0786201a00dc0c9018e031405d85cf0b92006c3008639099a185c2d586bd065e178a00dc01b005a1a3c1ad8f7b0c5618a434489971331271e07a8a748ac7359c49a421d843a086c01b43cf8072158c1e748dd91ba24fa4d0ce051bae090c5f249858c52189c1728fdb0a2a0aaa054c4a9095e127c054497782f209b20b7d00b02dd255e1bf80b885fb0bf4764490189962b7a474c8af15f91f8e2a48b128ea3135480985c90c311c6e23d845d0ea1067e7088a8b19c501be037819f0fc608f438d84b316f91f8e5d584b316f5067e0cf824904863322037c7e30966332c0378b80917b2b8466e429985320b9229bc5370785148e16f88e8842300d4291821102ea221a451c0d515ad0fce30e837f0172111c22583f30009224e16287ad054521be5b98ec090c3255c0c08f568fc71c6c6ca475f8bee224a38ac8b11c61195624886548d97018c33fc4f51c891856245867e8b1f160430a4537890e14420f4c9851af904de09b88a282bf0aac09bc1db055902662c78bbd0a6e167c6ba820d006e047c09b81e90132057a29dc4d11dcd0f6e25383db0cd514de2c78bbd06b2167c10e853b0a6e218402d85c70fc624022fec86f1179147e2cf851f043614e2106c5d316f21102078c0f11075080e101820c8bdf25dc3af455f8ce219a47d045418bd630a438a85408a8b2ce47ff44cf89ea2d1a05bc2e5016d0c8680685fd099d02de05b85911b390c7e7bb86028607403450d42eb8c723a120b4c217119504e614584d50bee18642c685210c52188431386cb202212bc2eb849f093a268409c8169003e08c445783210abe0e0c2a28a5901320bac3de4169893e175c220830300b6015415682ab03b605a2185c5f706160c7a1e3c3c708ad0dd62ee85ee862b0bcc1ba901d062917be2f78f68937b3b0c253420d841a228a4dbc87308ed26864d0816490db09947db443d839213fa12dc43d04b5026609280988abf0354167855e9097368413347e386ea1f8a267c4cb1f4a0494267463183d6292a050c0a11705130631884c10ef120662e2862c84bb0f7412e84cb1d022bbc28988191e1a11c2401c3e3095d0fae2bd83eb10950bd62b38802851f148c17a420f841e0a3a398c5eb10d904862698120862f030c39842ed86ba0c5a02bc05705d909fe0a6827e8e6f12fc466402f893600ba358c6b10e6d26c60a884ae899f07ac26781ac812f038404b49ad81aa3bc2328c19f0e362eaa2afcec90abd151630e82650ca10bd617a854493573bb446849a792b612447c6894c87e7101c20d83f30f2911a62798468934b05a40b281bf0275268617180f502c526464c885d89337023404480bb018e40d24cbcfdf088126461088440815702ac289495982ae144a478c46708ba311a38dc19f19322ee22eac2df0ba9166e28b871b0e3a1c943918c3b1d42166a2eac2db11e1044e2ea81128e97176c3a546fd9cfa1bf42f8443d890210f2428c2db109d02a650f80a918791d7e428875e917f007c05247b58f6a26a2437c495092222fa358c5b910dd180e358846e8153016c054424b8496180a4abc0d104d6071a47dc349070a071e1a481c71da123d625485c912ad1fe63fc8b5e91c706fc08148c391860dbc1b489d2918726441b389a28153287c05480bf1df922a606a8d56914f158c1e24407880e0dbc4d389d4914b2f9c20b8e4e914740a415248938c72185a437c5dd1b09115631180b91f661152433c7b91ba9217e0d881b3089a3bd422c4427857e399220fc4270846107a428c421082e382241ecb65047a2d9a213c41f083a10945f7441f884e107c2108bfc8ff3109420b8c728da31b443fc47ef8fde2eda1ddc63b0775208e27a8e3c8a7f375429f8e368ff338c420b8bda8fdf105c6e544279cc6109c5f643a187423cc45d682431b310e866df83a11b0d1f965d684171b5909e66c08c4d04f236d23dccdff04862f8222ac47708a91e4e1678f7e8ed700f401d80028ebf2f242068bca8b27164c20686428da310942098bd88c0f023c2384017802e38ca267cb3100b31a4428640178ed60f942ce8b0908ee016400b9027014a030c80f8eda87d70fac279895889831ca478788131ffa277a0f1c79309da217a0e5c8c309da28b204dc26703c6026c3fc81cb0bf6133c3038e9d10de228c27588a483c713043f2809b1152026c3fc84c10af6271c2f285ff0ebe194c4d585fb03c63fac47144c1813615ec2608f9d0eb21ca44638c3a898317842bd809b0fca1fe426785fb03c61b442d085170bfe2c3474b875f0792084c41187ef0f72246c26083331d7238fa411c5a107891b463f287f9013615ec2ed8f9d0eb21d6c39488130792133c25781250da11f9604d857b0e6e179448d464b8fca13c427488a481bf1dac71980df023e049c32547f99d3a026c48e84e9123d1f9645384ed13951e2e04680891685026e04d82668133079c04c46078b3a1e140e583e50666181c257409b8af61e2c04d47db90e629dc15646078c0e11da1f5c89109d6224a0f1c12503c60faa26cc12506aa2c1426c866a8f0b1dac81388231b111ac6240843e8c8f0d5426c409b8136))) (q (q (ReplayFast.packedGroup 6 0x27604681fb013a02e45398463121d00162e683e90c4a40942cf800505562bcc1d181fb14ee05da002c59f0a6611dc0de809d204a3d4c2cf853308ea1894139846f04360014439815719a620341d28226800b3b5c7a184471ef215ac2b7800501da12c4539847d03fa1214104844b066e06e439941bd813a40947a981bd0c4a167c0df83a9043a07940148226843b18948128f530b3e06f404e8273037e0ea4299846f1dae111c10d8f43044e08742b742278ba2171430e887306f6334c2c3809b00c6267c572421d9ef215ac2258683000a12c419b847d0efd086e324802914e506fe299846f037e089a0f2c85f08bd06fe1678344837b167c29980d3037a00cc80f846e837b167c2998475043617341f490250c4a08741388f53037e07941d48377113206f20f2c5331ea606fc506864108de111c1df81e509ea173c4878f1310e5079605f80d10c3a116c28085130a2229b40e68c37000a15bc2258b890b26117c341847d01d21db20dfc1c1038606fc0f285c50ba209d419181bd19a61b2a13ac157121d09c6299859f08ed09a6813820d0d91093e29c86230bb108ce4cf85bb0f4108465878e39012e31a20c6c18d18d1077e7d388d8837b077c01081bd0c3a00cc01a8233049e018c48887930a92084405c424f804206f4539423383be00840de8033006a2bfc05c8ed7042315942c941df804206f401a81df04221adc539421186121894310861d006600d42588a730f2609c457a8a7d089602e42b58eff068a106c22682c307520cdc0a2898f060a11620efc1df122229ca0efc233059a29ca0dec61d10e601f40618ef708a906760e784aa827317d47d641378bee18ec19683151dcd043e2fa858e81e3146c2c085f51f261ff406a82cd1d922f7203fc7471ffd00fe4848a5280371354087803f06b6006c0e9807f0d12161481887ed0c4e18a4257840102ae1b9c1e483e30e7a226479e8139026e0804078413989ea077c2ee86b50e2608841bf81390db6085c4008baf049e366a09cc2211b561d5446e407f807e13d424f810f174213541ad801b03a612742eb85d30b9e17240ce82ed10661e241e188d70272157c0a2815700fe1e8445284ce80ff1e2446b88330e7a09cc27a81d30bba06f410982a3058a221c1ce807f042222920dec73d09ea1e2446b81bd133a08444528ca717ce31b43ba8d388423106c44e824b080e12f463e882d0ff104e61978138837b324c6cd8c491b5634746d780ed010206e415a8a3b00d611f47de419d807e13d4087835b044206f41bf81df033a05a420d8daa83bf0dfc17284f50f4216f4703419d837a157c0ab835b09aa0b9401f84f5021e074c2e4819d0c5618a430984af0ac20f2413a8473088e178c3ea8266833b05140ab822105ca13d424f8ba109aa074c2eb85cf0b921b9c419878907860b5413a845b04da16ac397819c837b0d6c087803f09aa175c2e785c9065e0a2c0ef862904fe1b9c41983c30da1043e01f84d506b6006c24f85d70ba6173c2e481bd065e0a2c3f6862904fe04e40b28221021d077e11082e509ea37ec6d281690b79043e2e18179021e20cc1088860837b00fc26a801b093a127c2eb85d303be09a41aa886f02d606f40c081891ef60c9c06a88fb04ca0f5c1cd80d511460c5a1cdc5d30b920ffc2c28554862f13541ad85c9007e074c24e85d3093209fc1f688af00c208cc18b890304e613d41cd84ef09ea2f3c3a68c5887370e6c16f893487370b7c1cd8939097a0e821cdc9ef140a166c4fe431789ea133c2778317091e0e8416f84bd14050c9e2b988871e2a1d72134c1df007e135424e85d70ba605e44198789110e09a447d86290d1212bc1cd803f09aa0d6c0e9827f04eb0f2419382748bc713bc2dec2df0d1d0c9e17284f5064e13be5e784251c210c9e16d865484eb088417284f5099e05a42f185b11b35077e00d835b007e13542eb85cf0b9209d40ef85bd09dd077e24e85d70d1218a425783e308822bd4193890b15b610540ef817889df074c1a8807f8c2a01fc44189b280ff01fc4dc84ef136918564f189e509de27a2267c9bb00fe27aa1a8c5dd129d09d61ad803f09aa185413a83510bba133c25e89688c2b175c2e785c90b7b402c57a8a7d08e60a140fa43518816157c0ab849d1f2200fc26a835b093213ec16a85610a962a6c1e488e9074209d425e8af514fa07d41ab817903560a8c0b5825706a2123e35e8a1084eb102c2af835b09aa12747c8803f02ae13ec16a88e91536175c13a835510de0a8c0b58257091e286451585bd1469123e1ad84d5007e12742058f910abe09d40ab84fb15360b5447482a304ae0f242b0848f0e7628922afc4d5093e09fc4d2427582ae088480a8274891f135401f840b093a3e441ad849f15ea29f409d81f51ef60fb402a8061134a13ec54d854b00df01bc1d043518e76099a18bc5dd12f6123c4ae42758fca10942098baa833b088435288c7175d00fe00d835b157204a42e484d50c72185c76c89c7079207ac0f2855f093e3a1c0a285610c02074c2eb85d30b9e067448380d5062e185445188a9007e0b1411982a306a222bc22d872f04ea245455086dd118e1c9213ac2a311b6263c35282748e5f0a8c03f88dd1896367c6d88bb31b1a105c47347258e5214bc49046a5884a105c3fc8d3f19fa32bc51d88ab0d491af651389c11441) (ReplayFast.packedGroup 6 0x1174015840b086210bc5db8dd30aee2db2015c4871d920f0402288530959009e0228c970056353c01380911899009e6e8802700c2372a013c02b1a9e011464b80271b920264690808301fe06c40c580b301c23744021808f04e20abc06b81cf1b8e0ae415a8db9050e22fc13540e1808a325c0158d4f013234840c581b101fe020c6e88043029a009c6e4808f04e232a40d3835701660abc06b81cf1b8e0ae44ca8dd4816711f403580eb00961b9433c81168133010c21e8dd0808712146ea402b82ce0384146847d01c2009c6e4802b176e2aec7b180e700ca09c46e8850702aa0c7469082af010606dc7a4402b82b20382013c0e1008a325c0138c4d008606446a7802b1ba1009e07084d304e211ac598805b014e2bc41dc87af004e011464b81bf176e00f40c480e10256372c047841701ce01dc32b86590de219ec08c80fb002603f407f80370e6a33446908bbd0a7a071409d860b0166026431f41bf80b609c4070843700f903866e8804501c2313446282f7008a12a20b3ced71b9505368008dd0827b09c440b40e1808a325c0218189031e34846e88ab500661aa204bc045192e02460c8804280c3121c1df901e8087025c021837d008636e404b8bb7027a02440308045192e053407f8d2101fa334429980e10e9a09cc13b81e481c32edc030808b15e2102c3f78425076e373c2028aed09421982021c097027a07f4139804308161fbc1db825f1d91010e04b8bb7027a011464b80430482116c23081bf1b99025e09e809100c2011464b814d01fa334407f8d21038a010c13886771ba601f40a1840b086e353c6e785050b6237546dc81d70586373404b82e6812302441388d8101c209cc13c827b162236e2070c0e1008a325c02180930cca3d1410d8dd3027a059c02a814d01fe348404580fd19a2004c138807d0286102c21b842d1a9e373c6e5850514f611f41fb81b50a7e371c2318dd08437059c09e827114e9059e4fa816703fb2edc0228c97029a03f466880ff1a4204f4048874d08161fbc21283b71b9e10147648aed028e17e412f88a3061e0d740d6416784e6024413889f5162209e20a6c13d029a059c22d81bf91fe37420b3c0e1008a325c0218762829b03840228c97008637342308762827b011464b80431b92298c51f8bb70cca19f40a6841d1b9e04f408c414d9b92011404a8c96827b011464b80fd03f9025651f86650cfa03845818013012904ae214866e8213008c13885b11b72091c6ea40dd808a325c0e681c3039233446a78d210316076206dcabb0da61c6a022c305059e03746e5804519a204f428681cd120d011602280dd066e372a022c12b01ba372c06d82cf060a2bc40228109176e129c2e485d70a1a20d424389070786034421985a5043a374a084c2cf00ea059a022c0db1b920b3c092830504e22bc46e8850903860c8c0a68bb7008a31347b384111baa0a7c34e89bd00ad037606d8dc9059e373c09283050a02103c253810901ba33442598f610e1e3be440f81bf1ba1037618280db059e37246e7840f024a1404138813d0216353c690813f176e010407180770cb2197436b86a11e5e037422d831681b7036c167812504e2088c01983b91416373454c8c4d08c2011410d8bb68447372c1678dcf08260494182850104e2086c5db80e704461c147b18711000e24947d184c9189a36042fd84110a660f742c8422381ce0b3c6e7841308fa0c142808227092e313422d82ec8437372c1678dcf082611f4182850104462524262843907ba1c3c6e986f110720fe46e689d90a7d036e1db80db176e10b418440db8672313419b821b008b0b3c6e78425124a197c37a865d0d42196474f80db024a0c14280849708f637446ea8dcd156a023c0228d211b72037413a8d4e86730b3c6e7812506722edc0738425044e1c147b18fa31b023d4c1be87b310cd0ce602f8271085a01f2113c12504e210441678dcf060a14040738425044d0cde578854f1ba9089e22d846b044e125a193c42d1489090649280db14c107ee34d81fa825f1bc477c83f5002604ba003cdd307de2edc7a28f63124a01dc626800706fa090439a853f05863f22191c27108b6119c18bc41118990c561db830994823742182c4f51ba10bb6492865f0dea0bb42598dd119a204f46a784b908c23f946e642ed859237347f28dd0859f134c176845b059d0bb62528dc905da054c5db80411576196436b8f2f079a372c1d9866f1b990bb62108153176d0b3e2528dc9059e372c0a9866f176e373416bc42100820b4655d845d07663ca2167c4a51b9209c420683b1024a054c2088bb7189a010455d84671e510b2620c8a3d1249025e1398096851b051c66842759baa169c6e8409588ce0252138c6911ba1093e2598452844f11ec6e64223896604fc668421d8b6236e210dc45b08c211446e641fd829633420fdc2d703b907961118db4837f2ad469040458b52011413982771b020b246da41bd8bba1d9a0dcc0a3205905de19c85970d9e16e47cb410185b6085c2bb810082eb17dc45b409d8aae156c2448174800b17341f490250b3e00141ec8dc30a6a0f7c04e8f5310e615bc2d88408813b189404e807d0682030416882a8813b2a1480f848514e500162cf8005013a14cc1468476813b187400286250ba217342e285cf0b3e093c1ef87db013a0ab40bb81d114e5)) (q (ReplayFast.packedGroup 6 0x1161b78044813317844a6857f075d025e236897c812326044b385e512b63a6c133408f83de11743e7402f805e25c202cc3dd099609743f08f671e1a0162045c379116501ae48382d480cf34dc0c68d6480cb14fc7234061847e36a2026c1df1b4d012e2d081b8808b09640bb404188ee02946b5846e805710ac5a540138082012c015804500260b6c42785b90a521ca43a38cb280970104009802b008a0134025806111c216e442740618e6e2342026c22100560114009804111920b7c05b83211112233c27686b080970b7c464404191ba0b7c020803d002501060158045043d00f610b88cc802b36542598cca802700ac022822105ca16f402580610b22004c00a833305fe01046a2814f028a055c6478ccb174e00f42f284bf096617fc6ca876108561b8c1c98aef140500f601e840b02623b1c32e80e700ed01060158045002616f446e84b7072500562de822105ca01946c7401380c21644205858b0a7a012c2de804500560884172804d00ce01ac199808b174e010441b86570cb21bc435186d70026332c1898141062235fc6478d91057608b400a8ae91b2610ac39a8d948027102c41b86590dae195c77c8a950b5e004c6ca842b07a2364a020c041007a364c647842b028236541278cca81170854205806b03a614f425d808b02c20c4c1888091106e08fc32e8dbb0d4206d425d808e812312ec5da8bc703f206d415d822d0d4e1a84047c9af03122b7c1f5408b881601ac0a0853d0116023c5c08bd31796152c2d784b3176a1a2c34681f90c9a1bec3a1822c811f20dc11f86571df2023c2a58e0f0b5e339a047cccf0b5e36f2045c5490a9a2f4c11f8dc480d708846c78bc5047e001c2a58dfe80cf179c42888d2809b01842c8840b0b1614f42de822105ca10e421980671b1e37d46fb804d020e00e41d88c570de622b46e0406780c2164421c804b097626c2030c04b0b7a0114015822105ca36746fe833305fe0184033808b19ca023c0a8806b1939023e1108dfd011633946ce821503a612ec5e8823b02c208c4047812507d6078c1eb408f81c60bfc21280770cae3be4355896081170c4c0a4823a80d7085407e81830d0a19ec3a581930231019e02282e50b7a00ac1108d9d00cb23741c986df0eb617fc2f28381120901861948982809716f401589c9008b15ec015c50f044217540ef80b71aa200ac022854511b1011602284ed12f10116190889a805708842ea81df016e01140158986808b0c0c460402b8baa077c6a8861f1d8a251437186ad0d8623644c08fd704aa0a0c0ea8a62804f2e4468b82431a31008e05a8e7280130304161901a800f37440038d4f00463724004802b0856374c0e18108804700ac2058045192e008c5db803d004e0b446e6402b804e37340158dc900462edc06d8501060900ae18a80088047002409e8023008a12ba011c00702b2353a004cdcb0056373c00480071a9e008c0a18bb70832009c6e68045192e00f407380770cae1bc47af853d0d95008e6e5802b1b9e008c0038d4f0012009c6e6847f0a02104c0258143176d012e0038d4f004e37340228c97007a039c06d80771b92197c37a849708b611844178c4c8057001c6a781470011008e6e880071a9e07ac01540099b96001c6a78cd10012008c25981591b9d008e6e580271b9a0ed423f8cd100460fec6ea853d00c5010e1a38ac88047011464b82710dee3b1c40f8e991ba234846e3808b00c100266688dcb004e37340228c97176e00f401187ef001220e2011ccd11b9612cc6e88dcf000e353c28380228057001c6a7802383863e046ea40098dee1bec763865f019e2b2a003c0271b9a11ec0038dd1004637540158dc7036a001c6e78dd1004e37340438045192e09c40048bb7007a038c41b80430cba0ae4350869d0a0a0372004cdd50056371c0038dd103a6011413880eb0012012c15c80650d3900463778680801337440138dcd00ce00240358cd11b960c9c6e4845d002101960e68162809737446ea848b0056371c0da80071b9e009c6e68087008a325c13886e50d36025c62680890096062c69081c901ae0b0c6dc838b0a0a0772025c1b5004e373404386e50d3626ba021c0651de620da008c0271b9a0ecc0228c9700960f343768011023206240c5810b1a4100ae6e88271012e313404480608047373c205841d082637245228dca800f374401580070046025c3f788731899008e0228c971ba2008c5db803d01c601dc32b81351df2009c6e6802b1b9611fc0358087012e31340478cd101fa06cc09686e5008607240e78d211b8e0db40b9408f9ba2025c62680890056372c0228c9700462edc01e80e300ee195c13881cd008606d46e3806188c63752021c089004e373423f806b010e09c437282af01ae122c6ea40238046001c13882e2804713d46e480271b9a00ac6e5847f008a325c28080eb08ba036c24b8bb70e061c1c74f86a1153e31340bf818902960764668400789ea011464b80071b92012c20580271b9a00ac6e583b508fe1404075845d01b6125c5db870508763d1437583cf1ba5001e20580271b9a00ac6e583b508fe01ac0438045192e09c421b8435176e374c075803d00ee008c00386570d261bc477c83f70a7e118c6e381b501d2210c6da869d039207346908cd101fe062c0b98efb0d8e04b2015c0271b9a214c6e483b301d6) (ReplayFast.packedGroup 6 0x1efc1978083010e02146998de71a5e0d9c70e405f801a010c0438081010a0dfc02f80a10f461fac1b48ded18d60b7470182bd1fe10286021805f0106021456686cf0f02028437c87f68143020c0428acd0d9e1e0436683ab02e628bc3d4405f81060282006c083001a017c050c8090fe23e247e8897e80bf010c006805f0142058a02fc083010a059c3d1400d80861f0c0518043001a19cc02f848302fa1b740bb8fb482fb020404286bb155505de1b08ecd06c500363e1805f02aa020c042800d02ee0dfc3f583691a5105de0418085065e349a006c083010a28cc1b385e90bda17ac694837f039e0e0c1658d271a3e0c440068cba80bf021402f8177101205f41bf87eb06d237ba0bec32f1bd105de042808302ee17ac51987c282ef209402180a301430d9c05040a3810602143d387a3146617ac3d440a18106021419e86cd07560204555405f82ee010c02f897704de03542b4405f8106021469540438146010c27a8081010e31da021c4f50146010c042808118a5010e02181d102ee028c04180811871010e051804300be05fc069901f077232a202fc0a300860d7402f81a90356020c040814f1861017e02180a300be0d1c3de818b0581017e436817d0146010c1ae8571050a32a411780a100be02ca0bfc28508e5010e05180870102060c021832f18c5010e0c180870102028c0428c5104ca0c640218c6b02fe20a41b487fe830718740c1418b810202141978c4e8147028c0bf8083108e21c4169885a8307060c0bfc49302fd060e0418087010a20a443885990e821c8c367877d159a2a0c49687ff0bee0bcc1e3417f810e213439c884482ef342c6988efc82e702040428aaa82cf1e7c2f68a3282c720247f487ea827b04f404b87e682bf283432041598f32020c043886509da057c38f815909c9057e4428087010a1cfc2cc41598936216209ec13d026e21940418087157e0536442808714ad051e2688040827b21d409bc4d5008104d630e895682634014156412d806e0bec7e9405d80ba0892030c06117c104ae436817880ab12bc02a87c6822f07fc1ca4107820e2902085c587159d042616287ad0549041e2438a4d0b0a32da080c2a1043101a60348f6481ff14b449740fb8cc61e0c4078af681d70dbc024403d807a25a2074c4fb1696107a020c331008218ec30d85611dce03a448d80eb1242161c48b854104cd03ae058804081d30104614877b0e5617c413340e39e0e1afc1d64041906a0eec020895f01c3124c0174041805e0eec31d86170b923ba424a8950802f282c00b83e50b3a049c02040dd85be22e2057c0af107a09241218c8c81b7009c5ca823d1725035e05f82e2819f124c06784f10bd61f5c7b487790bba1c647888972819f035c10780cf01ae334c0318cd30e62262c61487790e323c4427885eb0a02036c4e7836f09ea2d3478340db99a61cc44c58c290ef21c6478887810dc614044c484f514020cac72240d7892a17ac7e787191e22252a067c0d7019e13c47c180db01ba03844bf87791dbe3ea450e40e19f5214ec4df40dd9f06036c06783350bd6037431986f91186264c4f940dd89e21de43c08edf0dc626244f840d78312035c10780cf89e2033c50b857b1f09036e61487790e323c443988a1709e20dd461487790e323c441078a1481af035c2808f3d019e281a06bc4951175033e0b884c2819b13ac24d8c290ef21ca438c80cd063502ce313815f15d502963b8889281330d5c30e81ed07aa253a04bc63b03e5001600283648123252416f887c805f099c02280b306b2025c4bd85170aee00bc3898723078a204c2d0859512b500be059802f0122260404c895b092214ec4a64099808a025c4bd85770bba012c44a86b48123025c4bd804501660d642fd857b012216844b64097805e02cc04b87b7171a260204bc0450b3e00bc059809713020cb40318b2915c500be0528981123e1bf44be802f12f6033c2c18098819f247c0528981005e25ec37e897d008a167c4028fbb134d0296059863b008a00bc4bd859f06b202944ad80050c590296017897b041e0292017c91f0b7626044b380b30c7617cc2bb80cf12b6145c01740cf816601142d08931125a0dbc26040b384ce02cc4ad89710892259c05bca5712a502ce05b80b312fa15f42bb894d19a625ea05bc93d016e220c48f40b784ce011449e80b70b660e343a3874506c221547878e8906aa0bcc1a4825705d102de16f893c816715b40598981013602cc4c08f9d0eae3a243ac8f0f127a0114420892d06aa0bcc78f8266816724f4059891f16d61dec39580b7129a083c17a897a816f1dec39584dd12cd02ce02287d9016625ec107894d0922256c81383e5041a354a059c5e9127a011416f8a51109216cc42a874706aa0bcc1338f0f1e3d01fe45386b4808b26ac4c080b3127a18ec03f80450afa1a244a64045808a02cc49e83530c3a26ac4c0863b11a20b6c13385b30e8e1ca47f1897b041e0f544d3404580fe26ac4c080b3127a2344133892d020225ec3db891f05c2011203fc8d104ce25f42b680b7125a19d4787807e816f25f42b689ab130202cc49e826711a204dc48f85f10e561d247ff40b391a20b6c13389ab13020e2417280b312fa14642b68feb0e921cac2a1891f016b0cbc7f340b384ce23441e5897b135626042c08fbb041e269a052c4911299)))) (q (q (q (ReplayFast.packedGroup 6 0x1b543b3871f1d1213840b58ca30a4d005e04583dd171a230400b84d3094e1264237844709be1c7c6a886d4802f134c00b404d89a60f747d2801700e6088425385d70ba6173c2e485c1009a0264118828f02de02541268f6714d61a24060867100263adc13640999416047c33580570c0d013603984d307ba3e9400b808f0c4e0a2c0098a390b160cac5c6804c811f134c1ee8fa5063e11da039c4d307ba3e9400b84a7141617042d0808f08de180c80f8151027e0354069830d0b820f74269825b1416129c2eb84d900e60e0a047c3dd09a6168423a83d7094e175c2e985cf0b9208c40b7846e802f1e1400b408b811e24ec05180b512ca0264002808b014225cc2fa85811db200bc27a857d097a39ca051c97501461d4c48e40b589aa022a051c08b013200147438495005d0266050809912e5028628187451d121f5c4b24099841e022a04bc495000902461aa8e8c811f04dc045cb8d12f101fe248800480b32cb4325400f8b16096a006c0591201002e20e8005929202840068639099a010441f8935014200144a8800d05be17d476c8561001621f4495400b926a0284006863900162aa41c088ca801b0284006828b129200bc00680a10c52023c49a87cb065e135441184f505be37ec43e88a31fb624ac1798505011603e46b1400d814204dc49a8883122d0016005800f012200341ac826700fe025c00680050141025e04b800c80ff01fc4a74005812218ec002400d8a7a00343b7407f8bba01fa048c09101320b741c4800f0a7a018c2b6854505ca2c6a04cc09101420e2429e82df14a20b941b480b511bd024649a808f826e0282007c0a1026e023c48b800d801e232c49a8a5105be158c1aa82f3001a099a047c08f0162253a047c0eb001e0284465892b011e187481282f10d89023e00580a106aa18746918f710ea61f02033c56d05be2432007c0671ed61d12005c08f01c6028c49a80910c4e02842ce85a101320d44465888f001e002a047c0a3126a0b7c4a380d90b3e099c4a785771102023a06cc09101c60bcc31586270142099c2d1800d01b22542071c917014624d431586270c46038c4a78e8d1fd2232a071c917014614ac05189350bda177478d8f0705ba232c2d088808123028c49a809112550366197810e811f145c04740b98cde11c2051c267014602e42b689508173028c050856106621e6a051c0a30172245c4a7862b0c4e188c74688cb1ffe1f7c3a240b9812e16840b48c3b0e521d1c7ff88ca8147028c2d080978732025c05040a381421fd42b0832d0c56189c051810f0b3a14c40318947164e38bc232854501c617a447b40a381421fd42b0832d0c56189c4a7822102d2252405183a5074e03e452e8da881470d842f5863504cd02865c68954809b0884026409587ba11c200cc0cb003225aa046c22b122901a62ce8b2e80030004034408780021b92042c0bb05c5020e1f38440810326b405c407d8ee2042203cc20d07b612a2039c58b028e1632033c56d1ffd011e0958578801f0754007404581a204ea010c87318d2008405f80c301ee03d46fe804500f201cc0a9813f00fa35946778e3f0a0a31a402381890cd2019a023c1b314f6011c4588e2c80e7008403c804501ea359407b887318d22c3c652808102662a44332867d00e633fc6774073829638fc2828e43148a19bc716841d0421011671a802108fa03d46b280f71bfa03644398079008a38fc282841300e604fc67784b3030e06cc09781fa80e735942828dfd18d2329404081331522199c35082df00e50116010807901ea359407b8dfd10e631a40a5815319de32940d98e4301020114549838907160bfc7118a711c8d02066fe8c6900fb09cc13d87871ff2369a010ce4310e601f400e80510042329463481890266063c0e181811a6d008603e8021010602047648e348107121c71a808185c638b403e8051194a21cc634840d0129017e0988a4e808b21cc0a98c69161e1acc6524043858e02342928a66802317dc7f7400fa0460e42006c56d1ff50006000800d157a1784000400d801a1d6438c805e801b0004043808515462b02000c001027a1f0a000c0010f3a020404282d9001a0044140400d801e075401780430c720034109821709b61ae43ee810b0f92124406f87cc80230eac3708fd6801b0b64040808504fa0eac370800d05121eea006c00f0002010c040808515561b0434b819500173a1c0224001801600bc0218639001e020c043808500221d0439f86cf0e3e017c000800d09da16d2006c13d0106021c042882710ba2b34590881109e6202c4224001801e010c31c80110e7e1c7c02f86ff0e821b3c34c800d02be04f404180850142209c5668001102221141aa83d48143003c008873f0e3e1c24041808709da13942db87668023021c04280110b32017e041808710c6139c42b4011810e021438b80110b32218c43c84ed0379004639086cf008618e409e8083010a167c5578831159a2aa440d400f801a021c042800f0e3a1c8c2cc8796801f00343c78083010e139c3c6400b801a003c3cb800d00161e3a007c083010e003c0ca86950e2e2afc3e9400f827a209c418800b810e1ce2000c00f0016000404180870102021427984691642065c24883d10022046a021c159001b0034432814d001a020c04384e710b1003609e88e5008605e43e1805f001a) (ReplayFast.packedGroup 6 0x4e40094267826e0fca12fc751002509763af801284b70c2c0094259826e266a12bc1370f15095609b88a8849704dc125424f826e101a126c1371185091e09b883283b704dc0ed406d80da004a121c2b10025090609b889c846704dc32d422f8f62004a116c87b002508ae09b87a0844f04dc3ca4223826e1b6a10fc1370b49087609b844e843704dc46e4215826e2c7a108c13709f1083e09b8908841b0d0c00941fd8c02004a0fdd013002507e67cf801283eb04dc56d41f3910e004a0f7cd23002507b6271801283cb04dc7e341e39da6004a0efcebb0025077609b835e83b3135c00941d78c36004a0eac6130025074e306801283a318e400941cf8c12004a0e5c605002507262fb8012838f17d400941c589a2004a0dfc137134506f609b89ee837304dc1bf41b7826e07d20dac137070906ce2c080128363161400941ab826e0b920d4c5870025069e3088012832f186400941958c2e004a0c9c60f002500fe09b803e831b0cbc009418b94ea030c4584183841e004a0bfc137127105f609b89130b1105de09b88a909fd02d603b86d90169017e02f822082e3053c0254163806a04a617d826515ed047e26a801281c3133400940959ef6004a02ccb4b0a39005e0b1886a8023004c09b80e1002e004474389148023004400b810b012a038402c808b002604dc27686391f0e130c3be81710ca624a47ff880b1191005e00b8059826e004c070893911063a1c48d401780b2038404a801100263a1c177811f07ca005a08fc5dd02160fc449040e18022053204ac09500220e6204ac0950022033c0318a470026047c26680e0823f004c13f887e81c30384736812f17fd0386075813317f1033e0948012819b0bac009409580220e64033c137002617d417584d51e96005c417814f00363e82008c013026e025410784d101160044033893f01622502033c173019a17740338982819b13b47b44011802616140084095802604dc107800d01c224e43e28937127e245427980cd12821a243008629005e033c494811f0932175c04580950379047e00985f509a212a425387f307a6047c1cf40cd802604dc0068937041e24fc49c80cd011503860bb800d123213cc0708013041e24842ee86bf0ef21804614892282ef004c26888f3005e18e444f41738bd217ac4b54137826e004a0a5c239046e0344018813a809325ac02489c48237379431785dd130501062b387a0807b004c110804105ca19441d0806f0a4600f46cb8c4505922e9a046c221023602340a5411b88a2003a046c0130082046c110802f002601040ea808d126e23c46c1411b80260884172811a8297351c5ce82d71a95046e0a582df1119038e2e385cb1d61031e0a880e8813735340638db28133004c30985f501d1012e7a580138096022c04d811b002600342ce83e501c60b944db80988027012c009416f826201520b4c5d7038e19c476840138026046e41a811a82cf094c18e416389a61274220866b1005057e0748533001d056624e84a6810304dc31085f5067e18742e785850c22129c254815102b219bc04088b082b3184432285850266190a0a9c7fb03fe22820a6c097005d052e1588d7f0f4a3c6205bc133014303ac5ec409b8136028405b8266828f040c0b0413d8816125a03bc40b00ed02d620580b48147102c0514005881a0012099c413000904be20b8004824f1084002410f88460012075c4250009036625e8004818f074c3d5400981a2002204cc5ef0009002606380088097022c04c804b04cd026606c8d510d7e1de43eb80a080970364075809909d6026c087804a81b30364133809b0142022c05bc449016d036608d80d904d1046e017808b04ce3ebc039809a821f0034085c57d0009026602c8098821337944b5410586fe381c0cf840681d303a400240ff88fa11ec5f840eb971a261a071cb8d0ba903665c687e8816b2e3426340a3971a1322050cb8d12dd026e5c6896281332e3444d40958e2e3a243868ee480bf21cc336805e811f0b6c16f88ee80e7003404b407189d6022a035cb3f13350166276808a80af03b45924039807208845d3403990e605440a48157044231146478ccb00723512026c55108fe39ba01cc0fd19a9005e002863909b604a479a8a2904fe01aa007c2d5087e0012006c00f001a134440a85c9206218e47f68342801f00341ee8f7b001a13440208815093a175c2e49031041e01341ee800f0fa2185c3f68629002e13640474017820a13d40458057005e00e46d2807d002d015e3b8803986fe388469a8007113a05c407f400f801a40c426883dd02a21114006903102a2053c2688041041e01341ee85610b0a003c30184f50b4208840178267002e368444b8d4c802f237446388f30229003e04584e9116a01640e5400d801a403400b808b001e16745c688c11aa21b5438f802f113624cc788896e801f003c006900d112a176c1ee846f088e134c25384991d46022a007c017201a0034045804d005e226c499833b124d003680683dd0996240404c800f0a3e0032007c3dd002e132c8068501009a102c038800d06fe003c199853d0466386470f809b09921c3c37486f10cba00e455d8e1b17aa10cc2878e22802f40341ee8017099624040068e81154a191c24f8056802f2e34460804d0e5a005c2ce862b01160f7426985c1024e129c5058d510932)) (q (ReplayFast.packedGroup 6 0x34c135813b13ea0df40d48790800f00040128089008a084400e8061000d0076044804f012e0114134813b006606bc00e803100021a1c0f2821100ba010c012826d052a089401081a900a501160278001012e009404489f506fa06a44338791008a16b202ec043009e2bb404b83551f860d2c17c80168087013c576800104aa083c08681b900860d3a027c001011200940278255103a00fc433404f809e0224031404f8112013c0ac804f0002025c06480c301a60ff4032805d0d0e05940cc811d024604b412f8097011212042158ca9034202fa032c487019d013e0008025000e013c3dc405d836e1a1a027c0250112025c0328007000209a4135805d0a2a2bdc2e58be1032e08fc0d48da9052e013a02ec26901f21a1a027c26b04d2145457b85d70b960be40ca805d04e1000604b8089004a0004134826b042203dc13a8515009e01ec0328af70b960be40ca819704e206a4527407b8002025c13580890ee610cc05b40659c4a089c03281a9016208aa029c065044e3882027c0010112084410f829b053a3914010c25303a220640664001812e01ec21c8021000207b410685a103863c94237400180420744280809700f610e4219805304e6013c0ae82a30a2628a428580f50d3a03ac000814301c5000604b8025000e03bc18e8a65064a04f4000870081df098c0be40eb84aa0672000c00106d60dc40df404f83a203bc0278631014d01462828d628043017c04b807b087210cc02982590112009425384af004204fc028863d0372018c087407b80a6025c0eb86270c520ab4077804f001a097c0534053812e003402981d70c523a0c04b807b01d6080400b40eb83ae18a4313825f107502de0bd819680a7014c04b81a90872089405b86270c5204c4077800d012a029a071ce1f01c6386a05fc325017d038e62e8e19045233a205fc1b9049a389205bc097087205ec0ca4097811203ac05b800b03c616342cf809704ed02de0c3866d068206540eb85c7054e1632044c1c703be06c40ca8167005309ac0c380bf01c622c405b4025804a00a416280f30112071c09c8195022e2282044c0250052022411b880f02ea23f40a5801f02c638dc720810f9c4a04bc6784029804a00a4079c26904d6250a014c025005207240ca86290c4e065c12e810f02a500a60e4819704ba2cd407981b10015009601281c904ba06540cb805f0c4e18a40148b35036215340058215016d00a615582a900520afc5998ead036202da012c2c5014a071c09c81950c4e18a40128152830f09ac0d24167838e077c0d8819502ab074400540b9801a02e2097c4b3049d043e0d4800a8173017c0058039004202e4076847d02aa001c159818b1d9e04bc71d81670906043c27e8187039a33c20c5c0631c8905560aa8253059a39120aac039046a00d40318e3b1fca3912087c05f15a6358c6af8253090605543bb84fd1a1a356c0e6825b198208e4259874f000d02e66fd812f1bfd00e60d881de804337dc00585b11c6a38dc0d880628017017c07580b9021e04cc010800b138e062c01c8df70a0a01fc0a3c2df0379002e075805f021e0084099800b1c4e1f8c0a340b981d621cc02f81f3017204cc07581f300be002c71341f385c606b605d802d07ad03ae07580a1814203a2075c1df00be06b42a480eb17c106b605b805f80be39020d2c0f70cda21cc13840bf817e1c54071405f834a077c0d885491c62017c10e80f7017d017e0d281df0a9238c42a58007038e06543148627036204e46fc80bf00be08f46d141a580c639020bac237047200d443441479c82002c717412f84a62b62050c0e3017e00ac0508e3081c7038c00580eb17ad038e715812717b502fe099812f17b5026e0928246803306e400c409781ea07440f18195138e0c1c5584075901e154a034c06901d604cc5f1406997ca04bc72640399ac204cc6ae4005807239340028e4a8073002c0998e48803300646f28226805b01d40928075018600b4077803900d200c4141804b017e13dc0c0815115f6025a03ac02d01de00e403480c30506012c05f80351d9212a40d2867100ea025e04b85fc80eb094409983968073030c0168283009602fc27b80ef01ee01d40a388af08b605d4313862b0b42038c25481ad0b9206540088221022a026c01c82db1115038e0a381750c4e00b425181f302a2038c0ca41f382ea189c016815103ad05d60618035005a051c45780ef203e11ca0a3c02d0506012c07784a7095e17240a881950fc20e62016c0bf018600d40168403028e13f414041478506012a016c1470462007c01a802d0a8e05d40a38231006a030c0168031003e0e1c0f980c31e11051e06180351d92082c14180bf001e128c0a3420b805a00c400f8387038e030c0608035041e2b0c10585ab03e50a0e01a80c31d9207c407a80c31d7e0a061408bf502662fea140c0eb025e39a213fc4a3003507f62998a9683b307f40ec87b50ab909f62438159835e1dcc0ac4137826e23aa020c1370081041609b8300810304dc08240138102004a035c13700d5023e09b808e84f7239400942798bbe004a083c1070025037609b80dc826b04dc09a40b3826e02ca13bc87f002509d609b82c0818b03140094271826e261200dc013026e006a0bac175002509be09b85bc81e303c4009426d826e0a62135c137114509a609b8fda8273) (ReplayFast.packedGroup 6 0x941e480090066189c0ea856108562e2400181b90082070c27a84ff11f214040f580d508f209ac41782390546084c02b80531342013401dc03b178d014e5c488bd009b01341598dda809b03b44d080a30e1e021c026805d0a5d013606e816d1a75010601281b90022013c022800d0012013402081ff04721eb405282af096a02040be80cb17ce09240728d1b164a3332020c4a90b920094004804f0372189c0ea8561002201ac02285d70ba6173c045800d132209b414f805717ce2684065803b81ce1dac05a40038952189c3158011093e01ac01b81f704e6013c02280250b9e002419a80531bba105431e816902ee04040c48003180500ce0068013011612a42e4801107c60f84035805f009e011401285d70ba6173c1e48009008200cc01d862906aa0d740ea81b9105e158421580e70ed601dc32e86e900ae395405a80a31f62032a02bc227045609342ee8d1109d6081201dc00903de18b403e84f5008600ea020c7ad04d626444d48295008618b2019c3d3001a004c254801107c6127c1f0806b008a00942e7800900ae12d441781a3025a2b540f08ea7046613d40218c0100660104113405787a6003400984a90b9200441f1849f07c201ac01b805f08ae013c0228025026218a41aa835d03aa06e4705842b151a03fc02b8065171e2ffc0dc8061096603b41278bc680c312cc030406596de2d740c78b9880c306e41278b25172d015e07f81b9151a090472a8b9717c62e145e384b300ad017e00480628007039c3b580770cae19643578e9f0cf6024c001811901fa309461382b71fb1017600487271d1205cc31b4001818e000202dc15b0001014e07d800080a30504000404f828a0002025c151000101160ab80008087074c000403d839e0002010c1cb0001006e0d38000802b064c0004013829e0002004c001029e000400481b10366004c00d88af1332069c25480150f8d006e0008009034e053c25740138002063400080090026069c0d881b303a6053c0088021095212bc4058e9300d6006c041829f05223b0c2a681b902fa0012013c0270492036a004c00102b6002201dca371ced00ae0e081b48013071c0ea80110c52189c12b8009177a01e2004c025038e07540088007000200240a784af095223d400d800d105d002600881c703aa18a43138257005609ac0f28521001100ae0e381d50c5200443138257004a00ac00381bb00f100ae000814f0022071c0ea86290c4e095c0a2802b0336027c08981e11f7e055c01281d10aae156c04e8489041222841a684fd0116084c25480c5005e13a4019822b146e212a019ce070b62395a015c1c703aa18a4008862704ae009415482c50a420272012c18d0001007617e8280802b016c00d40118002047c0198011095e0544007401180220074017401184ee000413d802b002214c408f81d3031a00cc117801512b2099c31681dd0ed206ac0a2814f1f4200942eb803b02fe01d4037403b8002005408f802b002214c40e9818d006608bc4ac82670c5a1da406f898d00fe2462008c01d0076405413d8011022900ee000811f002a00ac2c68769003a00ec09b827b00ce012c1f3814f1e3a09fc7d0403b8066005408f81ab1b3204cc6ca4033802a00ac00e811f035601642a481b3044200cc52280cf026e40546cf4033800200ac00a811f031a19bc09a81d3039e007425384af0bae053c29b802e802b0004015801d023e06340c1800d036200a400a842b02ea09f404a84af019e053c7e09015011900a6000811f087226c200ac001003a00a409b81ab023e060c11090151b32028c374865d1b2a2e9c006802b03a6063400780e707a62b1c03b803b002a311478180ac805300040068183005606c40e9811f031a09ec0558a290096142c116814f1f4213fc17b80d5005100ae000802b006601b40a881d88067000401581830442007480a81ab026e00cc01c818d1b3e193c11d40398002047c21689b080670004015811f003a04dc0c19015035608846cc80a30e221a7c00684431b82055c0a88149188a35146478ccb03222a3a015c001023e00ac0b8806c805700740d5813709ea042c70a401d803a01cc2498011112100a611c803c804b000408f84a9093e12bc0c68aed0b7e19c406b81608043003408f81ac803b14040bc80010a02007408f84f5031a088c0dc8d69004201cc0f38125012a047c5568b310152006c314802b04f10086000811f0a0213d40c6801d044606e46b481450196233200ec11f011614040d584f5003a0b742748e11162a1c2a00ec501023e13d40d582db02fe384406c81830442086c6cd40159b36090c7ac81070029000608f800080170d540fa40078c52189c1628153057e3f8408240018002001c0e381df036206540d58154800f001c000801d0356002a00ec1d1032a172425381e303a2001c05089c71e69001e0038183000208840d5801d04de363c46388830435007600081ab0162023c6c7821711a9001e00081c904ba065c02f81a90442001c031842b02b2121c257809b00a240546d44007800207240cb81a9044206ac003801d1bf6369416f821a803b07240ca862104ba094c27e8777039a096a003c25d000206ac00384470171001e12e80630919000600080070072018c000825d0cfd001e0e4819504ba00a4005400580d20b8c0024001804a025c000804f000e))) (q (q (ReplayFast.packedGroup 5 0x93c06c850109ea00340078b49007a058408180d30039003e002824f01b22d2401e80510096128c5fd81fd017a36cc5348427049215340cf400d800a14040dc84af009613d46b4824f01b22fec0938e60800b00141258277000a092c07080190012001412580e100b2238c12780070a1628a400684ff01aa0794022858d0472057c037400d80120384074804b00d900160dc8005002a00bc00480e1004500160028183001a003c13b8a23138a283c2ee85ed00e23c1a007c1c5003100160dc8007002a002401080e10a1609f40f88045000a000c0074021802a06e408f800911c60084001802380b201140344021801212bc04d84f502b2032a00ac277005d001e0088027002a001c00cc003002612ba003c0270c4e18a412b8017006a007c0c18025000e008402181d1002a00ac011803f04d204a408184fd0886087c16185590031008e01386270c52095c00b801f030600940038021001a010c0e880150262270c05383bd03f613d4221816b15da1264045812100c600640958361006600e40118037033e012201cc043002a00e40cf81088073074400a8245005e14146f040378046051c275811a8067018c02181e88057009c313862904ae005c01a801f001a009400a80c301a609541358129026204441de80a68043009c00680250c52010c31380150042056406480c301a6095413583fd1056004400b8039006204c4094802b15323bf400183bc804318a4313802104ae0042010c011004e0ffc004800d030600940218021002a005c01c8521000e007c2ab80330b56030406880a702060dca019c02b003e009c00680250c5218840108627002a04c41348103071e058425182028057009c02180150889009e01286290086008431380150022095c01980270a4200ac00388211f2500ce31386290022095c021801501d200040c3887302dd00ae3138629004a004412b8043004200540138521000e156a013c0430c4e060c76a8d7501e1000e1f083d307c6003400984a90b9e127c0128045009e00440358037000608041308265040e076c0158033004e08ec1d0842b00de093c01d4027802612a400883e3093e0f4c1f0806b006e000c10382010b9e0034013803383b6011441782930432010c11d4027802612a400883e3093e0f4c1f0806b006e000c02f826503b6081c1008273009e01140048027035e10ac0fc806d0c5202cc123402781da00cc3b580770cb23a7c33d802718f201bc05a402781da024c0c48185015e28ec013403381da2dd45b080330312063c0c28b9a80671d9407e8b8e80070f4c0068013011612a42e4801107c6127c1f0806b006e017c22b804f008a) (ReplayFast.packedGroup 3 0x34c12a80470cd2000c0e2800703aa072406985cb0002002c008400d8012016c00984a88013000c00385c9000b047c0ea40038036000c014804b000a02142574003803600340128001001200440358017003e00c401a82f902c60994096857510ee0604092809500060582004c00d0b1a002413b814c801b000430e800701220042002c11f00960154257802d05c50006012800100120014280811f008a004c25784f5000601641404001800a3ec40008005037205f40e28d688003047c003800d03aa17240e380010951003600285010372003427a8d68801b0014006850109ea003c00a82e3017600b402a4015800a)) (q (ReplayFast.packedGroup 1 0x71c00240018002003413b40018012000408f804b095100060008003000e047c04c40018012000c0008007038a075425387f3095207241e989a90192) (ReplayFast.packedGroup 0 0x380030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26712 : (runProg 6 (evenMask 217) (s26712,get4 s26712 0) p26712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h40 h47 h54 h55 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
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
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26712 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4344,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z5630 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R Z6881 u47 47),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7698,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4704,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6104,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z7061,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3420⟩,⟨⟨(R u1 Z398 1),Z5266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,Z6452,Z1353,Z1353⟩,⟨Z2454,(R Z7277 u55 55),Z2454,Z2454⟩,Z3689⟩,⟨⟨(R Z647 u109 109),(R (R Z5401 u26 26) u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1602 u127 127),Z6753,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2694,(R Z7491 u28 28),Z2694,Z2694⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5790 u107 107) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1831 40),Z6899,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 Z3195 126),(R (R Z7738 u28 28) u47 47),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z291,Z4954,Z291,Z291⟩,⟨Z1121,(R Z6196 u28 28),Z1121,Z1121⟩,⟨(R u106 Z2164 106),(R Z7129 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3472⟩,⟨⟨(R u106 Z473 106),(R (R Z5321 u26 26) u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1389,(R Z6544 u28 28),Z1389,Z1389⟩,⟨(R u121 Z2547 121),(R Z7322 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩,⟨⟨Z689,Z5431,Z689,Z689⟩,⟨Z1650,(R Z6790 u47 47),Z1650,Z1650⟩,⟨(R u126 Z2818 126),(R Z7524 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z974 20),Z5960,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1868,(R Z6943 u47 47),Z1868,Z1868⟩,⟨Z3317,(R (R Z7765 u28 28) u55 55),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z321 71),(R Z5034 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z6280,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2250,(R Z7192 u28 28),Z2250,Z2250⟩,Z3533⟩,⟨⟨(R u76 Z575 76),(R (R Z5347 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1481,(R Z6652 u55 55),Z1481,Z1481⟩,⟨(R Z2634 u55 55),(R Z7382 u55 55),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3809⟩,⟨⟨(R u71 Z739 71),(R Z5460 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z6817 u55 55),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2947 57),(R Z7585 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4632 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1050,Z6024,Z1050,Z1050⟩,⟨(R u40 Z1928 40),(R Z6994 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3372,(R Z7812 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5213 u107 107),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1222,Z6360,Z1222,Z1222⟩,⟨(R (R Z2318 u47 47) u61 61),Z7241,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,Z3617⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,(R Z6730 u55 55),Z1553,Z1553⟩,⟨Z2666,(R Z7449 u28 28),Z2666,Z2666⟩,Z3864⟩,⟨⟨(R u76 Z785 76),Z5519,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u106 Z1752 106),(R (R Z6847 u28 28) u55 55),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7627 u47 47),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4296 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4371,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R Z5678 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),Z6886,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3106,Z7705,Z3106,Z3106⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4921 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,Z6120,Z1106,Z1106⟩,⟨(R u71 Z2022 71),Z7078,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3427⟩,⟨⟨(R u65 Z422 65),(R Z5286 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1361,Z6472,Z1361,Z1361⟩,⟨Z2490,(R Z7292 u55 55),Z2490,Z2490⟩,Z3696⟩,⟨⟨Z652,(R (R (R Z5408 u26 26) u90 90) u117 117),Z652,Z652⟩,⟨Z1606,Z6757,Z1606,Z1606⟩,⟨(R Z2713 u120 120),Z7499,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4443,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5812 u107 107) u117 117),Z917,Z917⟩,⟨Z1846,Z6909,Z1846,Z1846⟩,⟨(R u126 Z3203 126),(R Z7742 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z296,Z4960,Z296,Z296⟩,⟨Z1126,(R Z6224 u47 47),Z1126,Z1126⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7145,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3505⟩,⟨⟨(R u106 Z484 106),(R (R Z5327 u26 26) u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1393,(R (R Z6568 u28 28) u55 55),Z1393,Z1393⟩,⟨(R Z2582 u54 54),Z7334,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3776⟩,⟨⟨(R Z702 u110 110),Z5436,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1656,(R Z6796 u28 28),Z1656,Z1656⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7530 u28 28) u55 55),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4532,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z982 20),Z5972,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1879,(R Z6956 u47 47),Z1879,Z1879⟩,⟨Z3322,Z7769,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5195 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z6292 u55 55),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2268 u12 12) u42 42),Z7202,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3591⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1495,(R Z6692 u47 47),Z1495,Z1495⟩,⟨Z2645,Z7404,Z2645,Z2645⟩,Z3828⟩,⟨⟨(R u71 Z746 71),(R Z5479 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z6831,Z1712,Z1712⟩,⟨(R u121 Z2956 121),(R Z7589 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4267 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4650,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,Z6040,Z1070,Z1070⟩,⟨(R Z1949 u54 54),(R Z6999 u28 28),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z3378,(R Z7827 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z342 7),(R Z5238 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),(R Z6392 u47 47),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2351 62),(R Z7248 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3633⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u63 Z1560 63),Z6737,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u56 Z2671 56),(R Z7458 u47 47),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3874⟩,⟨⟨(R u76 Z796 76),Z5591,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1757,(R Z6855 u55 55),Z1757,Z1757⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7649 u28 28) u47 47),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4391 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z5719 u107 107),Z859,Z859⟩,⟨Z1822,Z6890,Z1822,Z1822⟩,⟨Z3117,(R Z7727 u47 47),Z3117,Z3117⟩⟩,⟨⟨Z247,(R (R Z4941 u26 26) u90 90),Z247,Z247⟩,⟨Z1110,(R Z6160 u47 47),Z1110,Z1110⟩,⟨(R u56 (R u40 Z2042 40) 56),Z7088,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3443⟩,⟨⟨(R u65 Z431 65),(R Z5308 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z6508,Z1373,Z1373⟩,⟨(R (R Z2504 u104 104) u110 110),Z7300,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3727⟩,⟨⟨Z663,Z5420,Z663,Z663⟩,⟨(R (R Z1630 u30 30) u64 64),Z6765,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7513,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4455 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5823 u109 109),Z958,Z958⟩,⟨Z1853,(R Z6922 u28 28),Z1853,Z1853⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7750 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4975 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z6244,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2193,(R Z7155 u47 47),Z2193,Z2193⟩,Z3519⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1439 76),Z6588,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2598,(R Z7355 u28 28),Z2598,Z2598⟩,Z3784⟩,⟨⟨(R u7 Z707 7),Z5441,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6804,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z7551 u55 55),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4590 u107 107) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5988,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1919 u109 109),Z6976,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3333,(R Z7781 u55 55),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5201 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,Z6308,Z1177,Z1177⟩,⟨(R u106 Z2282 106),(R Z7217 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3606⟩,⟨⟨(R u76 Z586 76),(R (R Z5358 u26 26) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1499,(R Z6712 u55 55),Z1499,Z1499⟩,⟨Z2656,Z7416,Z2656,Z2656⟩,Z3835⟩,⟨⟨Z754,Z5509,Z754,Z754⟩,⟨(R Z1736 u42 42),Z6837,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2960 121),(R (R Z7594 u28 28) u47 47),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u117 117),Z6056,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7015 u55 55),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3385,(R Z7832 u55 55),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z362 71),Z5245,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z6412 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2364 62),(R (R Z7256 u28 28) u55 55),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3642⟩,⟨⟨Z609,(R (R (R Z5390 u26 26) u90 90) u109 109),Z609,Z609⟩,⟨(R u63 Z1572 63),Z6744,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u20 Z2676 20),(R Z7467 u55 55),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3878⟩,⟨⟨(R u76 Z802 76),Z5602,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1770,Z6863,Z1770,Z1770⟩,⟨(R u57 Z3033 57),(R Z7672 u55 55),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4404,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z880 20),Z5732,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1827,Z6894,Z1827,Z1827⟩,⟨(R Z3121 u122 122),(R Z7733 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z287,(R (R (R Z4948 u26 26) u90 90) u117 117),Z287,Z287⟩,⟨Z1115,Z6180,Z1115,Z1115⟩,⟨Z2083,Z7100,Z2083,Z2083⟩,Z3458⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5316 u26 26) u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1379,Z6528,Z1379,Z1379⟩,⟨(R u57 Z2518 57),Z7309,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨Z679,Z5425,Z679,Z679⟩,⟨Z1639,Z6772,Z1639,Z1639⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7518,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z4115⟩⟩,⟨⟨⟨Z35,(R Z4478 u107 107),Z35,Z35⟩,⟨(R Z968 u84 84),Z5855,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1860,(R Z6931 u55 55),Z1860,Z1860⟩,⟨(R u126 Z3302 126),(R Z7757 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4985,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z6256 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u47 47),Z7173,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3527⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6628 u55 55),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2611 u122 122),(R Z7367 u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3803⟩,⟨⟨(R u7 Z719 7),Z5447,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z6811,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2939 57),(R Z7578 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4615 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z6004,Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6989 u47 47),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3352,(R (R Z7795 u47 47) u55 55),Z3352,Z3352⟩⟩,⟨⟨Z334,(R (R Z5206 u26 26) u90 90),Z334,Z334⟩,⟨(R u20 Z1193 20),(R Z6340 u47 47),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u76 Z2286 76),(R Z7237 u55 55),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3613⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1541 126),Z6719,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2662,(R Z7443 u55 55),Z2662,Z2662⟩,Z3859⟩,⟨⟨(R Z780 u12 12),Z5514,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,(R Z6841 u28 28),Z1744,Z1744⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7602 u47 47),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4679 u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1082,Z6072,Z1082,Z1082⟩,⟨Z1977,(R Z7033 u55 55),Z1977,Z1977⟩,Z3412⟩,⟨⟨(R u71 Z368 71),Z5256,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z6428,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7266,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3649⟩,⟨⟨Z625,(R (R (R Z5395 u26 26) u90 90) u109 109),Z625,Z625⟩,⟨Z1590,Z6749,Z1590,Z1590⟩,⟨(R u56 Z2683 56),(R Z7485 u55 55),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3882⟩,⟨⟨(R u1 Z814 1),(R Z5618 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z6868 u55 55),Z1790,Z1790⟩,⟨(R u121 Z3059 121),(R Z7693 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4336 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5632,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R (R Z6882 u47 47) u55 55),Z1814,Z1814⟩,⟨(R (R Z3097 u28 28) u64 64),Z7699,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6108,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z7064,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3422⟩,⟨⟨(R u65 Z415 65),(R (R Z5277 u107 107) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,(R Z6456 u28 28),Z1355,Z1355⟩,⟨(R u40 Z2469 40),(R Z7282 u55 55),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3690⟩,⟨⟨(R Z649 u109 109),(R (R Z5403 u26 26) u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1603 u127 127),(R Z6754 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2695,Z7493,Z2695,Z2695⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4434 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R Z5796 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1835 40),(R Z6900 u55 55),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u126 Z3197 126),(R Z7739 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z293,Z4955,Z293,Z293⟩,⟨Z1123,Z6200,Z1123,Z1123⟩,⟨(R u106 Z2171 106),(R Z7130 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3498⟩,⟨⟨(R u76 Z477 76),(R (R Z5322 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,(R Z6548 u28 28),Z1390,Z1390⟩,⟨(R u121 Z2548 121),Z7325,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨Z692,Z5432,Z692,Z692⟩,⟨Z1653,Z6793,Z1653,Z1653⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7527 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z976 20),Z5961,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1869 u104 104),(R Z6945 u55 55),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z3318,(R (R Z7766 u28 28) u47 47),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z322 71),Z5037,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z6281 u47 47),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z7193,Z2259,Z2259⟩,Z3534⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1484,(R Z6664 u47 47),Z1484,Z1484⟩,⟨(R Z2635 u55 55),(R Z7392 u47 47),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3823⟩,⟨⟨(R u71 Z740 71),(R (R Z5473 u107 107) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z6818,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7586,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4635 u109 109) u117 117),Z88,Z88⟩,⟨Z1051,(R Z6028 u55 55),Z1051,Z1051⟩,⟨Z1931,(R Z6995 u28 28),Z1931,Z1931⟩,⟨Z3373,Z7813,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z339 7),Z5216,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z6368,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z7245 u47 47),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,Z3619⟩,⟨⟨(R u76 Z595 76),(R (R Z5371 u26 26) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1554,Z6733,Z1554,Z1554⟩,⟨(R u56 Z2667 56),(R (R Z7450 u28 28) u47 47),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3866⟩,⟨⟨Z788,Z5587,Z788,Z788⟩,⟨(R u106 Z1753 106),Z6849,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z3020 57),(R Z7629 u55 55),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4372,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z5687,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z6887,Z1818,Z1818⟩,⟨Z3114,Z7714,Z3114,Z3114⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4930,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z6128,Z1107,Z1107⟩,⟨(R u71 Z2023 71),(R Z7081 u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3428⟩,⟨⟨(R u65 Z424 65),(R (R Z5288 u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z6484 u47 47),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7295,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3716⟩,⟨⟨Z653,(R (R Z5410 u26 26) u90 90),Z653,Z653⟩,⟨Z1614,Z6758,Z1614,Z1614⟩,⟨(R (R Z2714 u84 84) u120 120),Z7501,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),(R Z5817 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1847,Z6911,Z1847,Z1847⟩,⟨(R u126 Z3208 126),(R Z7744 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z297,Z4966,Z297,Z297⟩,⟨Z1127,(R Z6232 u55 55),Z1127,Z1127⟩,⟨(R (R u106 Z2186 106) u122 122),Z7148,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3512⟩,⟨⟨Z493,(R (R Z5328 u26 26) u90 90),Z493,Z493⟩,⟨(R u76 Z1426 76),Z6572,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2584,(R Z7340 u47 47),Z2584,Z2584⟩,Z3778⟩,⟨⟨(R Z703 u110 110),Z5437,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1657,Z6799,Z1657,Z1657⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7536 u47 47),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4536,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z983 20),Z5976,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1885,(R Z6958 u55 55),Z1885,Z1885⟩,⟨Z3324,Z7772,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5196 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z6296,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2279 106),Z7204,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3593⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1496,(R Z6700 u55 55),Z1496,Z1496⟩,⟨Z2646,Z7405,Z2646,Z2646⟩,Z3829⟩,⟨⟨(R u71 Z748 71),(R Z5481 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1713,Z6832,Z1713,Z1713⟩,⟨(R u121 Z2957 121),(R Z7590 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4268 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4652,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),Z6044,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,Z7003,Z1957,Z1957⟩,⟨Z3380,Z7828,Z3380,Z3380⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5240,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6400 u55 55),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),(R Z7250 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3635⟩,⟨⟨Z599,(R (R (R Z5385 u26 26) u90 90) u107 107),Z599,Z599⟩,⟨(R u63 Z1563 63),(R Z6738 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u56 Z2672 56),Z7461,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3875⟩,⟨⟨(R u76 Z797 76),Z5592,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 Z1758 106),Z6856,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7650 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4392 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R Z5721 u107 107) u117 117),Z864,Z864⟩,⟨(R u40 Z1823 40),(R Z6891 u28 28),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z3118 u122 122),(R Z7729 u55 55),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z268,(R (R (R Z4944 u26 26) u90 90) u109 109),Z268,Z268⟩,⟨Z1112,(R Z6168 u55 55),Z1112,Z1112⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z7092 u47 47),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3445⟩,⟨⟨Z436,(R (R Z5313 u26 26) u90 90),Z436,Z436⟩,⟨Z1375,Z6512,Z1375,Z1375⟩,⟨(R (R Z2506 u104 104) u110 110),Z7303,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3729⟩,⟨⟨Z665,(R Z5422 u107 107),Z665,Z665⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6766,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2738,Z7514,Z2738,Z2738⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R (R Z5833 u109 109) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1854,Z6925,Z1854,Z1854⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7751 u28 28) u47 47),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4979,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z6245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z7156,Z2198,Z2198⟩,Z3521⟩,⟨⟨(R Z518 u12 12),(R (R Z5338 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6592 u47 47),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2602,(R Z7356 u28 28),Z2602,Z2602⟩,Z3787⟩,⟨⟨(R u7 Z710 7),Z5443,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z6805 u55 55),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R Z7561 u47 47),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4594 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5992 u28 28),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1920 u117 117),(R Z6979 u47 47),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3335,(R Z7791 u47 47),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5202 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z6312 u28 28),Z1182,Z1182⟩,⟨(R u106 (R u76 Z2283 76) 106),Z7220,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3609⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1530 126),Z6713,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2658,Z7427,Z2658,Z2658⟩,Z3837⟩,⟨⟨Z758,Z5510,Z758,Z758⟩,⟨(R u106 Z1740 106),(R Z6838 u55 55),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2961 121),(R Z7595 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4666,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z6060,Z1076,Z1076⟩,⟨(R (R Z1974 u104 104) u110 110),Z7018,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3386,(R Z7849 u47 47),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z363 71),Z5247,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z6416,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2368 62),Z7258,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3644⟩,⟨⟨Z620,(R (R (R Z5391 u26 26) u90 90) u109 109),Z620,Z620⟩,⟨Z1574,(R Z6745 u47 47),Z1574,Z1574⟩,⟨(R u56 Z2677 56),Z7470,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3879⟩,⟨⟨(R u76 Z803 76),Z5603,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1773,Z6865,Z1773,Z1773⟩,⟨(R u57 Z3034 57),(R Z7684 u55 55),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4407 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5736,Z897,Z897⟩,⟨Z1828,Z6895,Z1828,Z1828⟩,⟨(R Z3123 u122 122),(R Z7734 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z288,(R (R Z4950 u26 26) u90 90),Z288,Z288⟩,⟨Z1116,Z6184,Z1116,Z1116⟩,⟨(R u57 Z2095 57),(R Z7117 u55 55),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3469⟩,⟨⟨(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z464 u12 12) u26 26) u42 42)⟩,⟨Z1381,(R Z6529 u55 55),Z1381,Z1381⟩,⟨(R u121 Z2535 121),Z7311,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨Z680,Z5426,Z680,Z680⟩,⟨Z1640,(R Z6778 u55 55),Z1640,Z1640⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7519 u47 47),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4490,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5918,Z969,Z969⟩,⟨Z1864,Z6934,Z1864,Z1864⟩,⟨(R u126 Z3303 126),(R (R Z7758 u28 28) u55 55),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4991,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z6260,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z7176,Z2242,Z2242⟩,Z3528⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5344 u26 26) u90 90) u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6632,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2612 u122 122),(R Z7369 u55 55),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3805⟩,⟨⟨(R u7 Z722 7),Z5448,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6814,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2940 57),Z7579,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4623 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z6008,Z1044,Z1044⟩,⟨Z1924,(R Z6991 u55 55),Z1924,Z1924⟩,⟨Z3353,(R Z7796 u55 55),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z335 7),Z5208,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6348 u55 55),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u76 Z2287 76),(R Z7238 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3614⟩,⟨⟨(R u76 Z591 76),(R (R Z5366 u26 26) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1542 126),Z6720,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2663,(R Z7444 u28 28),Z2663,Z2663⟩,Z3860⟩,⟨⟨(R Z781 u12 12),Z5515,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u106 Z1746 106),(R Z6844 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7604 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4680 u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1088,Z6076,Z1088,Z1088⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7042,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3413⟩,⟨⟨Z387,Z5261,Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z6440 u47 47),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7271 u55 55),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3651⟩,⟨⟨Z628,(R (R Z5397 u26 26) u90 90),Z628,Z628⟩,⟨Z1591,Z6750,Z1591,Z1591⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7486 u47 47),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3883⟩,⟨⟨(R u1 Z817 1),(R Z5619 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z6878 u47 47),Z1791,Z1791⟩,⟨Z3071,(R (R Z7694 u28 28) u47 47),Z3071,Z3071⟩,(R Z4340 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4356 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z5634 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),Z6884,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3104,Z7701,Z3104,Z3104⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4715 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z6112,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z7070,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3424⟩,⟨⟨(R u65 Z418 65),(R Z5279 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z6460,Z1358,Z1358⟩,⟨(R u40 Z2472 40),(R Z7289 u55 55),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3691⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1604 u127 127),Z6755,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2700,Z7494,Z2700,Z2700⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4435 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5798 u107 107) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1836 40),Z6904,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z3199 126),(R (R Z7740 u28 28) u55 55),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z294,(R Z4958 u109 109),Z294,Z294⟩,⟨Z1124,Z6208,Z1124,Z1124⟩,⟨(R u106 Z2177 106),(R Z7135 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3501⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1391,(R (R Z6560 u28 28) u47 47),Z1391,Z1391⟩,⟨Z2560,(R Z7329 u47 47),Z2560,Z2560⟩,Z3763⟩,⟨⟨(R Z700 u110 110),(R Z5434 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1654,Z6794,Z1654,Z1654⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7528 u28 28) u47 47),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4523 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z977 20),Z5964,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1870 u104 104),Z6948,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z3319,(R (R (R Z7767 u28 28) u47 47) u55 55),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z324 71),Z5040,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z6284 u47 47),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2264 u12 12) u42 42),Z7195,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3575⟩,⟨⟨(R u76 Z578 76),(R (R Z5350 u26 26) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1485,(R Z6672 u55 55),Z1485,Z1485⟩,⟨(R Z2638 u55 55),Z7400,(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3826⟩,⟨⟨(R u71 Z742 71),(R Z5474 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z6829 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2954 121),(R Z7587 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4643 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,Z6032,Z1054,Z1054⟩,⟨(R u40 Z1935 40),(R Z6997 u28 28),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z3375,(R Z7820 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z340 7),Z5222,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6376,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),Z7246,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3620⟩,⟨⟨(R u76 Z596 76),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1555,Z6734,Z1555,Z1555⟩,⟨Z2668,(R Z7451 u28 28),Z2668,Z2668⟩,Z3868⟩,⟨⟨(R u76 Z791 76),(R Z5589 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u106 Z1755 106),Z6852,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 Z3021 57),(R (R Z7631 u47 47) u55 55),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4376,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5696,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1819 40),Z6888,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z3115,(R Z7715 u47 47),Z3115,Z3115⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4939 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z6136,Z1108,Z1108⟩,⟨(R Z2024 u104 104),Z7082,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3430⟩,⟨⟨(R u65 Z427 65),(R Z5290 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R Z6492 u55 55),Z1369,Z1369⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7297 u28 28),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3722⟩,⟨⟨Z654,(R (R (R Z5413 u26 26) u90 90) u117 117),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6762,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7511 u55 55),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4450,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z5818 u109 109),Z943,Z943⟩,⟨Z1848,(R Z6916 u55 55),Z1848,Z1848⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7746 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z298,Z4968,Z298,Z298⟩,⟨Z1128,Z6236,Z1128,Z1128⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7151 u55 55),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3515⟩,⟨⟨(R Z514 u12 12),(R (R Z5333 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1427,Z6576,Z1427,Z1427⟩,⟨(R Z2585 u54 54),(R Z7342 u55 55),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3780⟩,⟨⟨(R Z704 u110 110),Z5438,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1658,Z6802,Z1658,Z1658⟩,⟨(R (R Z2876 u120 120) u127 127),Z7548,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4539 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z986 20),Z5980,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1888,(R Z6961 u28 28),Z1888,Z1888⟩,⟨Z3326,Z7778,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z6300,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2280 106),Z7206,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3594⟩,⟨⟨(R u76 Z583 76),(R (R Z5356 u26 26) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1497,(R (R Z6705 u47 47) u55 55),Z1497,Z1497⟩,⟨Z2649,(R Z7408 u47 47),Z2649,Z2649⟩,Z3830⟩,⟨⟨(R u71 Z749 71),(R Z5482 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u42 42),Z6835,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2958 121),(R Z7591 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u117 117),Z6048,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,(R Z7006 u47 47),Z1969,Z1969⟩,⟨Z3382,(R Z7829 u55 55),Z3382,Z3382⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5241,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6404,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),(R (R Z7254 u28 28) u47 47),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3637⟩,⟨⟨Z603,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z603,Z603⟩,⟨Z1564,Z6740,Z1564,Z1564⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7464,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3876⟩,⟨⟨Z799,(R Z5600 u109 109),Z799,Z799⟩,⟨Z1761,Z6859,Z1761,Z1761⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7654,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4396,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z876 20),(R Z5726 u109 109),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u40 Z1824 40),Z6892,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z3119 u122 122),(R Z7730 u47 47),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z269,(R (R Z4945 u26 26) u90 90),Z269,Z269⟩,⟨Z1113,Z6172,Z1113,Z1113⟩,⟨(R u56 (R u40 Z2047 40) 56),Z7096,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3451⟩,⟨⟨Z440,(R (R Z5314 u26 26) u90 90),Z440,Z440⟩,⟨Z1376,(R Z6521 u47 47),Z1376,Z1376⟩,⟨(R u57 Z2509 57),(R Z7306 u55 55),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3732⟩,⟨⟨(R Z676 u30 30),(R Z5423 u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1637,Z6768,Z1637,Z1637⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7515,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4464,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5839 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1858,Z6926,Z1858,Z1858⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7752 u28 28),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4983 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z6248,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,(R Z7157 u55 55),Z2209,Z2209⟩,Z3522⟩,⟨⟨Z519,(R (R Z5340 u26 26) u90 90),Z519,Z519⟩,⟨Z1447,(R Z6600 u55 55),Z1447,Z1447⟩,⟨(R Z2607 u122 122),(R (R Z7359 u28 28) u47 47),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3789⟩,⟨⟨(R u7 Z713 7),(R Z5445 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6807,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2935 57),(R Z7568 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4602 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5996,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6981 u55 55),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3341,(R Z7793 u55 55),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5203 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1187 20),Z6316,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z7224 u47 47),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3610⟩,⟨⟨(R u76 Z588 76),(R (R Z5361 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1535 126),Z6714,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2660,(R Z7433 u55 55),Z2660,Z2660⟩,Z3854⟩,⟨⟨Z774,(R Z5512 u107 107),Z774,Z774⟩,⟨Z1741,(R Z6839 u28 28),Z1741,Z1741⟩,⟨(R u121 Z2962 121),(R (R Z7596 u28 28) u55 55),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨Z141,Z4667,Z141,Z141⟩,⟨Z1077,(R Z6064 u28 28),Z1077,Z1077⟩,⟨(R Z1975 u110 110),(R Z7021 u55 55),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3388,(R Z7851 u55 55),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z365 71),(R Z5250 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),Z6420,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7262 u47 47),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3645⟩,⟨⟨Z621,(R (R (R Z5392 u26 26) u90 90) u109 109),Z621,Z621⟩,⟨Z1580,(R Z6747 u55 55),Z1580,Z1580⟩,⟨(R u56 Z2678 56),Z7472,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3880⟩,⟨⟨Z808,(R Z5604 u117 117),Z808,Z808⟩,⟨Z1787,(R Z6866 u47 47),Z1787,Z1787⟩,⟨(R u121 Z3046 121),(R Z7689 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4408 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5738,Z909,Z909⟩,⟨(R u40 Z1829 40),Z6897,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7735 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z289,Z4952,Z289,Z289⟩,⟨Z1118,Z6188,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7126,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3470⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1384,(R Z6532 u55 55),Z1384,Z1384⟩,⟨(R u121 Z2541 121),(R Z7317 u47 47),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨Z683,(R Z5427 u117 117),Z683,Z683⟩,⟨Z1643,Z6779,Z1643,Z1643⟩,⟨(R u126 Z2815 126),Z7520,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4494,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z971 20),(R Z5950 u55 55),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1865 u104 104),Z6939,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 Z3306 126),(R (R Z7763 u28 28) u47 47),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4995,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z6268,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,(R Z7178 u28 28),Z2247,Z2247⟩,Z3530⟩,⟨⟨(R u76 Z573 76),(R (R Z5345 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6644 u47 47),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2613,Z7370,Z2613,Z2613⟩,Z3806⟩,⟨⟨(R u71 Z733 71),(R Z5456 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z6815 u47 47),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2945 57),Z7581,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4627 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,Z6016,Z1047,Z1047⟩,⟨(R u40 Z1925 40),(R Z6992 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3355,Z7799,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z336 7),Z5209,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1197 56),Z6352,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u76 Z2288 76),Z7239,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3615⟩,⟨⟨(R u76 Z592 76),(R (R Z5367 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1546 126),Z6724,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2664,(R Z7446 u28 28),Z2664,Z2664⟩,Z3861⟩,⟨⟨(R Z783 u12 12),Z5516,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u106 Z1749 106),(R (R Z6845 u28 28) u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7614,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4688,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1097 u30 30),(R Z6092 u47 47),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7050 u47 47),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3415⟩,⟨⟨(R u1 Z389 1),Z5262,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),Z6444,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7274,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3663⟩,⟨⟨Z631,(R (R Z5398 u26 26) u90 90),Z631,Z631⟩,⟨Z1600,Z6751,Z1600,Z1600⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7488 u55 55),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3884⟩,⟨⟨(R u1 Z823 1),(R Z5625 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,Z6879,Z1792,Z1792⟩,⟨(R Z3092 u64 64),(R Z7695 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4364,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5655 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z6885,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3105,(R Z7702 u47 47),Z3105,Z3105⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z6116,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z7075,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425⟩,⟨⟨(R u65 Z421 65),(R Z5280 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1360,Z6468,Z1360,Z1360⟩,⟨Z2487,(R (R Z7291 u47 47) u55 55),Z2487,Z2487⟩,Z3692⟩,⟨⟨(R Z651 u109 109),(R (R Z5406 u26 26) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1605 u127 127),Z6756,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2706,Z7497,Z2706,Z2706⟩,(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4439 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5803 u107 107) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1837 40),Z6905,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u126 Z3201 126),(R Z7741 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z295,Z4959,Z295,Z295⟩,⟨Z1125,Z6212,Z1125,Z1125⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7142 u47 47),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3503⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5325 u26 26) u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1392,(R (R Z6565 u28 28) u55 55),Z1392,Z1392⟩,⟨(R Z2581 u54 54),(R Z7333 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3775⟩,⟨⟨(R Z701 u110 110),(R Z5435 u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1655,Z6795,Z1655,Z1655⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7529 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4527,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z980 20),Z5968,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1871,Z6953,Z1871,Z1871⟩,⟨Z3321,(R (R Z7768 u28 28) u55 55),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5193 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z6288,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7201 u55 55),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3589⟩,⟨⟨(R u76 Z579 76),(R (R Z5352 u26 26) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1487,(R Z6689 u47 47),Z1487,Z1487⟩,⟨Z2643,Z7403,Z2643,Z2643⟩,Z3827⟩,⟨⟨(R u71 Z745 71),(R Z5475 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6830,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2955 121),(R Z7588 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z6036,Z1060,Z1060⟩,⟨(R u40 Z1937 40),(R (R Z6998 u28 28) u47 47),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3376,(R Z7822 u55 55),Z3376,Z3376⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5224,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6380,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z7247 u55 55),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3632⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u63 Z1557 63),Z6735,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u20 Z2670 20),Z7454,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3873⟩,⟨⟨(R u76 Z795 76),(R Z5590 u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u106 Z1756 106),(R Z6853 u47 47),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z3022 57),(R Z7646 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4380,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5718 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z6889,Z1820,Z1820⟩,⟨Z3116,(R Z7717 u55 55),Z3116,Z3116⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4940 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,Z6148,Z1109,Z1109⟩,⟨(R u40 Z2041 40),Z7084,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3441⟩,⟨⟨(R u65 Z428 65),Z5305,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z6500,Z1372,Z1372⟩,⟨(R Z2503 u110 110),Z7298,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3725⟩,⟨⟨Z657,Z5419,Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6763 u55 55),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4452,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,(R Z5821 u109 109),Z956,Z956⟩,⟨Z1852,Z6920,Z1852,Z1852⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R Z7747 u28 28) u55 55),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4971 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z6240,Z1129,Z1129⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7154,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3517⟩,⟨⟨(R Z515 u12 12),(R (R Z5335 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1430 76),Z6580,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2586 u54 54),Z7346,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3783⟩,⟨⟨Z705,(R Z5439 u117 117),Z705,Z705⟩,⟨Z1659,(R Z6803 u47 47),Z1659,Z1659⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7549 u47 47),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z989 20),Z5984,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1893,(R Z6972 u28 28),Z1893,Z1893⟩,⟨Z3328,(R Z7779 u47 47),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z6304,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z7216,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3596⟩,⟨⟨(R u76 Z584 76),(R (R Z5357 u26 26) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1498,(R (R Z6708 u47 47) u55 55),Z1498,Z1498⟩,⟨Z2651,(R Z7413 u28 28),Z2651,Z2651⟩,Z3833⟩,⟨⟨(R u71 Z751 71),(R Z5486 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,(R Z6836 u47 47),Z1735,Z1735⟩,⟨(R u121 Z2959 121),(R Z7593 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),Z6052,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1971 u104 104) u110 110),Z7012,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3384,(R (R Z7831 u47 47) u55 55),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z361 71),Z5242,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z6408,Z1235,Z1235⟩,⟨(R u62 Z2362 62),(R Z7255 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3641⟩,⟨⟨Z606,(R (R (R Z5388 u26 26) u90 90) u107 107),Z606,Z606⟩,⟨(R u63 Z1566 63),Z6741,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u20 Z2675 20),(R Z7465 u47 47),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3877⟩,⟨⟨Z800,Z5601,Z800,Z800⟩,⟨Z1765,Z6861,Z1765,Z1765⟩,⟨(R u57 Z3032 57),(R Z7657 u47 47),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4400,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z877 20),(R Z5730 u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u40 Z1825 40),Z6893,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z3120 u122 122),(R (R Z7731 u47 47) u55 55),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z270,(R (R Z4946 u26 26) u90 90),Z270,Z270⟩,⟨Z1114,Z6176,Z1114,Z1114⟩,⟨(R u40 Z2052 40),(R Z7097 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3456⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5315 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1378,(R Z6524 u47 47),Z1378,Z1378⟩,⟨(R u57 Z2512 57),Z7307,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨(R Z677 u30 30),Z5424,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1638,Z6770,Z1638,Z1638⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7516,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4469,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z5841,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1859,Z6928,Z1859,Z1859⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R (R Z7753 u28 28) u55 55),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4984,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z6252,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u47 47),(R Z7167 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3524⟩,⟨⟨(R u76 Z522 76),(R (R Z5341 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1461,Z6604,Z1461,Z1461⟩,⟨(R Z2608 u122 122),(R Z7360 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3801⟩,⟨⟨(R u7 Z716 7),(R Z5446 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z6808 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2936 57),(R Z7575 u47 47),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4607 u107 107) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z6000,Z1023,Z1023⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6982 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3351,(R Z7794 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1191 56),Z6324,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2285,Z7227,Z2285,Z2285⟩,Z3611⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5364 u26 26) u90 90) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1536 126),Z6717,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2661,Z7437,Z2661,Z2661⟩,Z3858⟩,⟨⟨(R Z779 u12 12),(R Z5513 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u106 Z1743 106),(R Z6840 u28 28),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 Z2963 121),Z7601,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4668,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,Z6068,Z1079,Z1079⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7024 u47 47),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3390,(R (R Z7852 u47 47) u55 55),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z366 71),Z5253,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z6424,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z7264 u55 55),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3647⟩,⟨⟨Z623,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z623,Z623⟩,⟨Z1585,Z6748,Z1585,Z1585⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7473 u55 55),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3881⟩,⟨⟨Z811,(R (R Z5617 u107 107) u109 109),Z811,Z811⟩,⟨Z1788,Z6867,Z1788,Z1788⟩,⟨(R u121 Z3048 121),(R Z7690 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4416,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5748 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1830 40),(R Z6898 u47 47),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R Z7737 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z290,Z4953,Z290,Z290⟩,⟨Z1119,Z6192,Z1119,Z1119⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7127 u55 55),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3471⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5320 u26 26) u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1388,(R Z6536 u28 28),Z1388,Z1388⟩,⟨(R u121 Z2542 121),Z7320,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨Z686,Z5429,Z686,Z686⟩,⟨Z1649,Z6782,Z1649,Z1649⟩,⟨(R u126 Z2816 126),(R Z7521 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),Z5956,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1866 u104 104),Z6942,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7764 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z5005,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z6272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,Z7179,Z2248,Z2248⟩,Z3531⟩,⟨⟨(R u76 Z574 76),(R (R Z5346 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6648,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2623,Z7379,Z2623,Z2623⟩,Z3808⟩,⟨⟨(R u71 Z736 71),Z5459,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z6816,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2946 57),Z7584,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4628 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R Z6020 u47 47),Z1049,Z1049⟩,⟨(R u40 Z1926 40),(R Z6993 u28 28),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z3359,(R Z7802 u55 55),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z337 7),Z5210,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6356,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2316 u47 47) u61 61),Z7240,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,Z3616⟩,⟨⟨(R u76 Z593 76),(R (R Z5368 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1547 u90 90),Z6727,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2665,(R Z7447 u28 28),Z2665,Z2665⟩,Z3862⟩,⟨⟨(R Z784 u12 12),(R Z5517 u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1750,(R Z6846 u28 28),Z1750,Z1750⟩,⟨Z3018,(R Z7615 u47 47),Z3018,Z3018⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4696 u117 117),Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6100 u55 55),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z7056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3417⟩,⟨⟨(R u1 Z392 1),Z5263,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z6448 u55 55),Z1341,Z1341⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7276,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3677⟩,⟨⟨Z646,(R (R (R Z5399 u26 26) u90 90) u117 117),Z646,Z646⟩,⟨(R Z1601 u127 127),Z6752,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u20 Z2686 20),Z7490,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3885⟩,⟨⟨(R u65 Z840 65),(R Z5626 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R Z6880 u55 55),Z1797,Z1797⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7696 u28 28) u55 55),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4343⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26712 ok26712)
