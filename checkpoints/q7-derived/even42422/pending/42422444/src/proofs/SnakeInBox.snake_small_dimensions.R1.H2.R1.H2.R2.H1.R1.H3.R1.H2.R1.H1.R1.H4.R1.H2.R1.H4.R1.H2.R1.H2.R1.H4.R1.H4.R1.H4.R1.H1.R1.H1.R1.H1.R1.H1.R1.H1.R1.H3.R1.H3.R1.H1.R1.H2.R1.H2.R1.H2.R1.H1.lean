import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s28136 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1053936880133685292) (lf 548869) (lf 548869)) (node (lf 11208507526) (lf 123157785346106) (lf 11208507526) (lf 11208507526)) (node (lf 14027448521) (lf 1130534358689366042) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 7969885229540465754124) (lf 7986798679) (lf 7986798679))) (node (node (lf 11611119757) (lf 14228217940) (lf 11611119757) (lf 11611119757)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (node (lf 136903762026697) (lf 16443113520) (lf 136903762026697) (lf 136903762026697)) (node (lf 3449251) (lf 12349292570) (lf 3449251) (lf 3449251))) (node (node (lf 14563860629) (lf 1138814) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 8634103167064992415834) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 891794094777597960) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 1044936279760633894) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 109962706092076) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 138002668584968) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 130854232637448) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359091) (lf 936857586492899398) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 1035930177937129530) (lf 1597579) (lf 1597579)) (node (lf 1333122666856742920) (lf 109964048269376) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14698586323) (lf 1103478676735262756) (lf 14698586323) (lf 14698586323)) (node (lf 141303956185305) (lf 8781397857995132813332) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187857) (lf 1138774) (lf 1187857) (lf 1187857)) (node (lf 2523172) (lf 8412697198885266473044) (lf 2523172) (lf 2523172)) (node (lf 104576584816600607743361050) (lf 1103490773108179006) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 104464342564896) (lf 3260687) (lf 3260687))) (node (node (lf 50029725442067) (lf 109961632350236) (lf 50029725442067) (lf 50029725442067)) (node (lf 7121298999747529801888) (lf 126458870415456) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616135) (lf 747685501624123400) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 114360350015526) (lf 3178833) (lf 3178833))) (node (node (lf 106113677910173) (lf 1116987273641639980) (lf 106113677910173) (lf 106113677910173)) (node (lf 128107668971721) (lf 1130500272888872972) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726117) (lf 972886377069330440) (lf 15906726117) (lf 15906726117)) (node (lf 3375485) (lf 8781541996272953114686) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 1035933476740448320) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8634085138372831739968) (lf 1417261) (lf 1417261)) (node (lf 12544200349672429731860) (lf 138001058676774) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056379) (lf 6493992586751244533782) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 1053965467436007520) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559963) (lf 128657088397396) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401323098192) (lf 16443293766) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522845) (lf 7969759141945038684196) (lf 3522845) (lf 3522845))) (node (node (lf 6862900449933387776138) (lf 9150593952646429409308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1017928978064261315) (lf 1053968765098475622) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143297191) (lf 972867685371379720) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 12349472816) (lf 3277145) (lf 3277145))) (node (node (lf 6644097059) (lf 9150611975841031946284) (lf 6644097059) (lf 6644097059)) (node (lf 14698504387) (lf 1130507970007253012) (lf 14698504387) (lf 14698504387)) (node (lf 1007735) (lf 6051225687487578062860) (lf 1007735) (lf 1007735)) (node (lf 9060401163) (lf 7969930297422576746566) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1155211) (lf 13422911560) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 8265096218100487585864) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 138001058709546) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 8560181045397803286550) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5704491029) (lf 15435874315) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 15301640278) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 16846274670) (lf 6778806307) (lf 6778806307)) (node (lf 3375413) (lf 118758262374436) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397517) (lf 8633913990591875072044) (lf 88521223397517) (lf 88521223397517)) (node (lf 127007083520195) (lf 137999849668616) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032805) (lf 909820588183601160) (lf 8121032805) (lf 8121032805)) (node (lf 3424613) (lf 8560226095687728234544) (lf 3424613) (lf 3424613))) (node (node (lf 827429) (lf 105565599039546) (lf 827429) (lf 827429)) (node (lf 5436465227) (lf 16845553686) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 7305658327697637818380) (lf 2056371) (lf 2056371)) (lf 10469212171)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94566456066059) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 1026922978078392378) (lf 3288653861) (lf 3288653861)) (node (lf 15101206673) (lf 1130507970812559392) (lf 15101206673) (lf 15101206673)) (node (lf 16645021926) (lf 118756651761676) (lf 16645021926) (lf 16645021926))) (node (node (lf 647185) (lf 119855827861590) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 128656283091016) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 16443179076) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 7969885237237047148570) (lf 3227913) (lf 3227913))) (node (node (lf 12416458901) (lf 8633850931400998748188) (lf 12416458901) (lf 12416458901)) (node (lf 175926222913568) (lf 126458467762266) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134550210374361710628) (lf 1044916484389896200) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522881) (lf 104464745218086) (lf 3522881) (lf 3522881))) (node (node (lf 10671579287) (lf 8412670155297269645356) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 2056200) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 936853181466918920) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506547) (lf 13960151120) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7158066364012550996100) (lf 12482723851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 8412670166292385923136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 134701180813348) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360920) (lf 891794094777991188) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214731785) (lf 9329164374) (lf 2214731785) (lf 2214731785)) (node (lf 4228177943) (lf 981901275455766612) (lf 4228177943) (lf 4228177943)) (node (lf 137453652033690) (lf 1103500668712976446) (lf 137453652033690) (lf 137453652033690)) (node (lf 3277077) (lf 118757993938976) (lf 3277077) (lf 3277077))) (node (node (lf 85231410240267290920763402) (lf 981870486714236956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933327044768) (lf 1053965466563592288) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 56631493189671) (lf 909815090625380360) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277139) (lf 127554489745446) (lf 3277139) (lf 3277139))) (node (node (lf 12953329821) (lf 119858310889516) (lf 12953329821) (lf 12953329821)) (node (lf 127557845983430) (lf 891789700288266252) (lf 127557845983430) (lf 127557845983430)) (node (lf 15906676909) (lf 972891874627551240) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 8781695118660283990078) (lf 3473789) (lf 3473789)))) (node (node (node (lf 188423) (lf 1116998269764829248) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 8634103152771341254720) (lf 24741897609229) (lf 24741897609229)) (node (lf 134154915848402) (lf 1130512369261789222) (lf 134154915848402) (lf 134154915848402)) (node (lf 208915397443676) (lf 828755799991205910) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 14228111444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345441489) (lf 16845979722) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277089) (lf 7305703376888051138596) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 9150611967044938924060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953868501719538221060) (lf 15704506474) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8781695141208057757862) (lf 792724797103849480) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490139) (lf 104465416306736) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 128654404042796) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 16442884116) (lf 129207314768067) (lf 129207314768067)) (node (lf 1666398940256026706) (lf 828747003226963980) (lf 1666398940256026706) (lf 1666398940256026706)) (node (lf 954848891969896476) (lf 8560262136579375169606) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1155085) (lf 116554004594699) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 116561655005256) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769431) (lf 16845717546) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018049) (lf 6272613645666841002010) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408787) (lf 126453166358630) (lf 14295408787) (lf 14295408787)) (node (lf 8523358271) (lf 15435874390) (lf 8523358271) (lf 8523358271)) (node (lf 15369789635) (lf 738667307118723080) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 93469628776486) (lf 3506485) (lf 3506485))) (node (node (lf 88521223348365) (lf 7822284272944942678060) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035937878814244998) (lf 138000520839176) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608659657) (lf 891809487940616200) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408231) (lf 104465953226814) (lf 3408231) (lf 3408231))) (node (node (lf 125905692565637) (lf 900822188511789114) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 1130494776270176282) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 7305676342096147333132) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 85770362912779)))) (node (node (node (node (lf 1335429) (lf 900822189115768890) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 9150639005135377612858) (lf 7046832167) (lf 7046832167)) (node (lf 6107603027) (lf 1130517866417356832) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 6272586620770541846548) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302673) (lf 123154631229526) (lf 1302673) (lf 1302673)) (node (lf 105564995944592) (lf 981901273039814740) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 134704134553680) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 101165808402580) (lf 102265050841116) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691389089) (lf 1053962168028708954) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474425509) (lf 101165136265224) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 936839987327434790) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 57730333810761) (lf 1103466580496564236) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 1071961172301299720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408249) (lf 891817184522174526) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483101701) (lf 900825487650652224) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 1008911876090413120) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132995625029) (lf 16443015204) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854496202495295672) (lf 108861583835156) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5436088337) (lf 14630469643) (lf 5436088337) (lf 5436088337)) (node (lf 16711688377) (lf 9150593983432754987092) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 134703462531140) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 7010510435711887654948) (lf 3277079) (lf 3277079))) (node (node (lf 87421711769747) (lf 85770363387932) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 1035953267077333092) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 747687700647411720) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 855785095679164458) (lf 3473749) (lf 3473749))) (node (node (lf 123708011454621) (lf 8486511174787770613804) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979607107) (lf 1103500665357533196) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833839) (lf 1044953867785797640) (lf 61030076833839) (lf 61030076833839)) (node (lf 3383707) (lf 1044943972181000260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 981894678989979720) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 126456722931776) (lf 59926672416781) (lf 59926672416781)) (node (lf 134154915848340) (lf 1103500667102363686) (lf 134154915848340) (lf 134154915848340)) (node (lf 2105589) (lf 909828289865531414) (lf 2105589) (lf 2105589))) (node (node (lf 10403111059) (lf 1053967666459263076) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 1053962166686400598) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709555343520) (lf 1103509466014089296) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162411) (lf 101166076166180) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521691) (lf 128653330300956) (lf 51129505521691) (lf 51129505521691)) (node (lf 56630151028807) (lf 134699569741832) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 891803990382395400) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 972874282441408560) (lf 3375457) (lf 3375457))) (node (node (lf 15235080355) (lf 11543756844) (lf 15235080355) (lf 15235080355)) (node (lf 15906463885) (lf 1103478675795738646) (lf 15906463885) (lf 15906463885)) (node (lf 2007251) (lf 84671790792716) (lf 2007251) (lf 2007251)) (node (lf 981870486713761803) (lf 8560262142076933308496) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 9887652990688889487364) (lf 1008922873824018516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 13422477384) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426865737) (lf 1130507971886301232) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 6493992588950267789338) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 1117021359509012586) (lf 14295408773) (lf 14295408773)) (node (lf 8523341871) (lf 128651317035094) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 76970377445384) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 7969786164642314584102) (lf 3424567) (lf 3424567))) (node (node (lf 846763051944411276) (lf 8486367059599694495788) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535120453701) (lf 16442228744) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 1044931877552914440) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391851) (lf 972881985465417790) (lf 3391851) (lf 3391851))) (node (node (lf 125355399856260) (lf 954865384040333370) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 138001058578458) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 7969786150348663422988) (lf 2023543) (lf 2023543)) (lf 900814492534374444)))) (node (node (node (node (lf 1335431) (lf 102263641784378) (lf 1335431) (lf 1335431)) (node (lf 7046733833) (lf 1116994970625966138) (lf 7046733833) (lf 7046733833)) (node (lf 5839151171) (lf 1103509462792863776) (lf 5839151171) (lf 5839151171)) (node (lf 141303956299961) (lf 6125057704176870785044) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302663) (lf 128649974693899) (lf 1302663) (lf 1302663)) (node (lf 12886352016) (lf 1053958868151484500) (lf 12886352016) (lf 12886352016)) (node (lf 50033349713947) (lf 2056376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 7305703374689027883040) (lf 3326221) (lf 3326221))) (node (node (lf 118759605141654) (lf 8412580074508629049372) (lf 118759605141654) (lf 118759605141654)) (node (lf 106115557171377) (lf 125359358771296) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099005867797004452) (lf 720660604922314760) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3457353) (lf 7969885243834116915238) (lf 3457353) (lf 3457353))) (node (node (lf 10625612834976808796176) (lf 1026915279752052780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99135754527527676485877828) (lf 1103473177566429196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742821) (lf 118753161936904) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 7674737351848366751806) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483200005) (lf 981890277923356683) (lf 2483200005) (lf 2483200005)) (node (lf 837764100167843978) (lf 119859653066816) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51133264076821) (lf 1103512761596231716) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007707) (lf 828747003898052630) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 119855223881739) (lf 14026940557) (lf 14026940557)) (node (lf 1414197357364863018) (lf 9150611997831264501844) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 6241820701) (lf 134705744511044) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 8560036937906308562980) (lf 3375389) (lf 3375389))) (node (node (lf 120409073885339) (lf 119857237147676) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 136354743648356) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 855774093314916360) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408215) (lf 855785096081817648) (lf 3408215) (lf 3408215))) (node (node (lf 1335331) (lf 1008900882987483180) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 1103473178103300116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344877774) (lf 828743704692031500) (lf 131407344877774) (lf 131407344877774)) (node (lf 3506559) (lf 1044949469739221060) (lf 3506559) (lf 3506559)))) (node (node (node (lf 106507) (lf 1035937874518523976) (lf 106507) (lf 106507)) (node (lf 11068532857727317475340) (lf 136352327729216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104419557713788998) (lf 1103512761730449446) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007229) (lf 1044917583901917206) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 15301959780) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 1026943867054456918) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 1103509466550960216) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 8560145024297365651492) (lf 3457325) (lf 3457325))) (node (node (lf 10478164982626875817996) (lf 10470015004) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98530627489893313900199942) (lf 134700912082952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 1044926379994693640) (lf 66527500755017) (lf 66527500755017)) (node (lf 3514795) (lf 108863462883376) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 8265006138411358617658) (lf 1351717) (lf 1351717)) (node (lf 129756332376204) (lf 1130514567211335702) (lf 129756332376204) (lf 129756332376204)) (node (lf 2023635) (lf 7010501415318493364236) (lf 2023635) (lf 2023635)) (lf 1035913685262712860))) (node (node (node (lf 11611021453) (lf 1053958870097805396) (lf 11611021453) (lf 11611021453)) (node (lf 3288719399) (lf 8634085142770878251080) (lf 3288719399) (lf 3288719399)) (node (lf 12691900407449987481672) (lf 1130514568956166192) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293443) (lf 7305658335394219212826) (lf 3293443) (lf 3293443))) (node (node (lf 5838725143) (lf 16643981323) (lf 5838725143) (lf 5838725143)) (node (lf 12886466746) (lf 8412724223781565628506) (lf 12886466746) (lf 12886466746)) (node (lf 59930430972003) (lf 1044912086343319560) (lf 59930430972003) (lf 59930430972003)) (node (lf 3440955) (lf 891813892429758502) (lf 3440955) (lf 3440955))) (node (node (lf 2214846487) (lf 864785694911365164) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 134703730999304) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030211084331) (lf 114361557975048) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539307) (lf 114361557975108) (lf 3539307) (lf 3539307))) (node (node (lf 385063) (lf 8634058113476532584506) (lf 385063) (lf 385063)) (node (lf 1712209) (lf 1130512368456482842) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 1044936278015803404) (lf 991351) (lf 991351)) (lf 1035922481355735084))))) (node (node (node (node (node (lf 286739) (lf 11543830572) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 1008908579568877626) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206735) (lf 1103478676466827296) (lf 15101206735) (lf 15101206735)) (node (lf 974951) (lf 108861046964236) (lf 974951) (lf 974951))) (node (node (lf 6346382602072256233604) (lf 1117009264881107028) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 9150611991234194735176) (lf 4228243495) (lf 4228243495)) (node (lf 14564368585) (lf 16845766704) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 104463939911706) (lf 3547567) (lf 3547567))) (node (node (lf 12416458903) (lf 136348502573176) (lf 12416458903) (lf 12416458903)) (node (lf 35738356162593) (lf 125358956118106) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162274341) (lf 936830091722391560) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 1071957877524906022) (lf 3375425) (lf 3375425))) (node (node (lf 10805829787) (lf 954857684774584364) (lf 10805829787) (lf 10805829787)) (node (lf 57729259986953) (lf 134704670638088) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 104458168549384) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391859) (lf 13289062470) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 1035930178205564986) (lf 1335443) (lf 1335443)) (node (lf 1333122667527831560) (lf 900825487046672448) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14295916739) (lf 792723702625468452) (lf 14295916739) (lf 14295916739)) (node (lf 141303956185273) (lf 93468420816916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140957193) (lf 136348502523990) (lf 1140957193) (lf 1140957193)) (node (lf 2523156) (lf 8634058127770183745620) (lf 2523156) (lf 2523156)) (node (lf 12765696388194831515674) (lf 1130512370872401982) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 891800691847757856) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 954848888681562140) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595545776) (lf 1035951068054077536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616103) (lf 792721498568917000) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 118758396592166) (lf 3211601) (lf 3211601))) (node (node (lf 123705863954589) (lf 94566456410156) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044953874766045382) (lf 134702523580428) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1941739) (lf 13288128520) (lf 1941739) (lf 1941739)) (node (lf 3391869) (lf 7969930293024530235454) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 123158187999296) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544182333624451366932) (lf 1130507971215212582) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007725) (lf 6494001593950499291158) (lf 1007725) (lf 1007725))) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 9150639019429028773972) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401323098144) (lf 16845946950) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178785) (lf 828759099465662500) (lf 3178785) (lf 3178785))) (node (node (lf 8043492070650799079562) (lf 8486529180390187106332) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734143692867) (lf 136354877866086) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805189808295) (lf 11006148616) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 1044936280431722544) (lf 3359067) (lf 3359067))) (node (node (lf 10699552938607316860963) (lf 1026915281496997932) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 15772246211) (lf 1103490770289606676) (lf 15772246211) (lf 15772246211)) (node (lf 974947) (lf 6125012663782550487052) (lf 974947) (lf 974947)) (node (lf 864776894657298443) (lf 114362497499206) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1269899) (lf 109960223506504) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 8412670170690432434248) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603593) (lf 1130507971483648042) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884832141374) (lf 114359276273686) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5704425477) (lf 15436177510) (lf 5704425477) (lf 5704425477)) (node (lf 4362592315) (lf 1117018059967332438) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 1103512766159634536) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 8560262117887677497380) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 102266124582956) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486189767) (lf 134701583253512) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258185) (lf 101166881308680) (lf 7047258185) (lf 7047258185)) (node (lf 3457381) (lf 118759067680816) (lf 3457381) (lf 3457381))) (node (node (lf 6778363941) (lf 9150449853951027707962) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 1130534358420930582) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 91268860657676) (lf 1859795) (lf 1859795)) (lf 10470121500)))) (node (node (node (node (lf 1106053) (lf 94567329153068) (lf 1106053) (lf 1106053)) (node (lf 2617548809) (lf 126456320278586) (lf 2617548809) (lf 2617548809)) (node (lf 1008921229322158224) (lf 134700912377888) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 130851279847436) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 119852807929867) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 9150639012831959007304) (lf 4362477613) (lf 4362477613)) (node (lf 16711950553) (lf 134703463465030) (lf 16711950553) (lf 16711950553)) (node (lf 3260681) (lf 118757591285786) (lf 3260681) (lf 3260681))) (node (node (lf 14563942549) (lf 94568469331996) (lf 14563942549) (lf 14563942549)) (node (lf 106115691421881) (lf 1035947769519194202) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134568224772871192612) (lf 738672804676943880) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3547567) (lf 8560145025396877279270) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 8486457131592242069548) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745221) (lf 134705744510984) (lf 57730333745221) (lf 57730333745221)) (node (lf 129207851638955) (lf 972881979022753800) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539315) (lf 1044949475108126800) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1089541) (lf 12483387450) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 116561118134336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981901281160872082) (lf 1103490771363348516) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9445854497302812360888) (lf 936830091722784788) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3288473609) (lf 1026940571136852058) (lf 3288473609) (lf 3288473609)) (node (lf 170432221659174) (lf 8412724220483030745172) (lf 170432221659174) (lf 170432221659174)) (node (lf 137453651968154) (lf 16845881406) (lf 137453651968154) (lf 137453651968154)) (node (lf 3162391) (lf 6272640672762163413028) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 1026906483659030556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602263833815416992) (lf 136354475212896) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 936836688792256520) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 8781695105466144456742) (lf 3375445) (lf 3375445))) (node (node (lf 15100813469) (lf 9150566939844758159404) (lf 15100813469) (lf 15100813469)) (node (lf 1044953874766045382) (lf 1130512367516958732) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1941677) (lf 13959299080) (lf 1941677) (lf 1941677)) (node (lf 3506557) (lf 936857579513495620) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319495) (lf 105562176995392) (lf 319495) (lf 319495)) (node (lf 59926403964965) (lf 125357211287616) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098997070630109332) (lf 1130514568285077542) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105595) (lf 96767089967126) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 123154363039840) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 1117009264277127252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622460577) (lf 1103500669920936016) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359011) (lf 7674638258362913259556) (lf 3359011) (lf 3359011))) (node (node (lf 1286173) (lf 1026906485403975708) (lf 1286173) (lf 1286173)) (node (lf 11953940559313576148996) (lf 1117021358905032810) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076843046387410583718) (lf 101166210138120) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 8560145030894435418160) (lf 3539291) (lf 3539291))) (node (node (lf 15235063971) (lf 9150638997438796218412) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 16845537300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023669) (lf 7010456379322219577356) (lf 2023669) (lf 2023669)) (node (lf 954848892238331932) (lf 8781623065464292442182) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 24740957921293) (lf 116557561380948) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 9150539933640156676168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 1130534359763107882) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 7010483408616565243930) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670547) (lf 15704580202) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341807) (lf 126452293746774) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 747674506507681800) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 828759099599880230) (lf 3522869) (lf 3522869))) (node (node (lf 720662262378037388) (lf 864785692227010604) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035941177416278150) (lf 16443179016) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835915977) (lf 909823886718533640) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 891817192172601406) (lf 3457383) (lf 3457383))) (node (node (lf 94569074278532) (lf 8412670162993851039802) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 1130496975293464602) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 7969759128750899150860) (lf 2040053) (lf 2040053)) (lf 85771236130844)))) (node (node (node (node (lf 1597573) (lf 900822184887795723) (lf 1597573) (lf 1597573)) (node (lf 7046750217) (lf 1053944575842664506) (lf 7046750217) (lf 7046750217)) (node (lf 5704933443) (lf 1103500666699710496) (lf 5704933443) (lf 5704933443)) (node (lf 206716307046488) (lf 7010456383720266088468) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695889) (lf 125353386082390) (lf 1695889) (lf 1695889)) (node (lf 12886352044) (lf 1008922871206690900) (lf 12886352044) (lf 12886352044)) (node (lf 51133398278219) (lf 134704671424600) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 7305658338692754096160) (lf 3244301) (lf 3244301))) (node (node (lf 118757994446996) (lf 837755301054070812) (lf 118757994446996) (lf 118757994446996)) (node (lf 141300197744825) (lf 136354072559706) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307766132901) (lf 891795194289242120) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227975) (lf 972868784883269670) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293663) (lf 954857687458938924) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852041) (lf 1130488178260787212) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224435015574619766954) (lf 108856349327368) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3424633) (lf 936853181466968126) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 954868683179196480) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 12885606464) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132995624981) (lf 16845668388) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 114359142055956) (lf 2056315) (lf 2056315))) (node (node (lf 5436219409) (lf 14630871130) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 8486529211176512684116) (lf 16644571321) (lf 16644571321)) (node (lf 6241869853) (lf 134704133701700) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 7305658340891777351716) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 8265123215508996046876) (lf 102815008792731) (lf 102815008792731)) (node (lf 5570601027) (lf 128658162139236) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118569510) (lf 765702099425329160) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490133) (lf 909828291207708714) (lf 3490133) (lf 3490133))) (node (node (lf 15100813457) (lf 8634085127377715462188) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 16845471756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438324303) (lf 1071975465952673800) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408255) (lf 1044946171204288580) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1630343) (lf 981894675969933323) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 1035933475868033088) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587207) (lf 16443031590) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105581) (lf 12349259798) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 15301640199) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 14630469718) (lf 12953559227) (lf 12953559227)) (node (lf 140752589619360) (lf 1130531063778312272) (lf 140752589619360) (lf 140752589619360)) (node (lf 3195179) (lf 891813892295540772) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 9150638988642703196188) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 137998104625160) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 909818389160312840) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408225) (lf 11811717168) (lf 3408225) (lf 3408225))) (node (node (lf 12013887651) (lf 1116987274044571692) (lf 12013887651) (lf 12013887651)) (node (lf 15906513037) (lf 1130507970141470742) (lf 15906513037) (lf 15906513037)) (node (lf 2007219) (lf 6272613637970259607564) (lf 2007219) (lf 2007219)) (node (lf 981870490002604060) (lf 127557308317776) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 95117487743109) (lf 1008922874092453972) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 1117002666804428872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769417) (lf 134701986119728) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 7305649328194964455450) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 128651921178730) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341855) (lf 16643981398) (lf 8523341855) (lf 8523341855)) (node (lf 15772442819) (lf 909804095508938760) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 8560081975002093977638) (lf 3522871) (lf 3522871))) (node (node (lf 846764701413179532) (lf 8633941012189639344172) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 48933166964805) (lf 16844881928) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093896) (lf 104465953177608) (lf 136355080093896) (lf 136355080093896)) (node (lf 3441003) (lf 12752191550) (lf 3441003) (lf 3441003))) (node (node (lf 125355869642884) (lf 1035930175722405946) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1130507970409906202) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 8560081960708442816524) (lf 8523817079) (lf 8523817079)) (lf 94563771711499)))) (node (node (node (node (lf 1597575) (lf 102260353220619) (lf 1597575) (lf 1597575)) (node (lf 7046832137) (lf 7822320312737077985344) (lf 7046832137) (lf 7046832137)) (node (lf 5839151123) (lf 1130534359092019232) (lf 5839151123) (lf 5839151123)) (node (lf 136905775456473) (lf 6494001592850987663380) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695879) (lf 128652189450326) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 14227783764) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388745191374922) (lf 134705745166440) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3162383) (lf 891813892027105312) (lf 3162383) (lf 3162383))) (node (node (lf 118759605141652) (lf 8486367050803601473564) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115288670369) (lf 9150612004428334268512) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260004) (lf 765696601867108360) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 108862791794726) (lf 3195211) (lf 3195211))) (node (node (lf 10625756950164884652048) (lf 1035922479141011500) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119311039013063) (lf 1103475376589717516) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315742765) (lf 557064) (lf 7315742765) (lf 7315742765)) (node (lf 3539321) (lf 7969885257028256448574) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630683653) (lf 1008911878707740736) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 981890280339488832) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 48933972254741) (lf 1130496976098770982) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 7305631311597431685142) (lf 1007675) (lf 1007675))) (node (node (lf 11879587985) (lf 119856096591962) (lf 11879587985) (lf 11879587985)) (node (lf 1414197357364863002) (lf 1026937271729553492) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 12839366271999406669852) (lf 1103496271203270726) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3391773) (lf 6494019616045590200356) (lf 3391773) (lf 3391773))) (node (node (lf 120407194820755) (lf 9150566931048665137180) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235342531) (lf 15301853284) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 90164517175304) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 101166881472560) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 8486529189186280128556) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 1103478675661520916) (lf 13893198019) (lf 13893198019)) (node (lf 16040935630) (lf 7010429357724455305228) (lf 16040935630) (lf 16040935630)) (node (lf 3539327) (lf 14496235588) (lf 3539327) (lf 3539327)))) (node (node (node (lf 221195) (lf 1053952273028038728) (lf 221195) (lf 221195)) (node (lf 11068532859376786243596) (lf 12885934144) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12618104419557713788950) (lf 1130534359494672422) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1941693) (lf 7674737329858134196246) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 125353386295396) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 15033172054) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1103512765085892696) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 936838887815807012) (lf 3522861) (lf 3522861))) (node (node (lf 10478164980977407000588) (lf 7084387488397454164012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217785703672605851654) (lf 134701180551176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 1071947978161569800) (lf 8121032807) (lf 8121032807)) (node (lf 3539297) (lf 8560181059691454447664) (lf 3539297) (lf 3539297))) (node (node (lf 6778298403) (lf 8412580091001303466042) (lf 6778298403) (lf 6778298403)) (node (lf 15839346828) (lf 1103496267982045206) (lf 15839346828) (lf 15839346828)) (node (lf 2023603) (lf 7305649320498383061004) (lf 2023603) (lf 2023603)) (lf 1053928084040663068))) (node (node (node (lf 95118293049477) (lf 1053958870366240852) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 123158724870216) (lf 4228259887) (lf 4228259887)) (node (lf 123709622493385) (lf 1103496269726875696) (lf 123709622493385) (lf 123709622493385)) (node (lf 3318163) (lf 91269800181786) (lf 3318163) (lf 3318163))) (node (node (lf 10256777031044682629126) (lf 16644137080) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565935583390) (lf 8634085152666482901082) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731139264549) (lf 747678904554258440) (lf 57731139264549) (lf 57731139264549)) (node (lf 3473723) (lf 909828290939273254) (lf 3473723) (lf 3473723))) (node (node (lf 4228128799) (lf 7822320301741961707564) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874311) (lf 138002265882632) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930565173291) (lf 118759604551688) (lf 59930565173291) (lf 59930565173291)) (node (lf 3178861) (lf 118759604551748) (lf 3178861) (lf 3178861))) (node (node (lf 843815) (lf 119859250413626) (lf 843815) (lf 843815)) (node (lf 53331750412361) (lf 1130514567479771162) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 7305766414088694906892) (lf 8523800679) (lf 8523800679)) (lf 1035922481624170540))))) (node (node (node (node (node (lf 548883) (lf 11543085067) (lf 548883) (lf 548883)) (node (lf 15436406918) (lf 125356808634426) (lf 15436406918) (lf 15436406918)) (node (lf 15101206729) (lf 1130500274231050272) (lf 15101206729) (lf 15101206729)) (node (lf 974935) (lf 8560181039900245147660) (lf 974935) (lf 974935))) (node (node (lf 253969) (lf 116557293273172) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 1103509463866605616) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 891797393312874522) (lf 3383707) (lf 3383707))) (node (node (lf 14563942551) (lf 7084324429206577840156) (lf 14563942551) (lf 14563942551)) (node (lf 175926223028272) (lf 9150612001129799385178) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568226422340206660) (lf 972858889278226440) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3408193) (lf 7305766428382346068006) (lf 3408193) (lf 3408193))) (node (node (lf 10805829783) (lf 8043735273822407524396) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 138003205521416) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288167125515646877738) (lf 891817184522125320) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424627) (lf 1044943977549987910) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 1053944576446644282) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 954868679890862144) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 134702523777060) (lf 14295916691) (lf 14295916691)) (node (lf 141303956054201) (lf 7969786154746709934100) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214731789) (lf 9060728918) (lf 2214731789) (lf 2214731789)) (node (lf 20669825044) (lf 119860995244116) (lf 20669825044) (lf 20669825044)) (node (lf 120410684874907) (lf 1130514569895690302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 1044923081460056096) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 8412670146501176623132) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445602264933595545760) (lf 128657893703776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273252903) (lf 87965493886984) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 8560262118987189125158) (lf 3244369) (lf 3244369))) (node (node (lf 12953329823) (lf 8412697176895033917484) (lf 12953329823) (lf 12953329823)) (node (lf 118761216090310) (lf 1130507969470382092) (lf 118761216090310) (lf 118761216090310)) (node (lf 15906726061) (lf 1044943972181000200) (lf 15906726061) (lf 15906726061)) (node (lf 3416479) (lf 114361960628286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 12885426187) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1008911878103760960) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200348022960848916) (lf 134701315031078) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007709) (lf 91269531746326) (lf 1007709) (lf 1007709))) (node (node (lf 5570207763) (lf 15033171979) (lf 5570207763) (lf 5570207763)) (node (lf 105015911211163) (lf 1053958869493825620) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401323032608) (lf 1103509465343000646) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211553) (lf 7010555471708161441828) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539944263818) (lf 8634103132980131954716) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042054213) (lf 15436071014) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 1044925280483049480) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 1071957878195994672) (lf 3391835) (lf 3391835))) (node (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 15772377291) (lf 1130512368053829652) (lf 15772377291) (lf 15772377291)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931)) (node (lf 900805696441352220) (lf 8560226107782356140102) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1400971) (lf 109959619084299) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 8486457146985404858440) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882133) (lf 1130512369530224682) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902529086) (lf 118757322850326) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981046450943836164) (lf 1117019160754192486) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956091) (lf 125352782102614) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 693631310173929480) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 127554355527716) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186389) (lf 9150422824656682041388) (lf 103914386186389) (lf 103914386186389)) (node (lf 927851487757353094) (lf 138000118136840) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032777) (lf 855780690384781320) (lf 8121032777) (lf 8121032777)) (node (lf 3539301) (lf 8560262124484747264048) (lf 3539301) (lf 3539301))) (node (node (lf 6778298373) (lf 8486403096093294919738) (lf 6778298373) (lf 6778298373)) (node (lf 7449747535) (lf 1103469879971020826) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 8560036924712169029644) (lf 1859763) (lf 1859763)) (lf 1116978478555529244)))) (node (node (node (node (lf 1138821) (lf 864793387331960843) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 1035930177333149754) (lf 7046750245) (lf 7046750245)) (node (lf 1728595) (lf 1103490771094913056) (lf 1728595) (lf 1728595)) (node (lf 1693419988264484952) (lf 5682272796012252938260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1187979) (lf 119856096297046) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 136352864600136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885001) (lf 138001998348358) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 6125057710773940551712) (lf 3326217) (lf 3326217))) (node (node (lf 14564139157) (lf 7084387479601361141788) (lf 14564139157) (lf 14564139157)) (node (lf 106115691421873) (lf 128657491050586) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134568226422339960868) (lf 747680004065902600) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3227973) (lf 8781505954281794551846) (lf 3227973) (lf 3227973))) (node (node (lf 12819095703) (lf 8634031084182186917932) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 138004279394312) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234498250) (lf 12751192072) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3252619) (lf 14497022040) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 102263642112058) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 9150539929242110165056) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 1130512369127571492) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 9932668948) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5435957257) (lf 1053962166686400523) (lf 5435957257) (lf 5435957257)) (node (lf 170432221659158) (lf 8634085149367948017748) (lf 170432221659158) (lf 170432221659158)) (node (lf 1126020317460381850) (lf 1103509464806129726) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211543) (lf 6494001601647080685604) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897477251082) (lf 10469687324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 15033417824) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 10737680392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 7305703380186586021930) (lf 3391829) (lf 3391829))) (node (node (lf 106113677893777) (lf 981879285223211052) (lf 106113677893777) (lf 106113677893777)) (node (lf 127557846040777) (lf 1130514566540247052) (lf 127557846040777) (lf 127557846040777)) (node (lf 1957999) (lf 1044949469739221000) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 972886377069330500) (lf 3539325) (lf 3539325)))) (node (node (node (lf 581639) (lf 954873081225707592) (lf 581639) (lf 581639)) (node (lf 59926403964941) (lf 1026926276613275712) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098997070630109332) (lf 1103496269055787046) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056429) (lf 8560081966206000955414) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 123153758814219) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 1008926169741606998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345375905) (lf 972891876976427088) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408169) (lf 7969786163542802956324) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236565) (lf 126454307012636) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 16644030584) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 855775192826560520) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178845) (lf 891809487940780080) (lf 3178845) (lf 3178845))) (node (node (lf 11476983971) (lf 1053936879261270060) (lf 11476983971) (lf 11476983971)) (node (lf 15906513099) (lf 1130534358286712852) (lf 15906513099) (lf 15906513099)) (node (lf 2056437) (lf 7305604284502109274124) (lf 2056437) (lf 2056437)) (node (lf 85770967367708) (lf 127556637229126) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 80999653353768227677749252) (lf 981901276059746388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1026930672914841672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287332425) (lf 134702523875376) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303889002688) (lf 7305631313796454940698) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10537312389) (lf 15704342539) (lf 10537312389) (lf 10537312389)) (node (lf 4228341791) (lf 15704342614) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 765688905285599240) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 7010555472807673069606) (lf 3359031) (lf 3359031))) (node (node (lf 846764701413228692) (lf 8265006130714777223212) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1035941177349128326) (lf 16845832200) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835899593) (lf 936845484885409800) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539303) (lf 909831590682116158) (lf 3539303) (lf 3539303))) (node (node (lf 125355869642914) (lf 8634031091878768312378) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 1130500273828397082) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 93467883945996) (lf 2007269) (lf 2007269)) (lf 837764092583575563)))) (node (node (node (node (lf 1138823) (lf 954865384644313146) (lf 1138823) (lf 1138823)) (node (lf 3288637449) (lf 136351925076026) (lf 3288637449) (lf 3288637449)) (node (lf 5704933395) (lf 16442982432) (lf 5704933395) (lf 5704933395)) (node (lf 141303956300009) (lf 6272613642368306118676) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302667) (lf 125353654517846) (lf 1302667) (lf 1302667)) (node (lf 11879678096) (lf 1026937269984608340) (lf 11879678096) (lf 11879678096)) (node (lf 51133398278171) (lf 118759604838488) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260685) (lf 8560036935707285307424) (lf 3260685) (lf 3260685))) (node (node (lf 972878685320429716) (lf 7822284264148849655836) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691323553) (lf 14630764634) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008067021611234) (lf 909809593067159560) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260743) (lf 11140628518) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293661) (lf 981879282807259180) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874249) (lf 1103472078054785036) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444022773874507946) (lf 111055641018376) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3449251) (lf 972881979022803006) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 954868679756480523) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 105561572687936) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734814781461) (lf 1103509463061299236) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 118757188632596) (lf 1040507) (lf 1040507))) (node (node (lf 10805715085) (lf 1117012563415990362) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 8634103163766457532500) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 134704670638148) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 7674593222366639472676) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 8412697168098940895260) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 9150639028225121796196) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 792723697592205320) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 1044936280029069354) (lf 3539285) (lf 3539285))) (node (node (lf 15101075617) (lf 123156845821996) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 1130534357749841932) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411994831) (lf 15570108424) (lf 131407411994831) (lf 131407411994831)) (node (lf 3441023) (lf 972891874627551300) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9740205138888510980100) (lf 1008916276754251848) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068262641749675245580) (lf 128655746220096) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48934106488855) (lf 16845684774) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105533) (lf 104463671476246) (lf 2105533) (lf 2105533))) (node (node (lf 14161207443) (lf 15301927012) (lf 14161207443) (lf 14161207443)) (node (lf 12685107373) (lf 1117012562409111638) (lf 12685107373) (lf 12685107373)) (node (lf 140752589553824) (lf 1103512764549021776) (lf 140752589553824) (lf 140752589553824)) (node (lf 3244331) (lf 12349374500) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 1053928083168247836) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883331) (lf 134700240912392) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498697) (lf 972868784883023880) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440993) (lf 7674737344151785357360) (lf 3440993) (lf 3440993))) (node (node (lf 15235113123) (lf 7379562422871689527354) (lf 15235113123) (lf 15235113123)) (node (lf 15839396042) (lf 1103490770423824406) (lf 15839396042) (lf 15839396042)) (node (lf 2056439) (lf 7010483400919983849484) (lf 2056439) (lf 2056439)) (node (lf 1026906483658555403) (lf 127557845188696) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 95118293082253) (lf 1026937272333533268) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 119860189937736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12691900403601495457864) (lf 1103490772168654896) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3227907) (lf 6272640667264605274138) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 128652189614186) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405471) (lf 1032278) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442787) (lf 936825693675814920) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 855785095410728998) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 134703462531080) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080077512) (lf 12348588040) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457387) (lf 1071961177267748926) (lf 3457387) (lf 3457387))) (node (node (lf 1368103) (lf 1053944574500323386) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 137999044608026) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 891813890684928012) (lf 8121147495) (lf 8121147495)) (lf 981879282806915083)))) (node (node (node (node (lf 1204363) (lf 981886979388424203) (lf 1204363) (lf 1204363)) (node (lf 1333091880531165192) (lf 900825484362317888) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 6107586579) (lf 1103473179177041956) (lf 6107586579) (lf 6107586579)) (node (lf 136905775456441) (lf 7969741118750436147220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695903) (lf 1106006) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 1117009263874195540) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374874) (lf 134706147819630) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3211535) (lf 1044936279357980704) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 1026943868799320160) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008067021611172) (lf 909811792090447880) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244363) (lf 8560181054193896308774) (lf 3244363) (lf 3244363))) (node (node (lf 10625756967207516225552) (lf 1053936877918928940) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128107132035271) (lf 1130496974353940492) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693613) (lf 127550328700936) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 108864402407486) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 1008911876090232843) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578930204810) (lf 8412724209487914467392) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 51132995510293) (lf 1103478676869480486) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056427) (lf 6125057705276382412822) (lf 2056427) (lf 2056427))) (node (node (lf 14027071633) (lf 1026943869671735392) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957843482) (lf 126458065109076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 7010528450110397169700) (lf 3473693) (lf 3473693))) (node (node (lf 120409073901723) (lf 8412724189696705167388) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 1117018060370149476) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 891802890870751240) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490135) (lf 891813893100847152) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 8634103141776224976940) (lf 2885984291) (lf 2885984291)) (node (lf 14698537163) (lf 134702523645972) (lf 14698537163) (lf 14698537163)) (node (lf 16040902862) (lf 81373255860236) (lf 16040902862) (lf 16040902862)) (node (lf 85770966892555) (lf 1044953867785797700) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 352267) (lf 1053952273296474184) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1116998269160849472) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511405016791359471638) (lf 1103478677137915946) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058959936815292) (lf 7969885235038023893014) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1946329107) (lf 1053968765970890854) (lf 1946329107) (lf 1946329107)) (node (lf 12684992669) (lf 1117015860944044118) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 16443572328) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 7674737337554715590692) (lf 3178801) (lf 3178801))) (node (node (lf 10478164982626875768844) (lf 7822257251347178405932) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98531217821735768226848774) (lf 90168208162824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274569) (lf 792726996127137800) (lf 7047274569) (lf 7047274569)) (node (lf 3375461) (lf 7969930285327948841008) (lf 3375461) (lf 3375461))) (node (node (lf 368677) (lf 8486367067296275890234) (lf 368677) (lf 368677)) (node (lf 15839395980) (lf 1103500666028621846) (lf 15839395980) (lf 15839395980)) (node (lf 2056419) (lf 7969732107153134878732) (lf 2056419) (lf 2056419)) (lf 10469212167))) (node (node (node (lf 10537246853) (lf 14228185172) (lf 10537246853) (lf 10537246853)) (node (lf 3154468903) (lf 9150593976835685220424) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930389) (lf 1130517867491098672) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326211) (lf 6494019610548032061466) (lf 3326211) (lf 3326211))) (node (node (lf 86871553228934) (lf 1106046) (lf 86871553228934) (lf 86871553228934)) (node (lf 12886466718) (lf 123159932829786) (lf 12886466718) (lf 12886466718)) (node (lf 59930162520133) (lf 792714901499052040) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506491) (lf 972878685722574886) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 900814489246040108) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 134704133701640) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076801099) (lf 1507336) (lf 61030076801099) (lf 61030076801099)) (node (lf 3285391) (lf 1507396) (lf 3285391) (lf 3285391))) (node (node (lf 3154436131) (lf 8412724206189379584058) (lf 3154436131) (lf 3154436131)) (node (lf 53331750363153) (lf 1130517866014703642) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800663) (lf 891789696731480076) (lf 8523800663) (lf 8523800663)) (lf 1053936877918584839))))) (node (node (node (node (node (lf 548899) (lf 11543863340) (lf 548899) (lf 548899)) (node (lf 126455045701766) (lf 9150611983537613340730) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027399313) (lf 138001058627616) (lf 14027399313) (lf 14027399313)) (node (lf 16712130791) (lf 111060070252556) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 116556688949259) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 1035937873914544200) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930377) (lf 1103512762401538096) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 7674737332057157451802) (lf 3178761) (lf 3178761))) (node (node (lf 14564139159) (lf 8412490002516081475612) (lf 14564139159) (lf 14564139159)) (node (lf 175926223028256) (lf 1026940570264436826) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134568226422340206628) (lf 9932275720) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440961) (lf 7969849215037097885734) (lf 3440961) (lf 3440961))) (node (node (lf 12819112095) (lf 8265096202707324796972) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874309) (lf 2007048) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176132714901618730) (lf 909831583300042760) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473779) (lf 972891881070067792) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597603) (lf 1053944576715079738) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 8265096213702441074752) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 1130507971080994852) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 8560081965106489327636) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957261) (lf 8456421387) (lf 5435957261) (lf 5435957261)) (node (lf 20669825044) (lf 9150566961834990714964) (lf 20669825044) (lf 20669825044)) (node (lf 137453652033738) (lf 1103496270666399806) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195157) (lf 7674737335355692335136) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 116558702215196) (lf 50031738707987) (lf 50031738707987)) (node (lf 9445602264933595480224) (lf 9150639026026098540640) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808365639) (lf 891800691847462920) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342673) (lf 8781623047872106397734) (lf 3342673) (lf 3342673))) (node (node (lf 10805813393) (lf 8634058105779951190060) (lf 10805813393) (lf 10805813393)) (node (lf 127557309112518) (lf 1103490769752735756) (lf 127557309112518) (lf 127557309112518)) (node (lf 1941733) (lf 1071965570347876360) (lf 1941733) (lf 1941733)) (node (lf 3441021) (lf 118760007204926) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 12886040640) (lf 73735) (lf 73735)) (node (lf 59926672416811) (lf 8486529200181396406336) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544200349672429617172) (lf 1103490771497566246) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 893021) (lf 8560036930209727168534) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 15033524320) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 136353669906516) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944727638820388896) (lf 1103500669518282826) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244321) (lf 792723698934480932) (lf 3244321) (lf 3244321))) (node (node (lf 8043618171440365453450) (lf 125354795368476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042021381) (lf 136355146301546) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394278) (lf 765703198936973320) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 7969849220534656024624) (lf 3440987) (lf 3440987))) (node (node (lf 11476967587) (lf 1035922480751755308) (lf 11476967587) (lf 11476967587)) (node (lf 129207314800843) (lf 1130514567077117972) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 6493947545257412608012) (lf 811091) (lf 811091)) (node (lf 900805692213133323) (lf 118760544075846) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 1663115) (lf 116557292945492) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 8634031099575349706824) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348809) (lf 1130514568553513002) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018081) (lf 6125039693076896153626) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312403) (lf 126452897923174) (lf 10537312403) (lf 10537312403)) (node (lf 4362592303) (lf 1053968763756265558) (lf 4362592303) (lf 4362592303)) (node (lf 15772459235) (lf 720652908340805640) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 828755801064947750) (lf 3473717) (lf 3473717))) (node (node (lf 103914386186381) (lf 837764097147093036) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486430125394151096454) (lf 134701985955848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 96761587040264) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359079) (lf 8781623053369664536624) (lf 3359079) (lf 3359079))) (node (node (lf 125905692565667) (lf 109963645616186) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 1130493676758532122) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 828755799320117260) (lf 1728691) (lf 1728691)) (lf 85770967695388)))) (node (node (node (node (lf 1204357) (lf 864793392365174842) (lf 1204357) (lf 1204357)) (node (lf 3288653833) (lf 128655343566906) (lf 3288653833) (lf 3288653833)) (node (lf 5839167571) (lf 1130512368859136032) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 6125012668180596998164) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187975) (lf 123154362794070) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 13422805064) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867454554312) (lf 138002266783818) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 6493992592248802672672) (lf 3178765) (lf 3178765))) (node (node (lf 14564139169) (lf 8412553052910864777244) (lf 14564139169) (lf 14564139169)) (node (lf 106115691389105) (lf 9150639022727563657306) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132963) (lf 792716001010696200) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342661) (lf 891803990382641190) (lf 3342661) (lf 3342661))) (node (node (lf 855771900802187414) (lf 116559775957036) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 57729259970569) (lf 134706147213320) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234498218) (lf 1044939574134423560) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375481) (lf 15570763880) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 102263910547514) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 954868682575216704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972369429) (lf 1103500666968145956) (lf 48933972369429) (lf 48933972369429)) (node (lf 9187586568371679461560) (lf 7674737328758622568468) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288604689) (lf 1053962168901124186) (lf 3288604689) (lf 3288604689)) (node (lf 170432221462550) (lf 123159530176596) (lf 170432221462550) (lf 170432221462550)) (node (lf 6510321755) (lf 1130534361105285182) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 1116978477548617756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 126459138850916) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1044923081459761160) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 7969786166841337839658) (lf 3424597) (lf 3424597))) (node (node (lf 123705863938193) (lf 8412724198492798189612) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 1130517865075179532) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 14496235528) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 13288128580) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1237127) (lf 109960223178824) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 8634112159970596012096) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154714497172) (lf 1130517866820010022) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056381) (lf 855785094336987158) (lf 2056381) (lf 2056381))) (node (node (lf 14161191059) (lf 1035953267949748324) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 1026940568519524438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752589619408) (lf 16846028880) (lf 140752589619408) (lf 140752589619408)) (node (lf 3457321) (lf 8560081973902582349860) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236557) (lf 1035913684658733084) (lf 18143888236557) (lf 18143888236557)) (node (lf 47834058006599) (lf 16442679304) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 91264028819464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 936845484885573680) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 136350985551916) (lf 12013854883) (lf 12013854883)) (node (lf 14027415693) (lf 1130496975025029142) (lf 14027415693) (lf 14027415693)) (node (lf 2007267) (lf 7453178237092054122508) (lf 2007267) (lf 2007267)) (node (lf 85767678558219) (lf 118761215164496) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 9887580933094851559428) (lf 981901273039798283) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707655931444491223180) (lf 1053952271081717832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769429) (lf 1103486374122078256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 6272631660065350516762) (lf 3187075) (lf 3187075))) (node (node (lf 14295474325) (lf 15704612970) (lf 14295474325) (lf 14295474325)) (node (lf 8523341883) (lf 1117021358502264918) (lf 8523341883) (lf 8523341883)) (node (lf 15504007363) (lf 792710503452475400) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 7305703377987562766374) (lf 3408183) (lf 3408183))) (node (node (lf 846764701413228684) (lf 8412580083304722071596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1646665) (lf 134702925594632) (lf 1646665) (lf 1646665)) (node (lf 136355080093924) (lf 972874282441244680) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359083) (lf 936853188446388286) (lf 3359083) (lf 3359083))) (node (node (lf 1026915284114751620) (lf 116560715481146) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 134702523695130) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 7305703363693911605260) (lf 2007253) (lf 2007253)) (lf 864785690750451723)))) (node (node (node (node (lf 1204359) (lf 954865381221548043) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 12483280954) (lf 7046832165) (lf 7046832165)) (node (lf 6107619411) (lf 16845635616) (lf 6107619411) (lf 6107619411)) (node (lf 141303956299993) (lf 7010483405318030360596) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1695883) (lf 126452897726550) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 1035944469373567060) (lf 105564995944592) (lf 105564995944592)) (node (lf 51133398212635) (lf 2007224) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293453) (lf 828755800662294560) (lf 3293453) (lf 3293453))) (node (node (lf 118759605059732) (lf 8265006121918684200988) (lf 118759605059732) (lf 118759605059732)) (node (lf 141300197744817) (lf 8486529217773582450784) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041039229092) (lf 10066509832) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 7674737338654227218470) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293649) (lf 1008900880974135340) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333745161) (lf 1130493675819008012) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 114354578554888) (lf 1941613) (lf 1941613)) (node (lf 3473785) (lf 12751241278) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630618117) (lf 105562176667712) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022243) (lf 8634058116775067467840) (lf 129205167022243) (lf 129205167022243)) (node (lf 51133264076869) (lf 1044925281758674980) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007723) (lf 5903651740395191353366) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 119855828156506) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 125358553464916) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 2056260) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 7969741127546529169444) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 8634058096983858167836) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 1053967665586847844) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 101166075904008) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 7674737340853250474026) (lf 3359063) (lf 3359063))) (node (node (lf 8265006124671624773776) (lf 9150593961442522431532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12175328519692063694858) (lf 1103466581033435156) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040935654) (lf 6272559594774731063308) (lf 16040935654) (lf 16040935654)) (node (lf 3473791) (lf 13959299140) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1138699) (lf 1026930675263766600) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 1053947874377547840) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 47834326425623) (lf 1103509463195516966) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007277) (lf 10066886678) (lf 2007277) (lf 2007277))) (node (node (lf 12013756563) (lf 15301640203) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 119855223881814) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214162190496) (lf 16443441240) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309867) (lf 1044936279626416164) (lf 3309867) (lf 3309867))) (node (node (lf 51129505521685) (lf 136349911810076) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687948871) (lf 137999044263944) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274597) (lf 11140382728) (lf 7047274597) (lf 7047274597)) (node (lf 3490145) (lf 7969885249331675054128) (lf 3490145) (lf 3490145))) (node (node (lf 8338730055520019054755) (lf 7822284280641524072506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13960298636) (lf 1130512368188047382) (lf 13960298636) (lf 13960298636)) (node (lf 2023651) (lf 7305631306099873546252) (lf 2023651) (lf 2023651)) (lf 1026906486276390940))) (node (node (node (lf 10537279629) (lf 1035944471588290644) (lf 10537279629) (lf 10537279629)) (node (lf 3288719403) (lf 981894678385999944) (lf 3288719403) (lf 3288719403)) (node (lf 12691900407449987498056) (lf 1130512369932877872) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260675) (lf 828753601236353050) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 16644104312) (lf 1237015) (lf 1237015)) (node (lf 105565935583390) (lf 136347898544214) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 9395339272) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 101166210383910) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 9150449846254446313516) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 138001997414408) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 108863999754248) (lf 1925227) (lf 1925227)) (node (lf 3506539) (lf 108863999754308) (lf 3506539) (lf 3506539))) (node (node (lf 319523) (lf 12482953274) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 1103490770692259866) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 972878683977744396) (lf 8121147479) (lf 8121147479)) (lf 1008900880973791243)))) (node (node (node (node (lf 1335435) (lf 1026922976333217803) (lf 1335435) (lf 1335435)) (node (lf 1333122667527847972) (lf 8265042170506912530496) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 102157552558725185994768402) (lf 1103475378200330276) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905775325369) (lf 8560036929110215540756) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 927828394321723526) (lf 704523) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 102266595197074) (lf 116556688965716) (lf 102266595197074) (lf 102266595197074)) (node (lf 12765696388745191309338) (lf 134702925643838) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3244303) (lf 7305766425083811184672) (lf 3244303) (lf 3244303))) (node (node (lf 32437539397651) (lf 864776898818342940) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197630113) (lf 8634112177562782056544) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 738678302235164680) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7969930279830390702118) (lf 3342667) (lf 3342667))) (node (node (lf 10805829789) (lf 11543429164) (lf 10805829789) (lf 10805829789)) (node (lf 128107668906183) (lf 1103478675124649996) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639370194860933164) (lf 936857579513495560) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3219847) (lf 8560181067388035842110) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 1035933476472012864) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 8486511185782886891584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544200349672429731908) (lf 1130500274633703462) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056411) (lf 6272631657866327261206) (lf 2056411) (lf 2056411))) (node (node (lf 14027202705) (lf 1035951068658057312) (lf 14027202705) (lf 14027202705)) (node (lf 1414197357163397146) (lf 1035944470984310868) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 53332287299617) (lf 1103500669249847366) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490077) (lf 7305676355290286866468) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 123155772080156) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 128658296356966) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 909817289648668680) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178841) (lf 972878686393663536) (lf 3178841) (lf 3178841))) (node (node (lf 2886000675) (lf 125355869110316) (lf 2886000675) (lf 2886000675)) (node (lf 15772278987) (lf 138001058529300) (lf 15772278987) (lf 15772278987)) (node (lf 131407344877774) (lf 5682272791614206427148) (lf 131407344877774) (lf 131407344877774)) (node (lf 109960223064075) (lf 15570108484) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 614411) (lf 13422878792) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 954873077937373256) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 1130500274902138922) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141422) (lf 108861718052886) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5704425491) (lf 15436144742) (lf 5704425491) (lf 5704425491)) (node (lf 864795044787617948) (lf 1053967664244621398) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6778806339) (lf 16846225512) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 8560181053094384680996) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397525) (lf 8412553061706957799468) (lf 88521223397525) (lf 88521223397525)) (node (lf 113812943986883) (lf 134701314785288) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500738633) (lf 855777391849848840) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 114361021104176) (lf 3391845) (lf 3391845))) (node (node (lf 6778363941) (lf 8633941019886220738618) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 16442900502) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 6494001588452941152268) (lf 2056403) (lf 2056403)) (lf 10470088732))) (node (node (node (lf 11610988677) (lf 14227767307) (lf 11610988677) (lf 11610988677)) (node (lf 4228243499) (lf 8486529204579442917448) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 1103500667773452336) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935))) (node (node (lf 12416376981) (lf 1032203) (lf 12416376981) (lf 12416376981)) (node (lf 12819316894) (lf 9150593986731289870426) (lf 12819316894) (lf 12819316894)) (node (lf 59930430971941) (lf 81368424022024) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522875) (lf 12349390886) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 8633977040986658373676) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745223) (lf 114357464334344) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 127555697704968) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 127555697705028) (lf 3482023) (lf 3482023))) (node (node (lf 6912598055) (lf 8634085135074296856634) (lf 6912598055) (lf 6912598055)) (node (lf 1513254010252492816) (lf 16845586458) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1040503) (lf 7674737324360576057356) (lf 1040503) (lf 1040503)) (lf 1053936877918584843))))))
set_option maxRecDepth 524288 in
private def p28136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c3834145a1be27d40a24bf18dae00243a7867897cf098c14a4b578c1e27fe32487910f4a1e8a4fac2ef0c7a2d224f6c21f104b1b9c367c77f0d9d1d1604081728c67022c8438054828b2ffc0a2844b83e62f820a2c63d0c8240242ff88270c7e27e486f90cf21a20b843198825028a0ac4508844b13da104425890e70c221e443d287450939112e31f863d0c8227e42e686330bbe112c22f847f13ea18444ff84170f22435c7f841458c9e18fc325864117e2051419248258c7a190486f8827219e4344170864f0c7e192c4128a1105622fc48648324904b437c31e8641055240242ff8825104e18fc87290e713da03bc07490e3028e1bac5f4870b0f362d5c86d907f04322f9a873c6410c7a11944fa50e58c221b8e3c887a50dc6438e06d82a2a1c340cc26150df995619048658bfea1bb436c3d7c7af0f1d436e2f9860e828b060c0d48144a1b31ecc86bc7a50e891e4e3ca8792a1ab1cf43ac87b88e5b1e9439650d387963292867c301219e0ba480450d18c7a19044ef90cf8c7a0b8c1778a568cc717f433150cd80c618f4320823ca197062c17f50c98306032c0a45005a00a1922863c18302c107ce0c481f2a18b0bbc15d50ab816a42aa861c63d07e216ea3d7c7b10f5e41c2853cbeb0afe2fea36fc4111ff507de32082ff03ee0a240c386dea10b0fc404f45b38c7a16ea0fbc28903ee16cc85f46dd838a07aa33dc091012a42120fbc1f70b67190417f828d8c7a02742dd41f783ee05d484841f793a2338432082f906220c04847820f03ee429c5b2805d04f2012c33d828d0b661b7411586d18f3a1b42860c63f0c7a319c8148c648d8f1b1c344c78d0d1142fe3398c54a17b0a8482982ba8deb1ec437a4cbd8c7e18f48148bab079e32f285dc2a1217341bc30746918f3e1a427fdc5c90c923fec3c046858d0a198a85bc041010519fe38b808b0cfe1a9285ac69f011542ce3c687128dbf193c32586410dbd42be011823e980b058460241f380c607ca852d029198519ce67090a50ce642ba858c6412147061c17f508b80ce2e5e1f6809e8ce7193484780510c8218fc31e908b05fe080404a809d02ea009c0dc81c50796428c641804918d233243398243048a2e5a852c05120fe4292857c64f0c96190484881870dbf0cac17c46af8f1a1aba351c6af0f1a1a7a33dc08b0d460a3433d86dea15b016c02e8beaa15701840b490848d571e743555087a10e1a1a852d0a52153014410050a580c24284670863f0c7a009c848809d02ea061c1e58c69037242940248c332152320a35bc77d0d6d42a610a824316f619ce140805d07d215fc11586d30ce61a7404590a7815e305a852c64105fe428e0c68be0a143190431e81cd047d427e38886c2a13b190418782f8a1370c0417c416182c2424a84cc79f0d691936327864d0c8218f4138827500ca071c11f47118f3a1c4284bc79f0d3942560c38641062a0bea849c6410c7e2f360318144976b2f340a780611769424632082fe8d4f1b143cf86a6a11f190431e908d80ca08f2844c7b30ee31e943b841f38c8218fc84441ed83da00440f9508b8c820c4417c508981a20522843c79d0d352f360a5814d029e2f345da9085807e020a841c09105fd4206028907f838a080283ecfed0c1941ee009802703d519862fd86610d0b1ebc34287a18f42192283cc6410c7e3fbe03181488de717cc7f744498bde1122341c6830de5414e82986f483a3073c0e885e8a0770b6c81d50778bd612042b58628a0eb01dc1ee507381b6044a838c5f320ad412e82586f4a0df1e44836c7a50dc51a063c986810e0e0c12835c289060919be337872107fd41a6300835308b1416e32484c520b61e8a833c1cb00514196261840f0eaa418e3978440a0c317fc331505f860e0ab438186ed8f621bb282ec4c10e5a416e3d28752a0b303bc0b650578c6a198a372c6e5060e1a0438350558f5e414e3d886e0a0a30a8c80cc64920321b927e5c46706a63f2a827c1fb05551e163c285c88e5f1e54397504d8e921d6437e47438f621d0a825c7b10f1d41260d884d6a08f1a0437882aca08b17243a387950f09410e39587378f621cda820c64105960b3414d823aa07f1e54372503d80ee06bc0b7503b835a40e603b816ea06f169c1ea5035898240ce3c987950ea940c62f68448a05f17fc17482aaa05b103c21f41c98392071c813502ba04e01940e3823aa053019c1f98337079518c63338630859f190416a82cea04f1904167502585b21972811c39106f23692810c05306c91ac63be86b08a7714d429d85e8a03f025c04d8028a03b143480dc6490ec240663ca87a6839707240e585e8a02f014c1f98364a02b014c314860706d9404e3348630a023181c317500f811e02640db500d890e18c2805c5eb0c61402631e86411425401e05d831b05311336266865ca00b1e9c34086e50541400e16e865ca0030b6c32e4fff89363ff632487431ff71ec43d04ff98c1e141c7fbc7910ebf1e943af4ff58bbe17447f9c5ab0cb93fc6257849c9fdf183c3308fed8f1e3fae3d887ae9fd303640a14fe78bc61764100854a9fcb3f94557846515b53f96234846f15353f8e2b284730c253f862fc86109fbf108c21280289fbb18ec17182b8840f07341034fdb895e3f6631c84170935287e7ec846908d6287a7ecca1d08e628c27ebc1fb043d) (ReplayFast.packedGroup 6 0x3152002c64100ca18f411f80270c7e0fd41e540038c7a02742258003014602b40028b9317fa0f3c2dd911a800b000c05180ad000a32f4664811f013a0a142d98ce121f231a40c38cab056e18f4320857f034a277a002c003015a028c055808719920014641408797660f3c6674005850a43e400180a3023e31a40c38cab056e06145f080c7051a021c22590ad066a33845d9857f000a30cc84381a1216d047e8868002800b011c01881bd17e208ba001c2850896027431f863d023e000c5fc90290762446a001c11f08960a1487c90ad02ea02740238121000606140c38bab13f6022c34e879f0d6a1b4c38d8229076218f431f8229205231a40968005018e04bc15b822c825b2f8c0968cae84532f5c6328ca3025b031c15b812e800f000402a400597a62f6400383b880070a1487c8003051a027408f8bab19c20a0483f909d18c1000e146828520fe047c4fd8121089643e48568175008e022c001909d19c204b4002863d0c7e40a4225828521f242b40ba804701161a743cf871b0d361e74343812104520ee46474229813a0264023832d00020d941b78054825b047c6464005850a43e463040038d3a1e7c38d86d30d6a42b40ba863f0c7a000c096812b000a08a415b8ca3195e40a41dc8ca484531a743cf871b07664302001c175012218fc31e8c69000608a46519029045b0edc65242298c7e18f432082b7045a2e944fc4003983632bc5da82b7048204bc00182288d4b1a940454121823e112c14290f9215a05d404e80470c7e18f4090818719562eac63489fb01161a743cf86b50da61c6c1468cc3205233843618cc897572eac13f828119460ec46574baba1f2318c63283b118d51b0e0038cde845b052c607814d029e2f145d590870cf642fc6164121823e112c14290f9215a05d4023864118d227ec116818f17823384140808b0d361e7436181212136305a090c44b050a43e4856811f13f605d40238c69045a2f04670828101161a743cf86d30c7e18f40a581230242330a5e0d07f050a112c0c7909d023e02741d88c8c845b0a1408f89fb21f231a422590ad02ea011c31f863d031a32ac15b827f011608b434e879f0d6a1b4c1468129000608bc6618ce1174b40a488449fb8c7e18f466190cf222108b60a5828521f2047c634818d195609fc15b844b215a05d4023863f0c7a022c34e879f0da60a346618ce10243305c814814d029e33245e58bb30afe19ec120822c823f112c14290f9215a05d4023828d222a047c6008beb17ea0a04045411f8c7e302408f864113f64454146844b050a43e48568175008e2f040908c09180d048660481211749302688b8c08823f047c88a828d08960a1487c90ad02ea011c6038bc181160a1487c8bc119c1301e34d879d0d86309c83f844b02ea19040c7909d180e426e84d8198984f445c0c68caa823f445c08f8ba5181306448584bc1850231a25d2cba5193241fa5d2c14b222e4454146907f08960a1487c90ad02ea011c6318caf18120a040a6814f01162f045d2869d210e19ec3cf8c27048219c436990d297eb445414682850896027404c80950c7e18f488d83cb22062fd285fc1bd217d445e88c828d222e446c225828521f242b488a8175008e31ac045869d0f3e1b4c15b91210452090488f5121850a02640dc8200a23f41fc88ec0910529446e14290f90896429e0a290a718010ee62bf83b8a2330a1487c8c6898d709fc6355117813a025431f863d0796009c88b51038d3e1e34389832d004e011c1bb910306b5445e14280990401445614683eb19c1337e2bf83b4876318f466f400784fe0adc0028007025e0ec4117507f99060a1483f8215186544468148cc8a1a70a1487c8c63089642b404e8095008e18fc31e8031037a0024115832d0afe434a882c69b01153106885827b18c50a1604e863d0b7631040c6910522220a141438c42a223316c1418caea20b33848888c41031a112c31f863d18aa32ac5ff911518d20adc88283e907d642968528cc8a20b445463481bf08962ffc02d8175013a0254023863f0c7a022c34e869f0f3e1e343698713045e15fc66490290796330c196852b220a32da88ac0950c7a190411f9113838e082c61943b78afe0eda888cc41030a44360548c1698832f84620910d21611e0e3d287830b9142c665590b1182d44361548c54a17f09041144c41a21a443c85f909d188142fe886910f013a18f42dd90bea21f425c64cd09d193144360c880f70896063a885c27f04ee31c2867c09d0c7a0f9c1f48cc319c2337e2a085be8897112c62a907f186643e4634811d028a027404c80950c7e18f410c820119be009c86783cb19c244262bf8cc8a20f011c019838f00a931ae1438c6aa0ff026483f510586ee0d6a881c51f0405433e04e863d0a7216fa84bc20f1905112e22582a9031632aa4efd0cf13bd1d3e004808b212e19c236bc74f0dad1c363c6870ca203071c13847178e021c5a87fc0610c7a190412f823ca1fb010413081c703d543ee34e808aa1f3019485050f793ea0c2287ac6c7033143ce02380a300da0154878c6890d2543be2578417093943b602e8228a1d741e40658172a1d30a2c18450e785ca0c1286fc7b30def1e9437b50d181220a625f3c0b717cd432605d82988d2f1b5c3a78696a16f02dc1318290a10f018405b8263216d40260da84d693eb)) (q (ReplayFast.packedGroup 6 0x1341ad406d80b201b21dac05f07690d76026835c81f7012407d43b380be0eca037c05900dd197e31a865e857318ec15c44a18c72128224ec63909391df631c8ff0857f18ec15f42bd8c760af215dc63b0575199631a86648eeb1e543c2473b8f2a1cea378c7950de11d863ca87608eb31e943c046bb8f4a1aea33ac78d0ce91c2e3ce91048e131c2c38446ff8e161bfa375c70b0dd51b6e38586da8d831c2c36047578eb21d5a3a4c7590e911cf63ac873c8e671d6439946bf8eb21afa3b7c77f0ee91dae3bf876a8e331dfc38c47638efe1d8a33ec7b10cf9070e3d881c28ecf1ec43b747278f621d9a380c7010e4d1c3e380870e883f1df420f47418efa1d02364c77d0d9119c63cf86708c931eb432447878f5619223c0c7a30c911dee3d486488e9b1e9c32445c98f161722394c7890b911b2e3c385c88cfb1e042e4459f8ef6167a25dc74d0975107e394841e83871b2c0e140098cfa002233cc679001119de33b80088ceb19d400446718ce20022061c17701852d8631c90ee8cc718d43314b538c0e41da318c5eb0c6127ee2f5901093bf17ac80945178bda145a2c7c63d0b1d080e0288202840b0144102423f80ca08fa11cc065047108ee032823a8597190416546298bd618a2254c63f0951164e31e8592895718fc25544a78c7e129a1b3c05306cd03f602780fc8107018404145158bda145228ec5ed0a3914662f685188a3717b428d44518bde1142226c5ef0899113e2f7844e8b2318f42c845958c7a16522c6c63d0b1918ae2f5862a8c5f17ac317462d8bd618b2168c64105a10b3632082cc85931904164490d80c63fa20a1c063028505060318140828f018c0a344ad8c7e12b21b4c05306d10dae029836a8e430cdc80b420780a2081a38fc00317091c6e0018b808db3000c5bb46c380062dca359c00316c11aa60018b528d47000c5c646a18b4e197234fc4e90681030e02d80c3029a04a234dc4f3005119fe373864f8efe1b62319c5ab04d916ce335836d85b23fca194c05306d90c8619486550641126677d82a91ca1125e380871e87971e74359428d87e20f6213dc273016e0a62117c00316d908060f08ff883e727841778a5a834b126424b8ffa82c3000c5bd414980062da2045c6a10115051624484d6825f02fc1f7809e825b0ba4486412180062d9208fc0031711021e3be86a880070694043811f17e618fc32080630006052400b80230242080462141218c9e1a7c08fc64f010e047c09690f902c219fc1d786a30c7a18fc0338003008e19045c98149024200941e583df07da04bc045805d18d104be34d879d0e420a34667412d8c9e2e84096411f823e04bc87c86c30c7e190403180030292008c854412f823e193c096806303e618fc32080030292008c31e86410289047e08f85b28243000c05480ab180a0482096c08717da021c1078be8823f193c001863f0c82025c04d83f7025a0524011811f18ee083c1008c48823f193c320863d012e18fc001812d0292008c11f81610196021c33f83f10136047c101851f0a7204ba0b0d10b1882317a097c63319a6086c63e411f8c9e0fc4097822f07be193c08f80870cfe0fc44fd412d810e19fc1f8816107ee0f7c5f68bfb17fa2fe413d812c8c9f32ac38d80031726193c31f864113bd1b0e04390a6828b08fc04381450d862eac2bf8ba497572f8c1548c5a8d8730ec1548bce8c670df405683df012e011c11486c3178e017401786328e372e4c5d0809b0c7e190404b80030e352e9662582a917b12e860f98c5505522f825c9c08717fd27ee0b0812c93bf018c8498149002e032c389c713013d058604380030152028c0568c11175e05845fe471b8292008c1004713816e02ec0b946d38e221a1a35ac0630d691b0e04380030c7e18f43208bfb18ce1ad685781488cff06045f081f317fd04b631e812d0453011c02f867f04511a8e31f863d21491a7e1078c708d3b1e7c38d467380ca027a003c047000d0006023800086b3022c35180fa800301540008358877302dc1dc466f8c7e18f4225c06707950ee6028809e825f04bc62743b7816e0f7211ec093052908be625820f18f104be1078c7c823f09ec1418c3e810f04bc117811f047a021c02d817f056e0eda043c0a3015a021a1dbcce105020edc31e863f2052330c1f583b90c7a190450b85af141d0ee6023808b0d3e1e34389835b065e32da08fc22f023e31a21dbc63d0c7e40a46618377196d047e033811e845f04bc6708cc9045e02a405580a3182e320c5d99095195643fc634857f056e18f43208a0e845f04bc664822f047b32ac8878c55193219ca117c12f19c20fa402d804702fe0a1c045869d0f3e1ad4369871b045e43e43618c68845f04bc67083e900b605fc023828701161a743cf86d318aa08f4634857f056e06fc117423d98aa04bc67083e900b605fc0238287011608f484b43b18afa3fea1b2c6051ff508f6032869b0f3a1a3c02d863d0c8243fc11e8bb3048209fa146c37d07fd0a16045866f0d3509fe0168070845b024c14c412f825e0fd42d9412fa18618f409785ba84530f84023833506fa0d6a097ccc9199e04bc65581a580064242097c3f719860df419a809707c202b402d80470c7a05fc08f8c6904fe022c34f878d0e260d6c096c51f0b6d047e31e86412142047a090c0ab01462e8208fc23f2226) (ReplayFast.packedGroup 6 0x370e6e3822703ba370a6e3c06700ca025c2d18dc5975e16426e1cebd0bf238348958db78c2234e6879879091a30904006801f1a7223445f281eb1b8134e6120808d00c201940318dc51b8639bc12782951cf92f9603080630492090c6e348ab9bb2091476247898f12383c120800d003e07ac18c830b215234e23c4c66b181e047c45587890fc62e4411385a311dd2ede26e8506972301947088b91029e054c70a4b919c2201840328db7029a374a455c067001a019400f80630cba17442e790f117fa12b42c98bb711562e444574bb7801a007c5fe80650fb62e460ee8227183d22ae030806302462e445db815517c91e2600f90a9225e383400f82410f1219ac45548d184824482455c241011a169c2d18295064e0b8475587d7115623442598e129d5701940ef8dc11d7a089c75d8d33041e3aaa75ed1330fb53ac60d8816e981f025c04a801500c606a46074d3980ca07746e08e3f056e3ac469c820f1d8938fe75e8e3f05523aaa89cc4110881383603380631c1939c62208e67854638de37587349b83018403280631b8239bc1228e709c1b10842564dc3801a007c0f54dbf9b860aa47068e3702aa36fa707c095003a03f26e1c06100c6399c70781551b85313e31d8c4e9cd32ff41394e1180c201940318dc51cd2055470848bb85de22ea89bc271011a0a6289ac00d003e07c2899c123115d446631d87589c2f23bc2cd88069c2718ec88c4dd591b216644774dbb80c2018c6dd8e12855b17e41564dbb9b76385c0a98dd4a08f1bdc3774e6ba08e1ed2709ce131cd50ab6156861122631a0c3cd512f803a003407a512d88160f62878c01d001a17bc07a427f805a0154878827ea25721ec23788c0a25306a4192512780c2018c892c1ab02dd448e3ba87b4a243023414a511fa0c61d327b6cf6d087d384e70981551b9536ee0a6814f1b75446e836875904a60a9a330c6350b3616bc33051198b36089c3d086f50571074e0e981d50bd1445e32a86510c960a6c88ac5e903aa409a889cfdb08d2435c3a984c2a2230714101510f818e0d62886c18b058a0502885c5fb0cc9442618d8292a20b0fdc1b55103838e08e287fc3070e0a43ce83682a0a1df157c542501d8b3a4072869c5590aa62a02867cff70c1d142e26e850aa19727fc7f050c5a1b2127224bc49700111a5e0df806d0d2e43b2861c17d018e04a2860c7570f0d42fe05683e106b12db601d8b6ca17b168c2c750b781ae3fba1acc04906b142c604985baa15f0a3c16c85ab00f209c2856c5a70a35429e0c480d101f940361f9900ca14b0b1411c50a18b060b8411282c88e0f40fc383509d85de3f847f6905698670b84619509b836a134a77ac1fb1de9425e26d8506a12b103c2308440a123103c848509389861d5c3dc509188c2198c220872f0f6941fe24584d2a0ef19a432e506181960502811c4490bc6145280bc4210891405623e8ce0a02719a4808c2b10c59403619b83669fe31bac1504fe98bca146a7b6c7330f0d394625784c299c310842264cdf8b32310a669c421089d333e17282bc99931dec3b7858499871be465ed03f054532de11a82ce991f11946478440995f139c2c64cab85c20b2a652c3c5094d328e3a984c0993304e42544c8f8e661e643084c8da0c61d1a641c5f30c2131f63c8861098f313ac274802882b312dc0ac4c7788de110406d817307ba06441fc84c698e30b5432e4c1b8962306a635c9f5060d06be0d781a3013d31a6077844c98cb03840ad4c638db60962630c4650c21317e2328c4098b708d42c74c558c9217043084c4f8f421bd415f4c4b93fe1832624c2350591310e02f805d184d31064ff861082b3016c02c819502b130fe5b08c3b985a1d1a619c191064930b63c98610984f13742c24c1b8822128260bc2c5219502d603080b5013d304600781ea981f40ec16d809f00c205ba604c52f0ed61b2a5c9c199172601b2603c04303e130160be817f1ca92ffe0aa806c97fb17b40f84bf589da1632369c03306ee0d6c369805497e70ddc1c08f5097e316ac1ed422b89da16ea053c48909a101c613e81bf045500de053803700e12e362d08b8c97db05045e680d9094d1a6e27a869a86770cec19c85e8893312647b64be3861e2f5a5f0c3ef06cd2f66208849a97af02fc14c4bd3809e063404f4bcf863219725e5c5a30b252f1e2738514850b0f941424bc589b6142a5e0c28121692ed684c86c503312ece17a809e975f16f42dd8bab89da164a5d2c0c901f92e860cd806f17271a443624b8d89ce164a5c4c2a1170b414c15c4b8187de40825bdc2a120da1c141824b77897e066a5b9c6b10ced2db621d80e496d307240f54b6581ca021e04386768f6319f437047ad865e0d6a3d5c3ef065109be2d2826c84d709bc32d826a8f53168c32e47a7a036142a34ac0c702ee1a3c34a83cb0d9204a40cc82b506020bda3d2c5a504e108ae036869704551e8e15586ed0dc11e7e3c3875709811a1631a868484530f9c114479d80b243ca379c6350de51e562f59014825f014c097427f80b209fa3c6c63b21791e2e31d90c48f13010c0f547858c6a41823c0c39320451dfe2f5900c80ab011c02a45878c6e161a2c2c6370b09160e31b85828b0318dc2c044a38c72128a24fc639093d126e31c849a8253016c094407180b201c2115c05d045504ae02d812a86b7))) (q (q (ReplayFast.packedGroup 6 0x21b464c87c89d570ba47b94e978bfe1e143d987b520da1bc415082ab041608346c74e8185d21e1473fc3051c8f1c243dd4e27841235c23a2c2dd0e8933f609c816c8ff3166431b8ffa86b3023c14c43519c4e33f41098e1a832f083c1058ec2832701440c98859117e21dc44b84b5081e181426087530eaa1cb439d843f08b20dd41bb8d588327014c028804f0ff2213c44787c110ce20dc2ae84b50c063a547238f1d1c3e13040cb819301820d443aa83590de20b9c15547f99cfe215442684b50ff2130273fc05300a215741a98f1c8ff3103c3a9875520da1cec83482a103b207840ee88570ff239f62d4851c9cef22fc43b883f096a13043a987550eb641b439d8709054208241828897081e1814154845a9ceb014c0288e6f89ca152a734c0531aee39261078f3c9c7f002c00c81f09c733e2470bc09b011e102a70ac6591cd10006345871506fa0002709c17d02fe417a708c2d505953836386871c8b2b13b42ca4de783a242a26eac0831ba70b5c32e4dc3867e17a2635c0d501f93186021851a981f31ac309416582ca4182604c2dd02de05cc0658fee8ff31fe483487f09757013c0da811293db1904169865c91b319ac81247ab87521eac1d648c789021122282c4dd0a0923062e28e70917b061c33948bb8be61832459c4b5212122be1e283da9123139444848a98ca60efc1ec48a1895e126a440c2dd0b560204138475d85d20c1a24cc06700ca2eaa035c499105601ac0b588a90cd218ec16c806700ca238c0fd8603116623643ae84db0b4a22bc2c888010c5a16b42b884811812228420788808ebb23644718dd511761d740f090969177238c47784e30c0607ec393852f0b5e2402459c06100ca16a41388273051207644f682a09153007c854816b012e019c03288a90ade2e342dc88e311de07ec7738efb0afe3c0a454c499003e42a40b588e3113707ec7804499893215440b588e30ab6157447d8861091a277a24cc82b02d6383c04a889b0c0e0bfc00f90a9012e019c03288fb120212642b082ef11b23cc45c688ef0b7615fc7ba489b8aa201ac0b5880111f6158446c85a9112b139428a480b8c0e2006334862a8fd7036c15247db8cd20936242862c80d720ac0b5824d0cd601ac3ed848b0c5a22bc4008577012e025430387fb0b7e0bfc40585af05de3dd23edc16b0cd6346c04a8065113622543ed822705fe1fac1778f30913705ac031889b02463a0244dc16b0cd622cc44d82271152225644a88af812e019c03285d70c0e0baa454c06700c622a445748b38cd622ec0338063115312b42ec88949137025403282ff1e612256245862c80d701ac47d48918ad21452446c60309c63fea126c06b049a23ea439c1df0a1921ae13e870a849b093416d816b0cd2025417f9128849b05ac04a8063049a0bfc7408f7305de22ec09187ea8fa7007c854424d82d60934334862b0c5a019c03087d307420f5a3e9c097011a019c030840b07ad093603380630bb212b20f7d0c1098501ae707816b100e01ac0f787d30fc6374c0308065003e018c25981230c7639fc6e48e39049a192437f82bb055242a473b47d3900e01ac0b581ef0fc61f4c44082270b36018403284b9189e21ac6f3814f036a3a5a435c59b097218ec3ac87910bf2318444847d3900e01ac0f787e30c76019c03287d310e6230425c8b8d117a21762ce87d78c921bac3e547d38fa6371c43d47d380d607bc3f1863b0972371c2fc8e170eb21e44308866b08be11c442e81b504a7101426b424b8e521ccc21f41ef9a36231a035c06100c601ac16d81ee80d7201c035825304951f2e0f182a084a738343e984af0c76094c3ac87910c921bac2fc82a30c22036c22f845084a7019c032859b0b3a1f6c5c687d68497303c0b585f90c76018403287cb096a11bc308879120da1d6415082530496379a0f7c1a902dd01ae0f784b7100e18ec0b58e0f00d616743ac8791111a3f84234886a911b383c0b58807096e18ec035859d0eb21e4432486ff1c1a225415d81231fc211a444648959c1a225409188b2912b383445982ef1c1e05ac40384b70c7601ac2ce87a10e862d8445442eb8b7a1652035c5f9096e18ec033806100ae01940318dc30f0e1d643ab87910c2211a4035889b171a2252035c4b7044e384c73f8e491bce3ccc17682eb00d6053c88783e10989370e03380610b2e0f6a0f7c80702d607ba6dcc5ad0cc907be25b846f03de1ccc216814b0c76018400e800d01c203d422085c50c2236e488d879083df1e647f0416b823e383c15888fb03de20ac0b588069b770a8c375879b0c2105ae6e1801f21520c7416c816b0f1316a42f6865c82d70c3c18d816b05b20184032801f11b2301c708827282d70184031816b0fc62e446dd82b70f1138462fc85970b4a23bc6ecc1e109ba15847fc4dc385b20184032827104d616a489a4dc188f611226dfc7630dcd07be0f7882a9a370b6c03080631d612f9606d81708de70bbc37948ab8ac223623c4c06100c636fc6dd41ef9c1e09043c4831b1156346c1138be503de370268dc01f215201940318e751cfa083c68d41ef80ce0034032801f03de2e3447748ab86220c6c00f90a90482018400681eb1b860adc0ee88aa9b870904006801f03d601940ee8e3e91a317b43504789856223ec607878911a2370c3f18b91024644bc6e9ce0d1165) (ReplayFast.packedGroup 6 0x3d4c7bc88cb00a60d647aa83931ead3de6335837d070223ce4798fce9ea701447a98381041e3c8a7a9c0531f06199c33582b29e7b0de41b98d969d77375c75d4f3385aa0502798cda506e63672794cb7506e62dc278cc2091ad13bee85c82a29d7722fc44e4dd79bae3aec0868d7c9df3023c14a48978a9e225a773c4b122713aee6eb8ebb06ee014c7734ebb9d76375a773c10d1f053b167cb8be31ea53aee0868f7c9d57169c2ba485590aa230a74bc79120da0a8a73ec2a91f3138c602980511e323a5c78b4dd780a6375c7184e6d86de385a6ebcd0706ee38b2681c1c10cf921561b7809b011e12f43df8dd710aa102c6814855897a000442a8e6c84431b9c36782209cef0dd46cb4e6d8f7e375c1b7809b011e39b42058d789cdb04346eb809b011e0dbc3df840b1b5139a626e85990a0d38be27285169c4f389c6ac4e2b8aea15cc272851a9c53023c2ba85a90529375e7148e2b021a375a715ce2b07020ddc3df836f0136023c2058fb49c57000442a87bf06de026c047805308163f022a6d06d054d15262a685d70a9138a63df836f0136023c0298e29081638ba714c7bf06de0ddc70b8e2a9baf026c047836f00a61efc2058dcd9f0234661bb8f788f7f1efc426c84d071234060298fae99cf339c73681531bad339e0aa814d1b992d762f9865e91ab0f142c6485588e6119c451484d8f7e20860298da2900716ac04083dc8f7f0dc41be8d9a86db0cd41d9421d83c20a820c9c19319ce054c68c419382aa05346724001832600041b6821d0c4e1efc047805300a2200c77c82991cd1200e1be87f186e235d23e2c8931aed1efe000848d10bd1e0639687530da712d4261421d83261e041b68099043a0bf436988631d5620c2369c48d0001187e0c88110843b0db4000845f0326187c246848510622154426884f096a103c3e282a10dd21ccc3ab843f09861b8405882a10dce1b3c30287bf00a60144022800b00321bb439b845908b60f8c07c832f043a2164369854b1cea13640f88b5d0cf908760fd82ab05ce0c0c3858fd7043a1a1c88347c583b207840ee88571cfa1fc2398c2d719f90db61588001090a19a4000819306da18ac30387810e623aec02888211dfd1cc6246885886db0004246885f06da159c3e280db10fa000422f8e2886db1f1406d80010cd21234461855108be17ac42f887d11aa227425a8345081e110436187310ec621cc1b6880290e716744394cff881e41a23e2c001091a1f140c98cff1a0138a646188df113a12d4207906920864252680c7c50002117c0278855109a044425a884f032241923e2cd01009e04440d48001091a064c02988930f8a2132680c001091a013c680884d022206a43e24d019aea064c02983711aed33fe0298cff06fa0e247144cff80a634041b88cfe9c7312bc342489386fa0e247bb48218a4a3e3a3c0c05308ea3f341ca8da288eb0df41bd8db480030004028800b003236bc791820b04263b847ea847503e100060298051009e000433482b11dfe18b47c18e530c0e2082000c19307f2014c0008781075615ac71c482188aa20823c0c0010326023c029800b00321e040f8885f06f20e4c69e8209053235a23c0c05308ea1e040fd88590c0e39d223ac5671c7100060c9805300a2000423a8f1b07f2014c73b83ab0ada002c00c81f1011e0a64028804f1d8a390c756845511253b16028804f042a227471ec4551c793ac619786d288eb01446ab400183260fe4305808f00a60144027800b00323ac41d5856d03e20a6475e80010ff23432000cebd07c63a5c028804f015a3b1471e845508ea1d040004ec580a2013c10a80311c86015422a868b0e8211d275ec05300a23544759ceb3042a3bba758c1931d2e014c0288f1b00a2013c42784551c893a5e029805106f20e4c6a84e7790be11b4461489383c2224a731c7b1054138e60fd88de91cf08241058d6e902336fc150419390220ac40c988e700a23c8c7e7889d117e083c479cbd71ec5239e0c9889d009e239c73188f3117e013c0288e4517ae083c72548f385622042473c8110562014c44e84551f86064c45f805100a63c6c10788cb97ae3d6245fc053009e36bc68b84551b4520fe1748f08907715b40f8481183262042410c1fb112d20467c680531f06013c72987f988aa22723ecc04f1a2e0aa46c64193891a064c3138e388327117c04c805300a2123424287d90562187c086810f05fa20440c9854d0ff216b4452888f0bfe20fa0c9ce7703251fe6302805300a239d42a5854d09b213b42d688211196221446d88f3096a103c3fc4821907e208441d483f8cbe1ee43ab84c1096a20cc410c2e91d2d204628f81fb03251f664088099090a123422f8ebb0fb20bf47b98821107e180c1a98ebc907f218c1748830904320fc17488e69023026c02980510c0e08ae2a5822b0a991f6675d8485091a117c33488010be2181c7588f731d7a20441a988e7117e21dc17784b5104213041698753064a1cb40d4909501c21f62408cf730cd21214246845f10c6213442a82ef096a204426082d30ea60c9439681a9212a1f1607087c49d7b0144452888f112e219c25a84c10ea23fac32f852b0a423ca2758c09905c20bfc75e8ec506a62294758888e9d8b239c75888be9d7b218c75888549d77014c7c14eb18be2176482b87b90eae130425a84af096e)) (q (ReplayFast.packedGroup 6 0x16c063817d0e9d01b6036887108d2219a036c46f08ca223a001c00300da02bc1bb804f1cad02be02780031a2d02262588411087d00d632f8fed0c21000e001839906860c64036803503260554736810f1a5a12f46cd832f007605e41e780af01120582057c051008a02bc6a481fd19dd02be0bc80af02c32e8467b41558006055402887d91aad055603683990006064c0b080350686043c18c80c100a2011400c819b1a52354c6ca8d6b02f20cbc01d80af04f2055484c86910ce206fc0dd8d611a7e0b0c85282391a3a0ad40a690c2858709041308bff19e5066e1a1811f0132066c18582c305ee196432a865b011e002c16a8dd48587196c1ed429783d6146a0cdc06d0686047c1cc800303260c641b7819b1c2e047c08784c909160a5c32e833507ce0dbc1618375069e3aac697434f80a20d3c3598d58869f0cd41f3804503fa33da161c051008a353c69281fd19e10a5e32b83da833739b45c38f8682c3026c00d805f033619bc0b0419b852e066c02f836f0136023c1e78b791f0e102a14bc19b00be01641b7809b011e2d443548cf3079a102c133c4c90cb9066e02d805900ba026400b80190336339467682c304720b740a0419b80b6017c0cd83cf1a390556356815521f5064e00187bf1b5505561a780fa806b000c1cc8343021e01b418c836f0326349c7d781790c4e38a477c83591c560904180826319ea00d40aa80a5814a2e4a0c9c36f08ba099c1b7810f0136023c2058ef9099216ac0c9426797160dd45b84193823e02640478017063a197414b82dd04ce0b540a081930fbd117608f809b011e189c5eb8e29081615d414a85ed11b1000e001806d06ee0d0c22e820f05523b1222ec06d06ee014478a400380da0df41bb839906860144788837706fa0e0c7dc836f06ee0df465980030c4e2f3c1078f4e87330c6406d845d17560e64036837d07020144791820f11e511761b7809b011e102c036839906fa0e041bb8fb4873336bc3fc806c86870d0c6be41fd806a016406081791f9a0294349868f0cea07f4385434380da0df40298dcd00da0ddc117836f0136023c0288c891dee082c1078ed11e760a545eb826511b2102a134c04f022d01b6134805306de01b41a184cb0f7e3e021a1c319009e09a406d81168583083c78e426980da2084029810f1f8e0e34680419d833a0e241c78fc4833b3eac1ca8fb080df0e3c658406d9042014c0368e9b00de3a64029804f1c76014474982a91d3e2f8c75183891d4d01be410806d00a2014c1078e9280db01bc036882100a60144160882100a601441c48f0f00a63d32036c19d00da0c6406d808f04d20c3c3a2829084d30dbc410826907120e54037839907260d0c22e439980a61b641b780511c62311c1cc8f1c88bb014c36c804f17aa397473083998c4e2f3a1a1c05305523e42134c06f00a601440278f811e2e396c1cc835880db09a403788210632036c0298051009e04441a187bf1e2e396c743806d07330c3c73e406d805e013c0298e5b00a23c5c0548099011e082c76e829104c609046ff806d05521a547cc434390420c643df80170132050415a805300a23c5c1a1828304fa3e648868f368687014c0288f17015200bc005801904163b740f5824104c609746ff86971e6d09a603788210632014c028814b02aa213478b8dff0686421c134434380a60144160cf17041e3d52134c20b1db9067618c80db009e04420cdc099011e005c00581671e66020a037c06f02f2013c0298e5e80df0dbc04d808f0816208418c80db033601bc13487df011e014c00580190e8a0a540f58bf680df208418c802f0d8a1a441fc80db00a60144027804500de05cc5d387bd0226117c23f848b0f921f343f2840f0bee159430687970f1e1c6439b839908ba0d0c0608fcd0ce237845d48d0280df208418c80a9005e1b14348819d00de0b025fbcf8f1ef23af2160c6590cb6014c36c80511bea37841078f531bdd067604c808f00a6014400b814b02aa339c6f08141041e0b4c16a8bf6833712f44108319015202640478053002e066c0ce814b02aa0c041348ce702822e9c16a82c11bf60c0c5fbc2911bdd2e9e0298319104209a40aa8df501b60dbc5d38dfd071a0e3c7008f131c092e9e0278053174e1b6432e84c9022509a60a6814b0132005c1348bf702860f3c02986d91ce617442534e7381b6013c7c3811297ef014c36c8bf71d0a3e1c1c68e8884d3023c0a5800b0106053404c805300a2005c13482d5028239cc1058e789f9b05547e641bf80ba06fc3384fcd814a01ba5d0c15517413f2628a8d2b8bc6113a693c0531a4a34ac1b88d269f5f014c7d78d931b3e0e1c6d24faf9cee36741b88dac99eb33d41b88cf09f0f13241e9865c9cef0dec73b4f53863a2f5a359c05116be1acc755865c9e27189c75544cb8996385a5e7ce2906b20c7618e8bce9d77089c7ee4dd78dd60a9a5f9c5f70c210dfe1bf838b1b25232e4658fad072e3ec2465c38d071e3f2242ac37707060e047de431990aa375c75d88cb1ea60df41c08bf306323e1c80384d686330ddc1c088cb000632d404783191ef52fce6eb8ebb1ea60e041bb80511e26083c5f94f979e4a083c7b2450d9b7e14327a9cdd71ea63aea18ccbd706323fcc14a4f0f841e3c3a7c7c289041e3af27bcc20b1d913d4e0298fc7071a3eba465c0530cd6) (ReplayFast.packedGroup 6 0x146c28a81d90aa23cda524cd030c2524de49b8cf7126e29242ce8973134e2424664899c949324dc5248b00926f12dc2578936a2ab03bc2284a37895e44cc51b5153939a167459b51519b7e425a537c46908e629ba4a2c9450b3a24228a5c9451212452c4a949ab85d2198a4a0c7cb135524ee49d8aff0966250249dc4af096e24ea8a7c07d07b9453611d9026a29717cc0f18ea2a29317d42fb8aeaa28f04748a2c2e1059927d60ca89f4a28717cc86d86110aa2117c2348473074629b28a0c5e5059143868708610a27340fc89c82a4a27f3fdc306513d8bae17c428d861103b2340a89dc46b15b1241e2cc859b120d44e606d844ea2670ba4897cfe10f1e44ae7f58784a227010c22750898e8e1ed424f8ff3a0e20474655498b8b5e3fcc844910a92f72aec861899291e7264c4c3897b131623cc4c14bf997f208ea887c985095e261a340c6810c1d44361748b7aa19f16648678504a0cb0a248325107882e2a7287dc639188143e62078ad4a1ef06a40b94bf989d62fe257dcafb1622273431c885c95f712c425a8afa887f11b41a2843e9ba719046e950f18f7243be2d785fb0cbd434e2088f6c98fb1e0c63e50c383c63c3a803c4b9200d399e2e585cf0a89111e73384469f973f2c2854d6b88c6103c6b550c18c0619f2835c2e120d542e672d8aaa99ef18d42f98c408e7b1d5c39e87330bfa103c67b50a585ae04e425485e30bce40ac28d509d8bca40aa84cce670efd42562078e70a123137431b85ff05421b9c37087630cfa10c4285507d83c634e669c8fe09b6f078c6db50778c221e443af906d0a1610f4153506f80ee069c0b7506583220c22830c5f30c6a1d643c88c4121b6117c2a883a2a0bf10ec285474f85ae1d3a6e1c33d1b85410e6eb8648a04b0b4c631501b88ca11bc56c50079faa2c727fcc1e3054d3fce27185af0b013f562378fcd81c23eba7e5cdd70ec93ec62378faf918236ea372c2e90dc93e3e151906f0c193e1e2fa855b1df53de637682aa9ea710a409f84a89e77119449547818f021dfa72bce5716353cde69c90da9e6716643ac4f178306061c1664f158592062c0a14f1385660442787c63709ba166477cd01b0a0d3bde19e80d9203e112a76ec88f11ad3b161f68449084610842254c718c8231c275ec3ed08153ace303854e9d57024c2254ea78bee2bc2568cafb08d22b42751cd030c213a7e83786129d3717f43424a499492251274cc44b07da0f7274bc09d05f929265248cc915bd30b62f98c2c9d270b646314e8788be1122742c00310c520c600188309c5738ac28e4e7d804608fa6f0c09d1bc1328e86b8ca29cf3047415f4e7788de31dc3094e7380463fba736c40f0ee93816203809e8037006c7024e618bd6199c32e4e5da1ee184272dc4691529309e2cc8c269caf11845714e3b81b61d12718c5ff05d21992714c19f013d385e06d811d02e13856099816e9c0b026c2254c778f221e64396875718ed356631b84e30bea1e0c6ac4dff881e2b4a6fec63b20a137ee151906f21b537d61fa8de083ab07540e385169bc308fc013844a987717cc2378c3b1a012ea65d487b49bab105c54d4a7988de11c453c4dcd88ca11c45384d9588e229ea6b5ce370881358605e840a8dcb1b941514d598f22183a697c6351a5d353e3c886129a7f03844a648958ace2252697cffd1a0134b630385449a5325440708ac09a4f1b841504d258b5e2a1268ec5af1641345e2d78abc94bf11a42398a5e9a0715343c84d018822228267ac0e119e933de21f845906e2130267ac19505461c1c1844cf38b323762100c561040127d618489f50c1d2fa62078be899e3166451e4ce7854e339681f8746999306548894cb1802607c2657c183064d132e2658118991f0a3c13a4c638bd641da621c2bf20a60a82600c4e30b5e161a5ffc2e513ed2fee39d845897f3071c28d4bf78a9e151c2b5902097d7101424384ce97d303842fb8c8e97c703845e7ce971fc12eae0f4851a97531e4c86d4ba792ae03845634ba58306027a5d0c7590f22436a5c9c52506311e36172878c96f3032c07a4a7388da11bc2308a72950716644a34a7f8b322c62479c5af1f95232e177878b21be199244dc599156d223e31b859909ba3322438c9ff0c2521563208dd4909b17fc84e48218cae38523fcc55b113508a60568228879b0fe41e641618b4a05823f2c3831ced1f6e42a88ca8fb306ac83f45538aa643ba251c4170945127e257849e8f3b00b43ce450b8b32142a3e6c2b10fb51f2617487848eff12d484a46d98cce1dfa002c05b0c7a18fc02f8bfb20522fe402e8beb21f22fa40028c010bba175436c47bf8b4232ba3dec13909551d3e09c84a90bce409a38cc05b00ba0afa36cc52b0a9e2382362c289064d1ace0f182588d5b11ec267469782720d3a34ac5a711ae165c02c805d0b56168c47688051886078c63187788d23194c22485d90c591a3e2fe865e8ce3155c0ef859d212d19be011800f03e116e627385a10a2d132e5d2811a89930fd42c485b888bb010c07a43cd86fa06721ccc0e111650d6654190d314fd0d3e21084a8868713c401443198be641f432f430b85fe0bf416990268587073411d427981b212947f741fd9d66083c7bc41bf8a7208120cdc5a309e60f0c2c6419383ba0784483417d831a0bf20b0c23504d905560e88202815f)))) (q (q (q (ReplayFast.packedGroup 6 0x381619483a488031004702497f8fae25fa8c6c41706c9461e320914d204e008c8c3518986760ca28c3c0270856074a7f6c6111fda199261fc5f7187d46163a1849ca307176c0ea505da0ba02224efc48d0562277a0eac2b11001006e00d918503a945d6236846114e1427661d8980852f30ec4d441d5852e0b5c2d3909d026614540ea85e505fa0b22878c441067e07ba584c4e5153b169c28a4a6f821218b214bca6f052d198617e82ca852f006c83086230c4215b42d391890ace460c8ba82d715fe2a7408e86610bca0a6c14b4a9d95fe169c16b8a9d16d2146a330c6610c8e36548ae915b0b363fa44e2874921e1198631b918d096a1e1c3a48661096a3fa44d446618526198452d9187151d198631b84b50f421d9c3c387490cc23fa4584518da316263c56486370f421d9c3308abca31712bc5525189a30645d400d90610c462b04310856d0526272452a8a89230f0a2c2368f3ea307006c8c191858cd241828c1d183165942762d382d72139460e52189b523030a2c740517f838a152a8bcc7590f66197a8bbc2fd2081428631a8637169506f60de86750daa43b228cc4e50a31317e2fb8c5e8cc319842d784e3214104a609486b70ced40d681a8610a2df10443be4be58c6e2f92896cff118a93fa6208849c9b2b2b042cd898e97f3169c8a74aff8b4e004c03e8e9895bb17e41554a9d8bca13ac8a64a73896a12c457f4a6b85160c1200dca6f0035297e0308067011a025c896423b80c600548b9409b813629cc52f8a6a83ab075411d4a93a2d60b22530c019013d026e5308d95013529f62578aa694c32a4c558846b14c10c4e031801f2299026e53e846315b9006e8309175013619b42d391771d3201f45fc91792112418416b81a90c122a748b0804f00360f548b78313059207ac7f4516f85ae046408883a102c614542f2914c953b169c74c917900c201f48b0916e94d72a742338a6aa2fb17cc8a4517b88160f528bcc2d70bc6179c215851b026a40aa04dc5a7013645de013801309d20a5a04dd0610cda45d424785a705ae3a64030807d00ee45e41ea840b013645da8bcc5a71d3201f4030906105ae006c2259177a2de45ac04e802317f203f416490270626058c08b51759a02418433690610b4e0b5c07781a9089e05cc0b685e30bce146c853811121fa0c4c164517385960b34032916aa2e3018c03282cca2df0b5c8b58029026a45328b6c00310bd12fe7d284bf1d4145ae14d829d005142fe02f90bea2d3069c08951678c7218dc5874c558f36315274cce9907b545961ed91638172102a8b0c5ed0c820a6c27585e8a2bf1214158900aa2bb2d242cd89d09947328c7ed515b961a166c4d45159968e166c4e7514b8ace18ba8a2c0ef2287120c22850f781de43da753c40d1d4d43ee08e82ca9cff39fc332509d8a2a427428e50f38b3626d2869c40d089142962a5854707ee4082844c5a7112141862f685a71ba5171625786370f421d0c3bd876f093e228408e85c70b8a16143428225228940a623483189d4f438c2274d2fa1e61eca680c48522a92f9631a8639162124de3a6877b207e193c152825900d22f9219fc0db032205b219ec3af067a0cfc51b8b25158212d449b4cab891a27ea49bc2d7169224dc31a81390f4212a45768feb0bce32ac3314cc98c0e04e43a783c1077a12a416185bb0bc62fda61dc1dd05412a8e31c90d28f031c14184433f964a0cfc19e85a715462b0461d8641168e40944a88d2914aa065457684610f0130ee560864708de34a47d74aa3964a0cf419f8ac1096a34a45a486350e9a1cbc3bf8aec867f0cfc537c5a721490cfe19e833f164a0b5c2f686410b4e19745608a6f0cd22d1a537cb49075e2c3452a8d0112ab1d243dc87c8926f21545608b0d1a5e2d2219fc33d067e2c9242ac4b5095e2a8a19fc3af15822c3461d8b48867b0cf42108449067e2152475c24f054d21562428b46867f0cf434b842110aa2c9451b844f08920cfc22f80db0c16452c4aa4855867a3d4c03383c10842113c5a480f111d600a42758cc8867f12dc19f433d867a21545928b0d146e0ebc2579061082e2bb242acb25161a169c1d788550892117c5a38b49112a120459f8a8915da17ec1a984171fb6116439d874690ab169c00d85ef00ce178c211851b0a2a112c04983ed07ba01040418fdf10aa0b5c0e4816308a218845a3433d964a0cf449b49ff8be63a9a49bca6f126e28dc19f4937926e29bc1699029075e10342f3842308960fb4586906122a642243c989ff2285418631c87870e922282537c4af16190cfe227844901b6117c19f4937926e113c22480db08be2c34257833f146f2ccc4ffc59d139124de81483af0846112c04983ed126e165c4ff8a6f19ee3a9c51b4a6f88d229bc8308af0946f43ec58649ff895e2c445688a36926f0f744ff807d007e114422f8937169127fe0418b0d0c7212bc4ff913d88be455288bc5f7188127fe59989c907773f842ce89fe867f41442e08dba867b169c1dd844b067a0cfc22784490a36145406d845f03b2154452443bb8b4e0fb41ee83bb0126006c2f7806722b2113c22480db007e117c89e8855010603ac0b19117005145662d383ed07ba024c1fa860b003640a42f780670bb2178c28d8515008221540418fdf0caa07240e281630a9e11442418572a2af00fc0414cc98b4e) (ReplayFast.packedGroup 6 0x465c4ca8469188139b654f8ad1126f18dc3eb43659cda06941b2811d126d0d962578639092231f41b28ff91f950d9663e85c709ba0d945774fcb895e18e47e54937834a39b4257863918fa0b5c8138225126e13747fb8ff983c646344d0493798fa24dc4e54ff7895e18e40d28fcb98fa4012736cbb7034a1a5c589497b8b3225ea61fc469187d2c064d68afb88220fa2280cbb71cda2f9454b8fcb15f61664324877b0dd61d8c2808b0113593f2e54b8993158a15848614e6d976e006c56484b508de39b44e69153146d39b65db8ac908de12d416b8139204e089431b85990e9a223c39783af095a10348784bb7834a006c5db8b389a9f42448024bb7834a2cac0d28bb7139d1dd62ff8774976f2edc0d28c7d096a42843eb4d1d8bce326263ec59d0b32272a5dbc1a5158d2ed600d8b189623069459c4b018b3a078c7fc905f2259140623784b5225a1d6455185011a9d2b5e05983fe953f167451bc1e322591b7e25886de87d317e463e43b387d20eca1b2d16706ca13748c88b0e937312bc80249a5a0ee10dc21c8fca867b0cf4256498b8b3a16644c6497b8c1a3fdc5db48f39c6e11123d8d1850dc107be3d889b4834b069400d8b19034a07bc592488d85c21ede2fe8417218a415a0f7c1a503de1edc4da47cd95fa12c455747b789ba18dc3d8cafd15b61df60f184170c0a398a36dc6050f611ace03e81728b8b179c51d433d82720b5c1e0919d22d507be09c82d712f604e416b8c990bce0c4c0f7917684b7347459641ef82720b5c64c85e7204e0b0c11282cb05c2109c2f185d9034a166404e819f0f6e05bc2558069075e309c3bc86db0d6626e44c589b0834b0cf433485eb00360b5c0a582b504b62a7c0f781a516022b7c2578ad70ef9069600d833d04b62a7c15a814b03de17fc5f289850bd619a456b82d723321f3416b85c50eb21ecc32f857d034a2b823e6c669134a166c51b41ef97ca0c045728b07166e270c20b84af0b361e84446874316622d8430381ef0f9a2aea12dc33d130a0cf412d8a9f231619a42f588f315af165c6e948f38c6a19a416b87590f6623cc3c2477d8c6a1d643d9878505c21e843a18b610efa04740329040953f0cf416b813912f732642f3897a94c304e416b897b85960bd48a683132076200653083bd0f79096e19e801b1002261416b82b5152e2f94180814b0eca1e843a1825b16222bc456281ef16c1096e54b877b0c9e1e843a1874d0cd20c040a584dd12f60ac40d4832b05122a7c8b7811d03de268c0f1825a83df1d3439787590ea611843bf81ef0982030c0bb80b117692a7e54f8417155318143ba4a97896a12bc554497b95ae2aa43028e6c90030cf400d8c99081a176421081391692200425a8ac8900318dc2f5866913da165c16b874d0e5e0ac40d4862d100205b422f855101b611044bd4a378d0a23ce17088f29333424c82b49858f9a176451d48f3856244a20d2c4af0f421d0c2fe81a516c11df65b091470cc50cf600d833d0ecb28dc2cd8599137d0cf63b2811d067a2f9400d877d11e6292c5818ae112aa2d82479cae5130a2c1a3bec765023a0cf45f288f313322a5c2578ffd095e2d847f4877d1536103451d4a9794ae26a24ccca33130a28e2479c765023a0cf44798be50f421d0c58a8b6115e9261625791908ecb006c3b2918900360cf43b28b3b149617fc26482e90d091d9600d8765067a266416b8be5130a0b8416582cd0bce089451d82e9152d24de0f18936952f25d40f1918b126d261619e8999152e295c19e85eb20c6179c51d8985095e17fc3424985932a46844c2506385ae19840cf816d01de461c2f88685096a443a52bc1e3146b34bc3e4499985ae0cf45f2899905c20b2c16685e7044a28d40f18937096a12bc5548a3b81de12142264a3597ca268c4d684170c0a12bc7fd84dd1399266616b8be5146a28ec3828307032205b406d8998947741b43ac82a1095e078c4d6425b84b601a40b749999476078c4cc89ac94770a9c37586491a02462a51acbe5147628d452b8605095e105c664c4dd1ff52a5e5198a390bfa38e24ccc4af20a123ce2578b148b0713742c147b78b762fda264c4af160511b60f091928747190488a914c867b0b5c09c8c990bce4534210906f05960b848138225003210341d1801b09560ebc66483bd099222f40b6816f01b601a419e90630f6e2a5c4cc846d08c229b23dbc1390956036c8318721075e1edc47984b5111d23ce61387790db61acc47947b781b604e4255845f0f6d418e8ae859b1b2a22cc4cf4a978c6e266425a911e93332aec4c58ab28f6f0ebc2cc8c270f6e1dcc25a90628f6f0ebc5608c270ede1edc564866313162a5a1d1c01b074626648c4ca370b3626fa4ccc3a305ae04e464c85e705960b848a2801b2312270c4c48999234312d474d51898746451400d9189233f12d455b518982720b5c64c85e7204e0894255833d0c6e077449b43a380360e8c3b2c599146d0e8e16b81391932179c1d186608ec312d44c7425983c621cc12c86db0ec90e8e09c82d71932179c81382c3044a12342ec84270bc617ac320809d033e16ec0b784ab17ee0f3c1d7833d2312309c1d187730aa21d840f08bb6a33b03b403e8170a3370f440b7518b896a462a8ccc4b5095e2a828cbc6390c6e269a8cac1e3232720445db51919ffa2d828c7c1fb0a5d)) (q (ReplayFast.packedGroup 6 0x45ac2de8e750ad2102c1ee46c582660b322e2c5a50c7a2362286c2dd0592418418b888088070b7403a828f04e1068e053845f0b8a029c89e8403014e1d9428681a3139218dc26e898f0d8a17cc36f89a88d8b26b42fc86de8347117c00d81ab0345143620180a70eca117c00d81ab03461f645608be50eca2c3425887d683470b5c09c816f03460f3c3de4501943611ac51244038a02273c5a68a5714b1068e16b8139034619842f3877b0805068e00d81a309a10c4e20884b10625057e28682a0814f006c053815f08fe171600d85858cd606c42694581844a1612201c1390959057e053858102be0acc20185c5214e03bc08a45c585ae4162201c1ab0035057e05385c50036029c33385810bde057c2014585875e161234bc09105f9100e00d82d70c8219840d1840282bf11440af84d28b03029c23f801a89bf13742c0433d8aaa2d0a053c33d014e41f44e4433d8c82006c19e866b05ae137c2e9865d0bce06c4053869709ba18dc7f087910bf21e0c3628dd515491b162088dfe89bf0cf453084dd0c6e029c394907d15f626a219fc2e10d890cf6053833f0ffa1d9468e84df067a12c43be47fd8ffa029c3ff85990c6e41f44d484b121951ffe68e833e8ffb029c4c785990fb3078c2b091928efb41f44c6433f867e1d9405385f917ca1ca43fe877d0fb22c323fec9a90fb312c4620477d97ca078c4d28c408e5317e46db898e867f1d9405382d702720b2c170833f0e5244bc4e88b4915ea078c2fb89a48e5333dc51b89d0867f28ac564898f03c617cc19f44438c6a18dc5624403880605ba0d2cff10e69029e05384430349100e32e83d309a9069663e85d30bce006c16b8641080606c4335865d158e428434b872913962bbc58781e3081e12c40d28345028a2a2a394d0a1003606c416b84dd169a17fc589817f096219f4394872b0e921b6e22080db0db605b234bc2d70272466c256440398fa428434b8d1d080613745a34403880605fc258874d1ff640fc2ff87cb13a51dee03391768d2f26445168a571595100e56a840f0805110e221801b05ae190473085970a162b043ec8be5161a12c420886968887006c16b86411cc2165c3be877b0886142c3fe84b1126d110e27089a903c6110c0f186371a9e29da3fec4110962137431b8aa30e9a0d14554897c8efb1f644c78aa509ba18dc3be8a9a8fb3006c3bdc2d70c8239842f38139095a0f44892477383c6273a36dc11d09391a5e7b6834512fd110e1a28ff6814f14040534313a30a1e82053cb47169a428463e82d7158e029c58984b11e6e2bca053cac700360b5c09c9027044a0c4c0d18c990f7a05b40b7840d075e0f3c06d8c270ee61cbc2218345014e2a32280c5010035142e0d58252890f181c24345018cce1f62270c66717d5121e33384870ad618a2264c5fd082e431432f42538cce121c129431385ae0c4c00d8139229a40f440044038db625020d2c77b0ec63db42858ac2828b10140a2417f8822441a094c4090806027a00dc129176a04a40d2801b02fe2cd4264846915bd132600d81a5025205fc59a89bd03df077469c417f82fe04a400d81ef0d2e13220bfc01b03de1d940bf812909c211a4239914514d9138631b90ca83df04a400d919f003604a40bf81ef0c6e1d9486541efa036396a0bfc01b162204a60d281ef0bce04a40bf8b271366078c7438129165105fe0f7817f1cc5137e83e89a6867b315437582a103c6465c865412983de04a40bfc5e706c904a628081ef0bce2edc094846f131621ec5628879131a18d43eb833d10a904a65db850113fe052c15a817f1f962f9440889a7139a1ffc3fe898d08220fa430884df09c21e443c7872d21ae3fac04484411fd241c41a380df025120465f2885c82ff12d46db898c825305fc094433d82720cf2280c8110b3207bc2f38c99132626e42808dd909ba166431b899d1346105c1f44501932a26b42348500937318dc2fc8a98932707bc2f38c99102213742cc86371372260c4ce8b01132526e62cc863703c626e42fc8ffd1b6d3f2e68e81ee902307bc2f38bb706cb03bc22741ef86ca07bc59245079022141a736c5e3084642920f7c4dd0c6e39b434b836503dd0d0e27783429e6f105c3c38e9b0e920b8487d849c9cdb0d94594ce631366078c5db8b290ac23cda731cbb719e717e46794a9f8b3208024cec5f304010eee86a845a86cb398c1b28a9f08d20eec257863910ba2672731c365153e0eec2578e631bb311cc2348dd91305398e2cc86390fad37668a2897c95a3036c2284a9f95a20eec1b2801b095e18e454f899d0eca445a616c7910f1e435c7f58ff309392b461dd83650b3212bc31c90ca87770d9400d83bb0d2e1d9473685f30a02376456845018be640ec2804a9989ba3f2a280cdb7134d0eee1b2850115323ff431a8c2d10aa0eec4d34c2d8b3240ea54cc3650a0217cc31a82d702723264165840d185a11a423789831532078c26e8e62985b0b847fc9041133a198c61687b4a083006c3b2903b8be637627fcc2e10be63fe425a8ac100361d946ec4ffd88d211bc548498388d211bc4c1433fa1fe0cfc7514ff98b3a17cc3424fcb83c6398c20681e31d0f17e415086eb0f363a1c3084e6d8a020d9434b915b1cda19144d485f903c603bc7e584dd1cc610342274ff79022142a7e5c5f915a236da736c5f91cda) (ReplayFast.packedGroup 6 0x2e4c1f5835d0182060438a86b101f5131647e845b0be6230c00181c100a6013c234806d109e33844448113095e06441d483a50aa20fe430790330989116e46181c108b62274230800108a2220a22dc8fd03821b244618051009e00047918e65022606443e0888319c222d4257845a8f8312d422dc4c30ea23fac1548662838323f40288017001600640e080f50296227445f800111923c8c001820f04163d8c77081eb0482098c3ce8e0883f312d47d841c1808a405c00081f91146070422d457d98923bfa22dc0db08b641c20e0c5f301b602640298051002e0b8417781c110320b4c077814305460b2c37086eb0bca3fac3cd8b5d0c1e16b42ad889683f3405c00081f9116a105c46184af0bfa000431a80db0546414437085971fd61d0c33e865f1fb613642be85ad075e163447841f9917e17f446180db00a211a4791820b1d45011600081f918fa011222dd0550545011602281f908be013c22d900f0566046222dc1f90bb2228c22f8c69119107e600081f9008a116c3e089030132014417e883e8f83026400081f91206011422d82fd05d23a041078d8c8d930004451445b80022122114c2e3057507e60fc88c30be218443cc87570f1e3fac001860b008a176402787c910c636ec22d80db045222120ffc1ff0a5d116e027845a83f3227446180450be21764027883103f220cc22dc48318d2403c8398dba83f3182c30887910e5a013c3bf8beb01b607e2114c6d303f3064478941c185d220da07ccf750a563daa071c13905ae0b2a022c85f01f2230c604860b060217c40228017001608a4428848f06de182428f86110f321d5c057912f006a0bbc07187c10d92219a071c3010be2176c0cc886d102a12bc20b82d3185902be30887990eae1e3c39b879121ae1cb402288a5110a22dc54b877f081e2fac31c8fdb16c2130407183e908b611640588179066a0f9c08e8ca3038207e405748519b5e01447918d071f1a3e9c18789fe845317646a78c551186182c2f88051009e3a140018611006a44bc42887910f1e1e6414382e1095e105c61f90d70e6e1d5c6028fdb08b6116426086090a3e0aa41148d569a9f22946a784830006213a6a7cd07225d217e60488c308d2227207ccc0901f2117c80b806c81f330242f880f910be3a1424190e519c1217e07c8c09000644bc683848310bd341e028804f1e460aa47324cf78dee0aea07cc8c3181203e443e889d0c16182428f83010be218440ccc40f096a1e443c787990e5a3fac39b87570e7a1dfc816907116ba116426084c301c20cbc0bd83eb033103e630583010be2229444284b5081e1824742851f06de18445f587910f1e1e6439687370eae1dfc816845b08b21304070832f01f20f8c0ccc0b10332427c1ad4ca380a2355c73d8055029a43d263ec5d918f9236e2cb851b11b5326624188c3009e22143bf80db01c204440d487e6991f120c6704c7d88be11240364c5b881e116262ac48308912e4e2958b929893013c1548e528d8f02a40cc86c700a91b2614384b50982130c1f280b102f6022c38586c90d0e06640a580e101ea341c3c08e2c98230ddc7dc4c09800223da5f5c4b508de43825dbce310de240ba5dac483202d2eae31d867c9753352c2958d7696531cb48164b2785aa3122588cb0d046a4502586c5a518b52326036888308c22322580c54104052bee0408bf089bf166426f45838b32160a577c66922bd2b562d58baa959716246fa45058b3214120b0c2d502c122be2d188ae943b16a450e4a138c6a284a0bbc1771c2523ae335909a8f030e24019805484a323ac321825122361e02475c7590e9a1c1481f88eb06112b16147809e955b03841514a7988fe1132533c195096e130a45dca7914ce11cc55647af8f5e22ea561c075191d2a9e030806707b526963ed8d99134a36c211dc2d7012a0bf411d4aa389d2145217dd0a70221061e17d8187031605ba50ec4eb03ce145a09bc13701ce05c24dcc9b914b91aa6014813522e51a9e0c386608a03089c12b41498a0211942388a1c81cb1a9c0724121829204843544a138c7618dc5094a99895e328a545c423089d29de0318065204d08e6739823894c329847978df104923b32530ca610486093c6f54a619bba09147604a3785ca0aea263c4b5098d1f5e09b87d683ef1974875816e8243423c0fb8245024128b60c58fee9437008c60849ff841e3d8a4f1c47f08a1275e6bd8f3f041e3bf24decf971b6126e61718a18935b0b9418349a79ada3d3c1bb8f54934b0dd46d049938566045a0bfc17f21f22a9a49bc2e91325065e49b8d37032e3aba4d1c1dd043d26461bd83951aed24de4c88936933b3d2c6c7820f1e1526562f98fec806b17cc01a499385de278a15ec2e520ae437c15e4991842a08246a5497f9afe3d0c1078f0092fb05cc0b8819f1fdd250604083d8926f3bac0cb8d6290f70bbc4eb46f18de21ed2067c0cd019e17a20d3c1a71c511ca63948eeb0426358a42ac2a105ca2e12408c1fb205d20061718a168fff164c1fa85bc8ffb01d40b747d9835e027c03a8c088faf10a4254477d8c1e436c8a4477b81ce05b2394c2110436352a286c50d09ce169411a859300ce0b740408bab11020f0c13981e70532023c05d8029026a05ba36fcba916b914362f685c5046a139c2d285930b1e0fd4201850d0bb6019c0408bab0786))) (q (q (ReplayFast.packedGroup 6 0xbac2df8a530f2a0bac69a47d393e20b8c517479594a6085c10c820d1a9116fe1088d30802b00542df88aa89f713ec7fd475d85ae449c00d45bf8b7e422400a855b11c516fe4308565002916560ec90428933103c232844084d703845b941d59fc2412c7ee416b8eba1f2200ac01511f501ae033806309550056035809700420054194401d8426086c70d4015812e008403590210aa2277c04a801d16a601843298655012e0054046800d00ca007c14c887704e207ac403816b0b7d00762ca860709320254046806700c200740068065003e018c2a8848d0c5218bc3ca86530caa0754255829904e207ac13587d312fa06dc5c887e28fa7018400e800d00c603d4084816e8b2b15442ca848d0f2b181c04b806700ca18a43298bae8b2b01ac2a88595012e008432a848d0f29165630380970042019400f8063204e17948548bf6893301ac04b802111f6408424383288617169424c42b78b56400a148d04d0941075603380650b2906762a88383033901ae0ea806b11f505ae046829905d501ae00a8095012e023443b806b001a007c17e816b11de0a440f582ea82d7084c00a8095012e023443b806b012a0bf403280631dd23c2415b8e7a80d71544185816b101601aa185c0950aa201940318d3323060c2a175c21304360864756422b8b4e2a9a0eac1d50aa208ac17545bf80c201942bfcced0afe33a41218cee8aff09141248d3485d7238c0ea8c99012e16fc00f82031b1a14943e9422b811a005404a809710ee32642dd854883ab08ac6ab80950aa20bac3e98525119e2394474880f104623742bf87fb03aa0bf23fdc8ef1a661fec52b88408aff025417f857e9047019c0328822904f0bbc342480f812e16f23e9c0970b7a1f4a15bc2b7101e0ba441747d3803e080c3e948238b4616423e9cd5b0a42238a175c5d70bb6007c101809500ca018c18582d10afe1f4c04b806700ca0baa3e9c8dd11ea209c29282ef1a9915fe707801f0406025c03285770b7e1f4c68a857f0a4a23a417788228aff351c2bf8d5a9a2b357c2bf8d908fa7007c10180671b0e34541548d52845723ec2a88607012e1f4c1154d3380ca018c41548ef80ca018c16a82cc90570b4c166426b80c20194135880711de089c4154ced99da34cc1278d5c9aaf007c8548d51001a355a6c6cda70a4635426abc20d03e234f2110c2210549353e24084509a5740345f083d8853f009c012829e9a2734ac856446d8b3211b2683c427094d245651384b71229141689f850499fb0b5412f90270316027a2e1c6470ac2170a670c4b7096a2492668c8c708463a62651c1a901de1d1264cc06500ce2e3263ec4eb03ce42b206ec0dd0545312625b8758987f17b46244bff971633441be8cc491b730fc46d85eb15e5236e46d846f17fd31a605680ab18f5317e0f08ab897db17e485d48db88be036c0898bed214e236a4d7c1e103ba26ba5f6cbed187d312613181ec987f17bc54d4c2d8bda17ac2ba4c098bda17bc0f08aaa8f0302b43c045898b122c72602c17312ad2ffe56d81ab17db03844964beb8ac22b82389c6590e252f4e22a8cc0972f089c15f4b938c06463a5bbc82513451c9e30181fb187614bc39386e096e712e48284a9f81b60a8c22f8e9e8b8707842e145178b52145a3dec3c50f792a5e17785f90ab6413c89890da94a7294c7138d4494a7294c107820b1d9d294e75c82151de501260238049009a344a4ffc027003e006400882d7152527f60e28c06877717f41dd905693bb07844af490385de0ae2478c5a70a39236e32c816c917f294c17789dc8d4b05ec05886a4916f0fbc1b5475d9c8e1d7245ac4cf017a134a44bc4b90eb12226333847d0c5122165198bff15e9220e441855b0ac22cba441cb390aae2d0a43cc563167121de3e9809e90eb083c6f2486d8396301a431c2db02dd217e0c582c517d9216e248814290b32f4c08c485785061c2a428c47f09ad213e2d4851490970b742d28e609093199c26b483f81622dda25fc4bf1f4d20de27285670a2d20ce0e690a887e70fcc19b8328906308b42de41998b420662416c04900960aba40cc2af0e2a01245b94815878a12b22e1d0bb0b86141a3f3c65311291f0606d844c8e2b0aac157818101f51b2689190568d6318f42d18c628b130bbc4fe457d89661d62293c04f22e6034401444c58bfe39ac3c2445b8306018c05e8b9688af060c0a042018b560a4a0e0c5890b750666273858e815f33dc3824045808a0704604889d08be230c5f9878f1fd6000c2fb8053009e02bc31a8663135600d42d6819904020aa42958e5e8403014c028804f1e36391429384570cf906662fb845f00a601440cc820110b2153c27684e509b2216c54f88568403014c028848310ee153c27684e509b221e443a889b040102be0e08c09113a116c22f80030c16218c0868483021e0acc4618bf30f221cb4442877f01c21f9c25a80030bee0c0416d84c5105a33f405788c2898b2fcc3c8840f20da18ec15083e918be07640f084d911b5116e22f8bf30f1e3fac3c8872d0006131422d8c9910c513165f9878f1fd61e4483685f700a2013c22d884b054236ec0ec80db0222064472e8289032d116e028857d0cc50d762768b0c838323f422d84c519061e3c7f581c11a0e198a0e0c45b11fa13140e0800300a601440278fc71e46399471a8035225e) (ReplayFast.packedGroup 6 0x3eb40b481f91186013c77a416990861b648b68fad085a0dbc02780171146046408b891f032205a40a581ab1186232425a8d7b192a37dc128879c9deb3bd408c4fad88be3eb47d784b50912230a7d6c8a3091242644614ef58356247a36cc6d922d923f6303862c8db31b642b5884301320bf402888fd11be0ba477a46d9a2da1b640224c11842a35523fec1ad0ff911d611b9026879b0f346d68c111f890f361e684751b493eae76186271d993e762d38fc89f2f07644784f758ada120431486532045265e2ec84812061261e4c1899708ca261a5d2c063174921e643c85610aca2a0243cc8791519373e02c805f1b9d3db609187b69eb327441458a5a9eab11945744f4385aa0b2279fc28b139d3cf623d84509e6f3f7c2274f2f88aa3d62791cf9d08aa3e9a78dcd8708993c26214842700513c062d58cc29dfb15b45e34ef788ba146a6ebc1e11bae1722775cb7307ea2c32774c04103e1286631a863b14313b3e7f28b2b15e611845634ec18b4a13d4119858e8f4b0b5411a87a4922f12e4070904284b7096c59243ff86de0ffa489c091013a102a096c12d122e244a75cc2d305913ab61f58eb084ef017413b90b49d4702fc2054d579aae2d32412c82504453a7e11a81989d23176c2f285469d1f02042d58e989d1b078410e855722a13a1e22485e3215902be08e80ae9d0b0a8c829822893d30ba44f445f58bea156c3074e7b8ad238ba057c0af060d39d62718b929ce70acc08a4e6f832205aa735c65507de133a009c025002603d2732c1d91c5d247e0058017123d398e2fc8efa8f63048c3d882a29cbf182c159412d922e04b248fc0f5022d245e17182ef123d245648a84b9096a245a678cac9096a2cb2520ccf1148124464f780e1122127ae4f58aad121d39765a485991675396e5258e478b3229522c5c58b0bd11e360ec878c9c8b05344d64e379c6e0a9271ac947156e3f3459c48e59576401c4a548e391c62392714c0d30319389e17786629bd70bbc3c24d8781d203c4014452f8bf614ba683cd211bd51cf6231873c887f12d421f435189620d42632c3c11a0d14062cd850095af0f9456b4ac385b62b0a0d1c4f70345029e27b80a68eeb18d43ba484b897231921b6c3e706d919363348d8686b318f41ac41218c9a04821dcc061077108ee31e884a83830fd40e04021804208ea5e3c5a1178d0fde2a583f70b751aa616b86a897ef181c5fb48eb88fe23aa709c59b232909662ce82588477003411d4e0f89623fa26ffc4b91fa932362528ef68473010c8334075858a02445168239019601d2186c30d062e1972474cc8d11d20e0479e4c8d991a37fc1c683851b3d37fe7d583931b2532366468fac8f8b1f147c04df58cce133a6f9c5a71b2137c6260849b07f20ebc1ea4deb9bbe006a6f2c1fb0a61377e2d58dd29bbb13dc2b74dd98c06413a6eac6071cde42047174dbd8ad6202a6dbc481202d1cf625a873c9b4f06540b54da188fa11326c8c40507a91b6e20886da9b1b13948564d878c0e40426afc5ab18e1357626d8b929ab707ec7814c8d991a3f02655c56b1955355e5a185af168d354e2d383c107b5352e1f8840a8a5f138c2d7852e8f5f05ec3d74a2f945e038448f4d478b7a1632698ca1b08b9348e11b81d69a43168c6e94d1f8bf22d5a4edc5a113b534560f090049a1318ec3c148159562178c40a4bf388d22fca2e4c4db0c02172219dc33b204133e633589ec94470b8c1778a228abf05bc01f816c8ab3010c020817086b3169474941438196050a18cc54f0a9616b42a88318867b0d6419e855f0ab22cba19ec33d167123562d188d499df078428482a6989711bc6254ced99da33bc691820b1d2133be10a82091a4133b67478d1f041e3a32675c5a5046a0b5413945099b7e1422674c043022d330e20283dc991b23a41c48da084ab095433f82a098bf16a428d4c09a03230ea5efc2ef21b92f4e24d83af15f52f0e11389029723039c3a24b738b4a08d42c94ab1878a2f2a53ec5a30b56006a539ca7314fa2ac2580c0b9010529b616b8641128317bc32e43138c720c4a2a9c5ab12810d661ac855315191ffe3ff85b694d736f405b825f0529295e1df8a538b462fd2512c2b30c4e044a4fcc46908de28924f8c833210209ca4efc51f04091eb61f183710f59276e273851a937302fc5eb831d0b560a524bfc0bf2109150e29f85430bd125e61f28287216924de05580548b6716cc205423f83a608fa1f0c25d052906360c680fc86630f8419883b491eb330c15d407585ba01d40b948ef94d61c1c61d48e991d236641be8fb491d30dc41bb8da890eb18dc43a48bf917e0b8c50648e5949a0b8c50448e385d20bbc4ed48dd85d222fa467c8cf12b60bbc4bc48cf85d20b8c4b348ab926e26e243bc2ef13b11e5616a879490eb18e431d89f88a830fdc5808541004e0ca20b4c169105d210622a88da84ff028c13f482f807e03d2411c5ed0bd6208c604846503c22c6a411c5ed0bd617bc230846918bd203e22a8bde900f2f5465f8bc317a6236a3fdc46514d908361068ed71e02082c6bf420d8ff6084c1068d368ff73abc10c8d4a8fc7122c3144795859e062c16447298e521e54677821119d51e56109821b1bbd1ca66f9887519f116fe394897e86a31044646849a803b0d4400e8d09041e387a00ec01d042233ea175ca530f2a)) (q (ReplayFast.packedGroup 6 0x3d5455e4dbb956e1194570487ba19618dc6dd8ac08fa727bc3e982e510f5032608d80c9023133de3058e3509ff13fc69c498b83160bf246ec5e70bb6379c748409989c6026245fc8dd117d251680d90b8920f241c5f1898a802b00540f54907920e251222dd17f08b5262e4c589890b362ad2670cce119ee2aaa584c561166d2a8e5848aa2886710cc5e74a4f896a31024b8ca4f0b3625c26fbcabd164237dc7ea894c992b182c64a4f8388d229c2584c5650aa2182c5848c949f031e846cfcfeb0f91364e2d589408fcb2ccc4df8a051e6e292a0cec19d0fca364c1c38d9e932326446bc83831f012e5e0918b969ef3006c5928a43136a3cdc5004dbb8bf2432c6dd863701c225427b6ca890b36260245ec6e10dda40ba09dc8bd027612b254ac46b08e22a5279bc22703a9247e2fc8fe117c634e46dd879b128e076406d891e886710cc1f44f23a0962f0a78dd06d1875042e085810d06490f6603c83d89e1b156c5748abd17d22532784c55b157914762d3851c9d5319ac8004e8b8b522362704c6350c6e2d226fbcabd096a2c826a5cb3f0b362712551c5650ab62a122eed0b11a950056007851d0aa22a8c2f680150a2a178c2ee85d71bed053e7048e8b029e3aa277ac5510759229624188a493f327e45188465144d22962a88aa3002a14542f184eb114914762a8851c9d3700542a88aa31f3a145427588a29333024c04e81b68c3f0b9474d43bb881e12d41dd88b31332036c07b861e9cbf0b6c87b4e558842129a729ce530ac242e2729c5612035390e2b089c29c7f1124278c42311461142277c4f109dd38de211844889df178c27788a49c3709b477482709c3317cc25790349bef08e42274d8787de0cea0a3c0cb028d1ec625987b09a9312cc7b64be989722fa2693c4b9096224d267ec2a10e0e439a59bc6350c6e2cda67dc40f01c238dc2204ced956e33dc6768b1899ef338425c893c99db182c2378e3496230b545884c9590f22ecc3c8906d043a2a02531c2ef0f0a048c67b87b28ff71fec5314c7985ba3186040816e97e713ec802491f8e12247a5e6c12309661e8437a878a976717e43074a23855a2a024f4c5b5013d27564f48a2313a927a617189e8974b10343e04ac58266210a051c0330d8d01c66fc802d014601c2549c2a10546076406d891e92ff3a9c1f4491f8e8a419400548f785ba02044be46d385ba1b4a13dc27b04d9237e14f833a919303bc4f145f78bee2d5a000c0011e6d230e0008ba4917b000478448a580023c6a11cc0010471228e0008d86868700041a1489d8002422a444c00112fd21f60008cfc90cf000463c471380021c4a42fc0011525210e0008ac48d53000435441a78002069a41dc001176504a600081288fb300043ec4401800210023efc00122d51d6e00091728e7f000445e4673800219ca05ac001016906be00081ae813f000404f4029800200a225dc0011fbd116e0008fe68797166454442ad8b3a26020bbcd5f1a42068a0a8c00101021d144018afb08b605c2095c305044a0a2444040c784520b8c1568177060e031c0a8812b079612ea372c5ab1d251b6e0f084db2182349a36cc2db0d611b4e2d5808104e51aae11a914116e51a6e630844e8a4b18d45474477994a1ef42f183c51562217c25543ab89ce2352181c0010d350b162d2865c84d318e47ff4251800201844178fdf089105a61628bcc81f7036c77d40c1881e447a000c00122d902662078d08811f0f8c758408581c24262036c20916bd01162ff82ef13310006000804480a712d436d40518b4a163a000c001009f19ac0da81448033082c7214017911211f42ec844c80073ea478685251f4100068b6800310fa000403680170031000671f8000805f3c8c72a401980a6120c1d440178ada0aca000c08f0532005c000806d108601441598253118633b40ca87de802f01b40848017021e114200bc00310f9002e16e802e8007000c000c00103560112000c001051201b44218051009e002c00c801704a215ac2b68a2503e2036c46f82a319da180c0fd86e106063de2017c0810b5609d200bc053002e0eac2028044802f01b424682b280032274036808f00a601440278299056612340008487002e237c0fd8e4308aa3bba00bc051001600646b78ef10416084c766883b1ec9000e0b4842d0132023c0278017001609a447b848d01ea044c0db84bd000600bc07087de805f10b4005801701ea023c14c8051003207ec00e8cfb0ada08540f88e188007002c00b80f5011e0a640018051005e07ec70d402f8da6014402781fb1c86352477880c1005e11dc39f87410d561a2c07d808500a91b4e0298051009e07ec7218eef08aa3bc2134c8df0da609a424388f684d310b402780170016403c13446d3891a23da134c0f502250946159806c82d3397c036c16910861b6436982691186219c5f9879120da013c03690e3022101b60c888c310ce2fcc3cd870900da0144184828904a234e2134d16d0132023c027848304d2046407781b68da71b4c027916d09120464134819101b6210c37288a48da745b4244875b0da63e323adc04f1ca51b4e02984551f0507e625886da82d345b4421804f02d2036c0fc88c3022e044422f81910da51b6636c88f68da7014436987530eb641b4384830905120a84128c1d9032d07e606d848904d105a6216916d0db2) (ReplayFast.packedGroup 6 0x33cc6708c4109fe241a24ac0870bf20054307879b0e121e448368a930036131a20dc5f912f6141401e860f0f221dc466f84dd0b321e3c37686f720da18dc15181db18820fa436b882d0cf2106420d8b648133026430985f9002a183c3c8906d0546036c57091430929184e00a80090133026404385f9002a183c748878e883f03bc20f40998c2611fc2fc80150c1e1e44836863709ba0262053c0ef05aa29dc05388a28c27005431b89190eca184c48a86131232006c3f24613802a184a48cc015010e184c2fc860f0f361c243c8906d0c6e182c5f682a301b60acc54991430aea245453f8a8313ea08546bf4915963239dc4a344c78bf2183c3c786ed0f2241b45f684c70ebf0b8c34044c79876277204cc2a3174a0fa2043c099002a021c263470f845631f471f46e381b6398a33dc47f089119de1f983a48b630b5405340878292021a2c0c63709ba434c33e4149802a11fc5688e62810f052404c8015010e131c2fc8a1f01f718343c8906d05463ce415040878132052400a85f9143e18343c8808701f5052604c80150292131e2fc860f0f2241b448e8aad1455052604c81490c16120c80b85a722861124115842309e20acc74c8c7d0cf642ac26541498bf20054307879101f617e400a860f0f2241b4871914281f7245407d86371e6503ee51e8a291bfe2462053c29b0462409c3ca81428133005404c80a7119206ac2fc80fb029218343c886f7098e107c5518e530bf218dc3988b57096228e2263c5f90dc61832053c8c901f6052405381ef12d1029e16e80a7145503ee2fc860b01f60d2224ac46b1929107e0d58744869306ac2448e73214e05b432a8144818b169c71540a7835603bc23f816d214e044a04cc0c513f217e400a860b0c1a1e448368099091e029c1a48c3b12d90d2630582dd01023ea40b890a71325029e00a85f9018a18dc5158beb1466165c2078e5305ba107a04cc0a7002a17e406289f90c1a1e3c31b8099144e28c42079089147e138c8604099814e00542fc80c513f218343cc87570f2218dc8448fa914562fac1a4859b12e2006c4b5809912b50d26401874507f2064426340a7818a0d2400a85f913f218343c887710ebe289c5188a3d1482103c26e8e691a1207644ec8581014d0d2606289f90691107e0408c4a869300542fc8637069228a472d8bea869317e430687910ee241b431b85990b622fac24a40c5818a451450f40c5818a03bc689833383b234e2062c015010f184c52540098bf2183c3c8906d05462fb401c878f0dda20b43b886370b32137466f90cf03b6021c44b8d1f0f06037425983330cee002420f870f08d60d22043c0390c1e1e443b8863709ba337c86781db0f060314199808716d9258600a86811876258279cc1d901b6344a56ec8c502b21f82340c5f905421a041048adc9e6f0a2c4cf4f0d9876263a77ac7451dcf432400540f3874215d2075c0f301d6219a75dcd13215a03cc075822b10cd3a6e1078f389cef12dc4384e538b3625d25e1ca171e6e2742551c97514b62f0c4f046d78b323f843c786370bf22a8c62046798f96124a24aca290f9625a2249c03d19be137431b85f90546076c1f4882d0666031433c86770dae107c249849509be309c114828121d916c62cc85b09be3103c6ac45b192f613740ec858083ff138c2d881fe93ef267c75d89f686730da419c844899a336dc66847fd85b21ff26eac66b209105a60c581688d570b543554dcf89d22a72676c05b1b9d31de2578df0989712d473b46c98c6a1b225f5c4b518951f8e33387e290fb018443e4be58ace3752293d1710a4d25fe31d900490bf45c442f45818da6160457d496185c62582309c6130f2241b431b84dd12fd2aae2fc8f8e95231c841ea493599ee2a447f289349547137486784310cf92a4600d8cf6949f2adc44b8946926b3de425a8a2b1582263c79b89ee9247248c2598a90923f12bc25b893490f7466455540c39dce39440618e0e89ff292c48f8ab6802b33b400a8e9b154621ec27f8637149e165c32387650ac2451416e8081156e394c7f08c77081e2faa527c5f9228a21ec7298a4f17c93a6e74d8aa29d4f194c32a826c9d3712242028ef49d233fac3e48b3a99db00545519145154642242a88e911f2e34e2647c8ed19be235a5f2c561156d032608c80c9031921ee2b08b1889ff15845994499891221ea00ac551093213fc551801508f60eb224ccf0d1546422424c487b8cd6402224cc4990c8e19142b08fc88933158455b894701c22ab4374873309322b8227fc87b09fe13ec43d84ff1eaa2a8a452d02d125921ee5518cf71f5a3f1227fcaa319da3f2c7538aa309fe432c5e78be501b6323a27dc5a71d35005627d8551153a13ac47885a7114a005443d4b099b2a37fc87944fb9f9a229458487651546101427d8ea71f423eb622f90171f613e8683e8fad13693a9e7d08fc489f717e432486eb1faa0a8475384fa9fab3e848654fcd954610146764fc9956e09ac4a348a5954610145518fc90b5222945518f551f933f247e5c5611f413f266768aa31f8b2f3c7e0c48315a133b62b08cec9f633ec449f84b315f93ec623484b712593eb625784b71272334c7d4c0db179d3e8658c846915c121ee551840510f63d568448f0c90f721ec67bccf7124e12dc5574cf7896a12e449f487b9ca633dc43d4e918ab6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ce07088f3155926964c78aad1215264e44289d506a622fa0c2c1dd17d9046e08d8117030a03f24c8c3f107a9263632e8173130f06ac33649838cd61ffa4bdc5510b7200524b9c2131de1154e5eb84a50aa51d863b089b492e310041ee49538f8a1f944a9846f156d25b60fe8f191aa1125e79f8a5886db0efc04f4335866a125c1b6496b844a1a061d78b8c8ad315a4340496981b6114a48fce571571114e6698452922b15445e38014810f247c04347e5922a2c621e6c9a70fca0f324b1c235028525865a38599167125767938db3041e3d9a063cdcd018d256e58083d48cef19dc1ea4953922a16744c14815940a16744b14229845220547ee4935940212d44f747cda3161f3243dc9750b3a292a43bc87b05d221da40ac225023a20520a1d0271252050a17ec2c905fa24a6164818b204d1f163e289ce924b11342ec8e6c922b16744da49119cd60daa3fdc91512221fea48cc4b1097224a248acf911b060e047ca4911871a0dcc6c2490989da440c2c949079332358247ecebd07b5239e07e811091370f0c6c8425b912612d412d48939592345c56045218a461484782487b94060b8c52248758c6a45e21afc33706be351a3d4c63d0f511ffe31f865c8ff7362c1bb8f9a8fe30f0c5e547db863e218a3e2c59d167119e62ba86788d470f0c5c6467990f21a8a2c1c7c50cf20e5c1c583911b2d0dfe4d287db06fe160a3f2c38906fa3d323e2c6790f8a0e341c28dac8f8b36741c98fb88cf319e43e28387071236c23e2cda9071e3f423afced91e16082c6c7475d8e4244143df473190ea2d2c4a98a11179a2c3a26fc4df15111c7633488fc8daf1ffc2c746818e4214dc3df46799f7a3ed41ca8d988c27184c4738d41041e3b32309cef118223ada1e6cd6706e235a20cec19d0799048609083228b071f6c798445b8bc6176422d45059322141224ac7c5092a34646bc457b8b4e2502282cd7f1f160df47c244ff8ace202a26fcd25151d125644987f08927103c57a448980ce0f5a235c32b064a447417f44539a2608ac2d38a8b1d3201040008c7d0106024c05c844b206d10e60d7855e885f349c55084b31249106e51b8e4505450ece1158d13215a03a4078886681f7005468f4009876600242fc801501f62fb477d81d901b6344c69443e9921203844c640fb801203ec1f483b30bf2005420d860f0f221e3c83686ed12c217e400a8efb01b62fb40ec85a703561d7416b816d0d6604d420ec8670a35106e4b985f9002a183c20ccf1b0f210fa61f4800901f617e400a860f0f2241b43c786ed12c230ec4b943e9801203ec1d985f9002a183c77d80db0f2241b415081d9003630ec4d989091bfe344c4c6428180ca018489b40fb850200242fc8015076603ec6948efa81f717e400a870f08be03ea1d9c00907662cca1a4c5f906910ece2fc80150693183c3c8906d04390b9e2e38444850317e400a82810c1e1e443cd906d0e122a4a140c00914a9076e6898c7d03d200020dec4e30b5e2e4a04cc41d0131055643d919909622be204cccdf09be309c14081bc810f2be4259893c8013026422f80090bf20054307879120da2fb415181d9010e3a1c0aa80c7155a11c449041558bf2183c3c7845f1d0e169c3cb876b0c6e422428d84d90cfa10bc54d8abd08a63792043c5f9010e0054307879120da0a8c06d8bed03b2026422f80090f361c2431b860b1d0e2a4c0aa8349018e10e42388f6d16ad055622f8e871876261a063ca9b08d629a204cc0990012031c2fc8087002a183c3c8906d02aa076c5f181f99876242a0edc0150bf2183c3c8906d1e19055e24490891be6101433b415597da07640aa8be302ae07562728c5e82af24b46f8894c82ab17e4307878f0dda1e4483681d5159102660aa81ab018e021c00a809902ae12c42fc860f0f2241b43cd870915260a5c2fc860f0f2241b415180db0f361c24549878f0dda1cc45e181d585d21a020abc5f9002a183c3c8906d0546036c3cd87091526435c39686371882055c2cd82d70e6207e44d440998c1605542fc8087002a183c3c8906d0546036c3cd8709152606ac06386130bf2183c3c8906d187602620aac1d5018e00242fc8087002a055449a86371882166c584890a82ab2fb42fc860f0f2241b415181d90f1e1bb430582b30d020b8c48880c50c820a8c06d85f90bda42246fb8c5f03f6178c2eb82af02aa03dc0cb90c90221075606385f9010e0054307879b0e121e448368a93003624d40abc5f9002a183c3c886f70c6e31042cd8d9513ee258c20781d50af60fa204cc09912b9031e00485f9002a183c3c8906d17da3ce415140998bf2183c3c8906d0f1e1bb43af4009802a026406385f90c1e1e44836860b00120a8c4a280db01ba0d240ab8aad1e75055e2fc860f0f2218dc44d8a4e81bb2a543fd40c78132021c24a84ff097a005430580c701ba191c71a40dd8c6e005425e8fc9018f17e4307879120da0a8c5f680390f1e1bb4416879b0e121dc437b86370b3213742828cdf0836384c0ed86d718820fa406e84b302ae124c20c80c7181e19d417386d50e3a43b42c183b3184d13fe0a58099010e005420d867909fe1d9233cc4950bf2021c00a860f0f2241b415180db0296106c0d580990f361c2431b8c4115262adc25887e50e622c0a309c2d702da131e8538f12892b125404c85f90c6e) (ReplayFast.packedGroup 6 0x13144908667073204542f584d913ce357c5118685097212cc534901714e913662628921151e1f2420dc41b0f7513163338399022a2a0454785eb02ee279c2ff84c514e214945108685119229a420784b10d9229d426c84dd11aa2a22292c48b0b0913161e5823b14450e6608a8a81151e17ac17482ef1442279c3348177098a2a2408a8a81151e0ba451083991302078c2ff89210a5229ec29288eb14d1149626e852501c20a94370867d081e29c2294c11515020e644c081e31446149425b9004898b2a3c1748a2105de279c16986b087330e644908a8f05d2288408a8a8103c20bbc4f3864105a619a429284c50796245c6c98a68898b2a3c174835914410e6654782e914420454540866905de279c2f5817684a30e64534411594e234a4547825113ce0bbc3da8a21022a14a45428567181e28d43298e64822b09444f387b514422a3c1778d2922561b8438182a3135a036c0c8811501ee13123daca8f04a2279c1778d290cd2303c5388a851a4a1a0c5c94529951e17fc22f848514d2103c33186f10d921ed42948bfa84a334a45478d190512350451082e91a9a181c8a5845f090a122c5388a6904a229ea6a6c2891a8228845428811151d35066948a8f0cd20b4c1918c0f05c22a1469ec1fb0de1346669485eb1a9a19a46078d191a7a137c2d089ec9a3334644c08d291a9a19a46078a8503ba07ec1028eae9a7b29c454781d905421b847f5868e9a3334a46a68669181e35448408d3d1a3216dc2de84e71dd5303e3038c0e9a3334a468c8d411e0535462d48d29106e2a1469e89db0b6e08146ad4d4d951e17fc51082e9221a39fc18281d90b5a1c14836909d0b523a7c41b84de9a8307ec54246f18bfe0aac37887849a7b16b474f84de9a5334a45428a8f05622884408c8110d061eec3e44d298ace146444a85a920f6349e27285670c0e42048524b7783f630ec1458b769a4b0bbc6ec467f851619fa691c01517d934662d488948cff0774280c5010cfe30ea68bc6970531343e5f58a4a88371c2437586ff083534360f481e700510b463ef82d0858334341608da504223542160c21b058134367ad8d6904263bba0fec1fd1ead26764ce8d0d0436084c7764d0d9aca08446a6469386e21a4c38690b3065e1eb41a5851f1bb9342e32983dc92df07840ee896e9a133d1c783820f1b152f8632a86530526434433982728a2f159c28b498983ba26225d0c01517410dfe2c18be106fd33ee65b85e516e509860f385a704c2228c0ed4cf3a29e07c25c6d1031719338627390890b4e351c1b087be998b1c8445b83d4978b078c5e248df91be4082658c55709b614c2435c05d10d525b67b181fd9e5e392a00cc01903fa32c4104896d08aa3432658cd3d08aa342a0fec1fd042a083c71e4c33931e0a2c51540199866115472080191a1d0996132829298cb3cdc5194c4b842235ba353c6a71c2130ce4b68ec898230fc42de412f825e153a607c5670c552fae14589be91ef00940408d5311ed2e466e78b91143a00a40f488f09523178c56a84ba8dcb18fc37246ad880a1ab21e6ca9107992f3631e85a11d5113ae0ec89da87570eac2758a9c8757373c4518f9c84b716b41d5825a978709247964b078c6a18e45834ba59ca629520fbc5a703ed252e4a580e115752e4e3dd866296db2cac25a8ac695fb167457e4b6583c23c3a5b0ca43096a28aa1afc6530cb60caa1a0c5a306be0f0c1a04b3387862bea587c2db035203b21ccca71151e0e6449042ad8a4a260415681e31df12c060208b0096131c841ed495b92b60f6a57ec63515f105360a68b6095f3078c8214af193d2151a203c093080e3812562c06500c209c2561c23113fd0b1631e82c4955701fc78042618fe20f0c13083da9547331465c837717152a861e18028945b02042d1800b17ae0f724c8c10f021a1d123bdc40720e90db6276836c826b04d43bd486385b605cc43180e714590d862d183bf13210bfe17f832486bf0d841af4a83949e08e2415c82b0f4929fe1d0880294ef066c85e823700511ace0f682ea86db27a41b640ed81da1aca529c3bf10750db62d1836d0b19293e0138cb08807100c41d43d987b21aa2522c3c51ca9287e7cf852b1e1513c624184f118a9235611488d50dfe16b450f487d85aa08d40b08ceb0fe2018403f87df10be3a5c43e4a3789b643021ecc23710bd025627685a3146e0f146328a53156208cc014809513d210041ec4a41846e050a2b0c561069128fe31e85ab1b8e23642e985cf14610fa61f48aaa947b438c6694a3780fe22ba23bc3c508ee1aaa518c235164e3bac857883a945328a425784b3127d28a657e84b71271289e11a82fc91430ebc45048278536209a50fc7bb1c61284623f9016940741442e08efa932f155c6ae482789ea348a0ffc60303fd0256007809482a30b740a847f189e61fc21ddc9971ee909462fe83ba827717f4413403f807e094204ac095027505a625c8cfa80eb01d40b4487d816e21f203dc5a502c233ac561806100f620ac41d8eeb0bca0c0c09a8cb693f337fc55b482b846a1aac4158b1107ea2b123cac5a5046a2c343ca89e90dad27de2b08b3a93eb15844df48739b7e21ca4f7ca9712bd27766198e5093b3081417549d583ba3b0a4d9c6350c6e2bc24d4c1fd12da34f2075c5e301d6113a4d3c0cf1ded230607088c11f1d)) (q (ReplayFast.packedGroup 6 0x374027894486bf10445e9428d85ba020414686d2869336041078f44866f2ea46c0433582461e2a190c0150bed0b8e19082e3066a06144df433586420d24171432185c607b44fa82b30ac20a4c68789d485c70a4c24b81ed06660acc76142ada1e62c9214fc29506bd096e6aa8c4b1b61095e248844a8453003c14e8cb70105079e1c6811482ab22f41514121a26a2a0a04dc395022901d61d3811480d701ac04d807480d733dc03582410136006c49a409b82aa01ac1208cf70f9a04dc04d893516c2048411486f9207e1f2a0aac4e7013601ac32381dd18761b9c32787cd1562089412b828b16c101d603a809b00d619fc5b0409b8f9a079c67b806b048204dc0aa860b053e194c15683c5121217e412d90890a3a026c306879120da30ec03542ad82aa00542b081e700d6048484482ad117607ba156ccf70f9a01ac120813702aa24d46788f2321b50a7e0aa856119ee1f3431f82db11a204820f3c1e704b705542e1812083cf33c40aa806b03ce2c842ad841921b5079e3e68cf104b6055425a8f0920522a6a0aac15516da33dc3e6863f0bda0b6c33486a082ab048467b87cd05b618fc0aa8c6316d9055603587cd048233dc09b85a3126a01d403582270f9a078c0aa8c430dce04743b78c27075e12aa0aac7cb00d501d656084b5164901ae3b08cf700d6079c04088ae80d701ac67b876100ea0a7c539856102a9079e14f81e70ac22db20f3c06b19ee1d8403a829f03ce005414f806b19ee1d8403a81e703521b8c3a2429f8ec201ac37287cc851b05c41128e78847f08d43a741e7957212d458d41c185c602ba035c06b0ec106b63138f56826f1ef400d406b8f9a33dc035813701420b7409c8c611dce1a9c52785590fbd06261fb8546826f33dc16e8b61126a04dc25a82bb165904de16e82bb1591048655b84b51631039e303862881b3118c67f404d809a017c19a40d7877e0a343df40a18bda0284068c11f056d028603a80d101ae192c050874505ba3184065870300c602042f680d91a1a354c57d8dc3058e378485b40d981421d1416e8c6101961c0c03180d915fe219c62f40d980160b740508c610e8a032c06b864b0e0601d42f681390aa608fa06bc5d718be035c050874505ba3184065870300c602046868d5315f603646f08fee81b302843a282dd18c2032c0318d0d1b9e185403a8133055a19b206bc07501a322045eb88028143048405080e70e050286090850d11ee0b7409080d10bda1ea403a80a10cd903460908c990bda0b743d4863d010216a426688a9035d028616e808102e2048464c863d0bda1ea427380a101a2036406b85e90c3204da090c121100504de30b8116824301d411581211dce020416e8d0d026e3a3a090c1ab00ea020416e85ed004a373c6a98afb07da06243508121130d0626320897d021208ba090c56d1ac2200a050c0751a1a3b9a03ac1a905ba1b644018afb07da02042d485ed00ea0ac42b68e930cd21ed40904075810210743c6874505ba31840658d0d1aa607a40f381ad0db22bec646880307da14442f685a900ea422453f80a11086062408c811f137102863a282dd18c2032c44087bb0c1217a4163829e80eb328c57d833705ba31843a280cb10060fb42b9851f0f6a22040e087bb1d5216cc0508075064220cc4c8809b12ba3f1c6d78ead1f751eee3208de120f11ed6147811f0b6510763c682dd0b5206a43a28c6101962c3c20e46d98db21e360338afa835b0b740d6874518c2032c381c9db19322ccc68641ad835a068457d889d10051b660d48b908d632ab437087430dea306c4b582be825708c411b81a2815f02bc06d82a30dc241b437a870502560ae2057c08105ba1d140b88191015d0aee17280810d621c1483686f70546385c15d46b1935a439c0c8828918c2002c08e878c8d47100440146858b4a2c9c11a85e50dad1a06375821c8cfb17fc1778e3885cf1ccc173464d8bda2f32318c2250d0212822eac8ab0ac2238a2c2cf1f1eba083c6d445298a72444200cc0190c25137e02e8bc089b306b404f433383c20cca1ccd11d195d0cce0ee89c0818b182c06241778c0e452a08ac115151a0ccc06381771242232426c43338732154408a8a8d192a005419985b889b30e6453d81150aa22a3464a80150b7207647c18d3887332a3c08a8a8d192a045454690db0f2241b41cc83cb83b20a821ccc115151a436c3c78feb215a139427384df16b90ab6094880282ef0ab408a8a8d002a05dc53484b9079505de08a8a8d002a05dc540814b08a6036c1cc44c5970a0a8a1ccc399022a2a3450184b3096e29d45088a7a873305dc540814b022a2a3443082ad1eda00541cc845318fa036c548844908be29240ec80c48797031c4604399822a2a343238a6901c2031c7d742ad82ee2a042738115151a42b454e81d90aa22fb2128c4e715aa0b5411a86a30fbe28c45134177822a15845464115951e0e642628a7b14e2198c3d982511242045454085eb055a288433489850db205dc53483cb13ce12d488c42ad951e0e6453886630f761c243d9906d04a2248408a8a810f962a4c4c042518296131453d839904a2131453d84b7151e17fc1568da714410ab62428a8f0732045454086692026193457785d5150a154426d8685055a165c16c8940898b04542628a2109160ac432685710c6113162458a8f0bfe) (ReplayFast.packedGroup 6 0xef40d3418781020b7402d8059108a08ec0c38dcb11fe0b94414437186e2045221fc51711c108ee02d805d0272059e42288ff1052333c172889f0dfe2e4a002c5eb0cce059c11d8005056d100e6f18e0b0a56380a15ecde10d69001602f805900ba19040028081173a100c5d641678cce017c02c805d02ce00148668b9d18ce431c1e784d482cf0364285848b02ce1a54730425981ce343a0b3c66700b2017416b88c9057a10fc40b88131036118c0b3860701ce18a440f8551068a096215ec05b00ba1fbc3f987ed0c0a0af4404416785ae204c40d805b00b2238448883531c02059c744443f80b601740ee8c4281b3036428e88f8880739f43dd43239dd6169411a840281b3231437288f90d2a0364064848510de1234429888b056219a42f5805900ba22e439e86fd0f721c64331881d05c20b4c6e9832302161f440708a6b1c45036606484850d2a123415886690bd6016c02c86f90e961b0437f871901b210fc434884b1ba61f3a21fc2b10cd2032424684850df21d2c37f871901b20b4c86b875300d6117c02d843f110e27743db443f882e0ac433480c9091a121437c874b0dfe1c6406c82d30d821d1c39d872f00d6117c02d8059109610fc47090690f8e21944468824887f17ac44a8115087e341c3ea40d98df21d1c39d872f102e206c4098411087e036440f8c0f11c11be602d805f18363f6c43446e591f21b9434a88c08dcb1b9441487190df240fc1ac87ff98762012372c7ff00b6017446287e1105223b425b8c4f0b361b9440247ff8cd217ac16d86950ffd25f6355898b19f525de30582e280fb168c1ea83dd00fa259204bc06500ce025c6e248fd810223f44014971817e16ac47e496ba20209d233ecb1b160a2cf433e8a0692cb019c550496384163b6a4a7cac3003524d64b080a122b1248e5de8bbf0cb922ce2ff860515ed032615880c890e7071477448579b563c841078f5e8b07160c08a47c190760b2a1bfc37f02291c763908b8107ad1b260ee81e1137d17c643987ca8a0b012c42b40c98a0a03221f0c46302290c962ec844884bb0b64191825d1d71032638e851d16421c740648ae908ce3e32064c66920161c7406485f10ada2d1431685d70bb6176453883e105c20bbc19289e487c322cc2248a64864b0b4c75c8323064a02ec14a83e118bd17c62f8824103da077476a45f18a3a0324334900b0aa218b42f885d70e3a1b240f0854d054e1ecc37386e10ec61bd473487c1164626c458f892314020bbc15c82251b720142491ceeb0b7a2c323e0c6c90cd2402c2a881e101920a9c37387631cd21ba4399854d0f6618b42ed85d90e3a1f043bf8923138e2d0455f82d91476113480b894f126a2c2c4b187b11419248e36481e10cd2402c2a880c90a9a1ecc15386e70ec639a43e086631c4e0b8449181ed1da9248e334900b0aa20784734862d0e3a2cfc2ed8b2714151f06334862d0bb61c74575899b15ce1e1417082ef164e27ca364c71d165d15565758abf129e2a1c20784b908c639c2221c94f01c22afa064c0c90a0a1c7469f871d0a0a110c55e451d836a1b22282c71d08cb07ec1028efe888719a431685d90f81032616d8825035203221cac505022905262aa8114818f248c0a480c686431c3c464844a8367166457040fb8366102442840c781f6119456080c701f61194221851d0b320c82063c0fb08ca110c063851d156a259419040fb818e03ec2b08ade81f7002406383951366147407d43958b320e524b2c5991b75031e00a80c70bf24224307878f1fd625945768af521de2ba24b2c46515922b048778abc9247248c7f2444b9c6e114c2d380f1202e112a491c56108be00547318bed01b60764743914312330454239896a8a3b24644b288c90a3924664b880c68a3b15844bb896512fa2464491851d1255248e48c84b30a3a2b3a48cc919124525f64bb896508ca25f42598aa509661474581497d924e14744a3497788be25c480b80c692e32594027800892cb2594514845f202e01aa4b5d13b0229259622f915500d5257614589b4841328d41748e8104121bc249acb0b082e2baa490cdcf149d24363f8898b10bd1e8e3d182a2829b0534728490985ba0b1247bc4b911e70384173c1e1054e33bc17386e88ff722143fd8a7085f70bec0b640d78b42035a3ddc63f0f7521ae025886a91ab16745e2413585ae04d2468c4b117b10336066845c8a2f139428b48c18c8240920edc22b03b50eae11583aa8b6b16d452b473192c21cc245ecaa712e122ee25c88f2915322a455648af854622a66cf86e08d93199c83f44fd8d921ecc27e8b28904b0ac4412489d85263d02148c1230522333a1afd0d706bd218616a8a26904b19a489447cd85de1eda356c40508f61ab468590ab09a11ed60ee882518751e9e6b186271ae11e366938e2e8ec32d341728a588e9f125408a4703889211442f384231482228a371c4dd0f4d039e2b380e68db320cc840826c89d313a428d46b182461ac2350ce9b1ae519fe4b289d305ca25da33dc1e103ba270a0c9c193135e06544b7464f8cba174c16446198972230230bc2d504ea3a9c03f8231005118264f4835c81d72a7411580ea8bef129448643578c020d5c62d45c38bda3a2a2a9c04f0229147622985a708fe03c471b870f08973a640418eab12b5107663e8a910cf50fde0fd8efe872b))) (q (q (ReplayFast.packedGroup 6 0x13c002405f8bd628542a387b116250016002828d0bda17ac1db86c700be07b41998c3080bf17ac2e785d3051e1e5450c8a150bd622cc2f78ac700d61744652817f17e613e4767805e8d8f00142f585ed16710ede00283b706020dbc2f685eb0bde1c645718ab919362e2c65c830f063600cc6568c1902f602143634719800a19642f585ef15e63b3c56381e11936336461a8169063604345f38c04876f17ac5954005800a17b4051c56116310016180836f076e001464d830f063632b460c817b1716028c65c40058bda27dc2f785f90bda15844a286110f321d5c0359035098600d489780b1050e05ec4698004876f15842f785ed13f10a36146801519b90a361db8719009e0a3238cc5ed0bd60d8c38c428d8e520a322a3c5eb12ad0a362f685eb0bde2b1c39e8295013e01ac4b085cf0b96174c32c85bb2142151c8408833125228546fe826b01b6255c2f590a10bde01ac2f689610c921bfc146473d8bda17ac38c4729817e02dc32b83dc876f195c39480bf076d1ca611690d1013d1c664418718825f173c2e58889025d1c662f585b71aae338a385c5ed03da30bc628820b17050f6632083d88e0f2fb479c8e6281d715cc07542bb85ba0aea37ecdff01c23e1c58b45158b42139c30585730a291bee4a286b48d8301ac2b089450d811be60328067179511d614d84748dcb03b412d428588e20a12362c98f133e2fa448546c18c1638d235ec8d11fb22a6a35dc40f15c1162e36d86431d191486288858a855b0ab42378d9487d314840ee83e88afb18e42be46b980d600543b28d1e8d6b251c30c8ab68d5301ac68f45218b362692001c02f15d2148400146a7834a40b2352c2d51332230c35343b38766123a2aacc3b0e0e43a2221c4430aa914862908a1e8d3f188c3128db087b30b5c730425b85ae0f620f7c1ef04b51a561c081148ceb108c34f4495892a23a22e1c11f0b8518c608f8ea88b8340142e090ba8b1717b44d3428588e62aba002c0050509141600285048a2f00144bc450b800a1a92281c0051031022e002808a89fb001438544a3800a19d2250cb89140112560868494893f12cc37a8743024618c415f44778ade093c2b844698dfe240a09dc2ef0bfe103c331846109fa04ea21fc3c319c1100e2b68a9d0bae18ba1f9c48501910efe6078653106d0de655680e11ad506b60d68f5a86e73bfc3138f1c86c324545f6432381c2398a162c56116050af604987d88523253c354425581c21e8a127c48d0191092e3d38d6e849309141278ebe847708ec124824f18b908ee60f8245184107be0f7820f04363c920f7c9731ec9061e1bc811482cf0dcc08a415b80ca1cfc42c415991d20e9408a413796322b844df846903dd04c62ff88ca81b308d4276860906461b1202fc63b1756092c7fd86e10a060a8202ec0db0519016e2768ab080b3168c1df83610b19015e06d81da800b001402c800500ae17e448a860e80af015c00280598ac2235a02bc79120da1aec3ff805b00b20a8415181d901b6028468987e1109621fa021c2510b6d001606c884500860014402404380b2017414581dd04a90016021800500b6017c02c805711721fa409882bd110d04c60ac8057119a00143f48043117212cc02d805f00b2229c20b84a10e961b040ad80db13c5015e0ac88c500ae23e4098816700b6017c02c805d026e12cc11d83f3030e333c14886fd081a1afc0ad80db1b4221fa0c3c8f90cce17ac0c382c487e704dc02d805f00b20af660d874b0d82212a11dc05b00be2554251418785aa206a098c8f90cce059c021805f00ba061c3bc87770dfe1d2411d8131057a12cc76e42bd808623e42f580d900b6017441c8ccf1abe2072098c5a911f2199c0c387790dfe17ac06c8c71026108ee02d805f115a128c44c4187991e23b447c805f00ba300447081838c0e159c3f1415982ce016c02f805702b21ae43a1849f026f22c4021c8ff01b2211402d805d026e059c0ac86b90dea333c02184771051059e00287e0826f010c2d288f90bd6001406c805b00b204dc3e1883d0cce31c440687190dfa1afc4258a45106904de02184771052016c02e8ccf0dfa1afc47c800500b601643f088c5109621fc80a80db1d09010e02188ec8263016c02e8829199e2112021c13100861c6441441318086017c02e86fb0ede337c60088e11052235c47c805b00ba16a441b81d91885015e06c88448087036442288f9023e0b542d58e6100ae10a4213804280af23e408f82d50b5639847a984a70782010e47c800500ae017c02e87e1118a23b456e84b70d7a223c3b788d71802343421f400591f203640028845008604c446691810fed04c602188450262059c3fa813711dd059e47f82e900b6017c24f90d90f0904de17488b8826304c402181368263016c02e81668087020411d804300b2020402e8dec8087142c0c3808100b22b2c021860711c20fcc10384028087142c0c385eb008604c485b8279057a18f42c541318102016c02c8dd08087142c0c38acb0102016c02c8de11ba20b740cd8ec10102015c0c1813102e600a40218a2c8a17142c099819f18f1142e04082dd0a1631e40b8805b00b204246e4450b8102061c40180570d46190411d85eb1a0e01644b888810f4a0b1c7478dc30c0e185410387288477017c02c8e06830f020402b8187027233b416e813902de) (ReplayFast.packedGroup 6 0x7b4120866f000a17ac29b8c8707ca015434386d110d643b40ba82ed01fa31bc1598bd1062205e4601402b800e00142f6805b03da43f4120802b18f62d9c5cf803718e500ae02d85ed03da090487e800d000e00ac1078c4d1732311401bc38904fd00ae003805b21fa071c5fe802b0bda07b41208031001a17ac5be8b5f16a22dc4037803717161a6434985750e022dd41b78ad70a6e2e3a02dc00d007b00f402d816916b5016e10a806c807b00145b3803d184100c600680050bda17ac2b7888317160184642400d800a17b42f5800d0ade220c1038b8b190a02dc00285ed0cb2195c0e28088801b17b402f81ed001a1b245ad400d8bda01d402f81ed0062003428f800700ca14e4054805b197502a6002800718d2147c0548215187102a61f2821518563ac461440758062003429e8b8b042a02b461a406597fe01d202fc0050cb2195c36c405b800a31a466a8ead196500c600280070a3e00345b38c850a7a31d463d810b18e5003600285ed0cb2195c0548005006200345b34031843600142f686590cae085c0548b5a801b08646104007801a001c5c1800518fe086c0184007800e17ac2f784051d9d001e0038030801b00c42f685eb10f2003400286590cae0e6c02d805f106609b202fc39b00b620cc02f83f10b5a117c0068657175e03cc1e7806481e700c42f686590b9a194432b80f31c86265407b82e10c9d03de2f689950ac20bbc4af40f38bd6273a032c00504762e7c5ca82431735017e1cd80310aa217b42e785cb0bd61514441405b806215442f685cf0b9617ac02f403d841630f2018c031007a2e2c1d08c2c807b00c4002803d00b60e84097405b807a30b4002812e807b00c400685ed0bd603cc61a4031807a147c006800500b601941b780f718422d6c61a8c2b006230a419781530d0e1c441ad83eb187214e40b4c20f1839054e0028937184103de07b8b86825f085464240f7800a0854640406580b600342f685eb022a019407b857519b103de08a8f29022a00141c0821518e901965ad8c2b070230ba02dc00d00b617b42f5839d0ae9016e5c58c3519b20194202805a80cb019408a403d801a001407b85ed0bd615ba018c03116e200f45ad40f79716321405bc2151869003600285ed0cb2195c054800c80df001405b400d801a001403780b7842608445b3406f800a30f410d8b5e80c3083c62b400d80c200341ce8cdc801b2e1c006806e815b00142f686590cae02a60e288330113386c0f6406f80de02248888c56811300141078c8480df173c2e590810a95003603083a1001a01bc07b880719ae21045e4406f8bda19bc0f680050bde01ba006c5ed03da19bc00285ef001a01be603845d038e2202006c5ed03da001432c8657001a2eec10786d9177100360068061074201bc5ee8bd5101e236a037c5ed0cde040c00286590ca217ac159818d064d018608a8c2d00c217b41f78a4f2041003664480050bda17ac6368b6b001a326c2ba856f073a147c645806f041e3bfa037c00518da02ac2948ead19390036002821b18d900160028c2d001a3372032c397071a32e2018c033006230a2030caa300c201bc5ba406186ea0e0c5b8400d800a001e2f685eb10f10016002800d00ca007c030882122410016002800703ea15442e78657106606fc2c7808901520a242f585ef15e62b1c5a381e10c0a103c31b84dd043e1b3c36540a98bd617b459c80898cae173c0028007037e20cc2c7908102a615442f68561009e02243b286d302fd022600280070bde17e432b85cf037e20cc2c780c702a6013c03585ed0ac22cdc6204007800e054c00285ed08ed001e64b8153009e054c1878005016e17ac2f78007073a14dc1cf8ecf170632d46658ca9008e02b43c086890369001e0028089223a09040ba8153061e147c05b836f051a001c1d08b83196a304c65f827f01523ac45d883e7079e331a003c36f074a041c0038c4d194e0aa45ed4007800e2d646058c0d021702b404740078092001c5ea8c4705523282003c0b107c6042c0038c451d622d7a085cb6f1d62327a003c3e301620a0c282850b0d0e1c5c3d6835b000e2dc2044c153000a02dc2a885ed051a04bc08585f90ac218343c8872d0112210c09b40898ac217bc2e785cb0a9e147c2f685d107be0fd42538319182a2e1c6608b15157602a4758808882170a34085812f82a600141cf836310861c2a085c10b18a6082c5c3410b8b9e172c2a7828d025e17bc0a9830f0cb219442f5865715e62b1c0b483a507aa255c08583f50e250a362f585ef1d9d09764a2891e836b304c6658cdb02f6145a0bfc5ed0bde1bea0a9c5eb0566325a05bd0c906362dac0d4831506360dbc2f685d30cb219442f78657016e309461f81ed0cde097422e8ba30482115c491879d02a62fba05bc1b50636001402d8c93073e0e846448c8b19220f8c056820b1d62277c77f405b8bda17ac2f7882303c225145714005800a02dc02d405f8a96220a02dc29519ba173c147828d000a17b42e585d30bd6220c2a58795210220cc02d85eb0bde2b1c0bf86d30a8e038402f428f99ba00142f685eb1106399c14783f1074d0a3e00285eb0bda220c2dd8e66851b0a34002828f009e0a62147c5ed0ac22c642f785f90bda15844a2806b074e0fe481a428d800a02de05f83a6800b0014868822d013e02dc32b88bc800b)) (q (ReplayFast.packedGroup 6 0xebc2418449081a036c01e833319ce126a05bd145228603c4063895b075e00fc24184490bc6103406d8037176a00f405b90ad15e607644ab82a70dc21d0c24f8fdb1401031e55384f118fa120c224840d2286036c01b9145007e2ed406f80f3018e2f3a079c03d0c7222cc49d873112c2332433e40df806e2ed463e9143090611242f1840d01b645141198ec1179616b41d7803d01be22cc49d849b0e921ee432f8b4c81bf00f42b0808701bb126c65e8746806f451423d8f3d080a037406f8c7d006d037e01f840508f6451425e842d06de126417c82b30baa3dbc7b48f71006211e43a0868b0f0235ca01fd145176a037c23d8f3d006e370478085b1084a00fa06fcbb5007a18e406f85970b4e168c07980f78ac2031c00a808710e103ce5da893b1166037c2d185a70cb6165c01e86390906450c07884491c6e10343c387a10e9a2ce43a48feb093a04743ad82e120ae2bdc5a584dd1551037e5da803d0c722a9c06f893b01e6120c8a180f109e211242d8840d12b60ebc24d87490f8a1e1a079cbb5154e03dc16984830e0603ca07bc00501be03dc3368c7081ef0acc24b889c81bf001406f89ed001200c484489db122a1df40ec879120da3f0415340df8bf215845538bb5007a18e406f80c7002a18343c980f3010e450c27885b10eca1d32079c483016d037e32a8aa7006613c206ece3701d2228c01f848881a3120c33b40c599320982061c05309f617e4307879120da022c0ec87eb01160764228845f1a7102de387844a81672c241f79162815b045481b8721092902a643b84a0814b15a43ae40a39b2a1d62026d17d0c1a1e5c3b587910ee2382430c8951129a25643ee8bed1cc6138c0ff85af0a5e356401c80df086614b437981bb082610442518871009a1b542cd90ed0b0d022e06280538ac200b60168a4b005a25dc016803100a6022c8998b3a8117107c48c4053805a0454018808b14562934238805311c644ba029c4711fc21e4452686350012014c3de803d096221ec3ac408b92ee00242d282dd0116238c54a8fe10f221e3c3cd906d0dee3fac38482a1060a0764144826d044a0ae43e48a0881172a547f087910f1e3fac02987c91575014e004823f007a12c41af402d805a014c50880a280a7158406e85f90ac2014c308879120da012e55b8aad128d00b608a8561005a014c05288e50be60a14025803d1c321844426912f07f60ff43c8878f0f320bc4179872d21ae1bb43ab882d01161adc0618ab6814b00140298561005a10bc58385f901ba2f3c4a590cb0c22165c3c8878f19f241b47f58deb13d500b6475856100a600b448c85610bf2021c583803d179e432c30887e50f221e6486b8757128e0534570405380a623ac051c561005a04da029c02d0c16045443c85750cf200142b080a321b61e3c39b8feb0f221bdc2f9863503520b6c5f68e631312036c06f847102da05cc08e80770f16014c3358ea90f52165c14f83d307a22e846ea819d087a041c1a68fb31b3a3ee472c8ea50dbe415c62d8179050e42fa029c98921b61e4486b872d0c6a1aa435c89af102a014c3de803c814719ec5f6404b8ac224f45f18aae805b158459d81150146012c01680a5015200f408a847319061e448368a3c815311cc64187990eae1e3c7f5879121ae41b42f98635048215847288e1916ba415c05883fb050e05ec4a388d318920a8c27e814d0366167a051c04b014502962b085650df500b60258561022a00b458e8fe30f2241b40d490e30e8900b600281150096052c12083010c1616ac04081a919460a1443c85750cf200b418e8991110220cc4de402d9afe37e474e802d0f5e0292025c04b011f001433580d0809719ac16c8561011e005405485f91df6036c025894a8153001404780150cd60b642b080a90b5601547fa8983007a436c731879120da1bdc19a80db14f227aa054c0150ac2436c3c78feb0cd601546f5890e811f00142e2408992d600a2036cf85042635da01ec08900da00f4292808f00da00f433482db03520ac441282fb10c611ac0b18c78811f001401e806d0cd2341a044ca3904122c5203ac6351f0101b6589856116262c0c036806f93b607641b0406d96262c5400a90db0f2241b45818297014200f2032c2d703423852030c1fb02a9017e1a2811480b725ec7438a9f1a2500f658a803d041228e202ac0051abd012e7fa8a78807b00f402582c51625012e01e8b13127224543838323154900f6064848b007a012c56980851271012e1f98aa4807b0fcc035824f022a24cc5578379159900de3568f3c806713d40118237053611d45588f14806300c42b08a4a8063158459d82e90ac200c4019816b1b4e44bc0c88b190c1621e422f840509a100ce2b0894680630ba486e402b870a0452006cab7000f03844a34005805600c428f800d000e17b42e785eb0bde195c01e81d9000a00cc5a78b5f16d62d8c025806f171615d45b8803716ea14dc1cf858f1706031c5638961087610dc821403796fa02cc1a683e30f5a0e948598107021e09dc5aa817916b100ce2f685eb0436083c6268c570aea0dbc62b851f188a1e04343868d0e221c043d68c470a6e2b5c62c40058056195c00286590bda003401e81ed1c3606e401880070bd631ec5b38c5d187a31b4634806f190a15d4639851f000a00cc01b808f18e900de1b7827d0bda) (ReplayFast.packedGroup 6 0x108401e4015831e0a9a002c005006a00c401680150ac2182c4418b3b0426281201ac005002a15845978035083217d201ac005006200542b089c313de26ea002c06f000900c60168005006200d44ed804b0a1a093c32685a105ae10146618bf921fa2432025c005006200d4305802d1932139c2d08173087e01643bd866d10762c3c12d4035802a00d40258293224208f42de802d05ae00140b9819b062e0c7c372404b802a0814305856f0d6600d60028235005a052c00a860b110615bc3be87970d9e00d403d888103b208d412085770512098c10f82230d0a0c3c0388f34806b182c00a88830ac21df43c78feb0ade081415987f903fd00c602980150a2a0012016c00500de00b401880050c7a071406186c0805b00542b0860b005a012c01a855b067a250c5598031009e1bf201ac04d03ba012c01681ed002a1584305856f05c6251c01a8ab70d6a30dc0278953122d0136362804b805a00dc01ac1ed011500b648a8185000a139c00a860b13b62714485802d03b217d40df8d02805b00dc2b98a9c802b00542b0804b002a158401680350c16013c171404b826e00d600a8561005a0014305830b00960b541ae82350b5a00dc0268a3f215e097406c803511c90136002804b05aa005431e887d144e19bc2f385db02420544018404b8096001431e81c5002a158401680370c1609747f0878f1fd62cec83882ef1409012e02580150ac20014016863d0c1600c4085866d05ba02042da830b0b4a2aac0d7889b046e1d1463c829901960222025c005061600542b080950059005684480050b42005408a856517661e4483683ca800b030c0024009914a249a002c04b001200142d4801503b2348a00ace7b011500160258009000a422404581d900d6005411f85c0801300140358015009a284c02d80091a96347a004c00500960054004405b809a0014025801500b60026050800880b700543be87970f1e1dac37680a31392016c69289d08147284c8be806b002a028c5078b57152e4572051c06b0b36347a02dc1bd12cd0136025805b0142005400280098efa1e448368009002a013423781f680b7001400a877d0f2241b400d806b002a016c3ac82ad07d208fa02dd06d0c6a07e2004c0150efa1e5c3b58893158239d455e4005800a030c02d800922ba028c071879120da1d640fcc63718762732071c0151765028e00a80a30f222eca051c64522ba256444b8ac880b70024002801521b61e4483686350096038c61d805b1bf6028c070890a81c70014004801521b61e44836804b03f200f407184b918760a8c4b4898e83f3191c00a90db0f2241b4258857d03f1002602585c3001107e602d8926800b012c2d380050011038e025863f002a436c3c8906d0b4e00240bc81f8809709840718561005a005486d87910ac241b401b804a8427436c3c881458dee41b402e40e38012158401680e3036219ac0a240e38ac200b459b80e3006e1ae2071c561002a098486d878f1fd6084c01e8bdf140a038c170907081c7347407142138ac22c642b0802d002a098486d87910ac2084c01b8ab684c3158459d405b8542076402d40c3806e030a129c5730755093e16b855916d108fe1568d388477036c11cccd30079063e06d818e846f024415e40f387b60f741f68ec501e63a8a000caa70001086609986a2842f0a244b54213895e0d7a0bfc2db02fd0846253803c840f0d3c01e41ff948e1f2459841f7955a24fa0fac63504d20ec443a41d388c6154a0e8cb11046a16942c890af14a5072e20b868f09921ecc08e90d7114233ea0e2c5ab01bd06fe070898e80bb0a8415181d900b903ae01b80ea800b001431841bb800a24220dcc0051b0d06d600288de836700140fb4121800a04820cec0051305063e002898c831b001429d417f800a1ea20bdc00511b905e60028ea882eb001411c4173800a34820b4c0051a0d058e0028dde82a70014186414d800a0cea0a3c0050a85050e00285b2825f0014436410b800a0ada067c005019d03fe00283a281ef00146e940f3800a099a078c0050639037e00288d881bb00140e840d1800a379a063c00503a502de00281ca814f00142664087800a197201fc0050bd100de01f80370902231c2ec8d4f0cce29bc129403f806e340401b84810192231c21185e70bb210346a78db7077603c401f86910c5a32ac5538655010e1c0c0538cd112b60f3c068408781b600f417c86391ee622144718dd7117d00fe01b8d4f090236dc46384230bce178c2ec803f0c521eac3298655154e021c3818143014e0b0c0c44087806e120446385d9007e18a43298aa71a9e0eb407f8109019236dc05b403f800a00dc6a780ff021212040648db7118e108c2ef80db0ad6188c2038a29007e2a9c33b894109e2021c63880b785f2051c0c78400810f00dc24080c91a9e0eec0f682df22ae33441028826807f00f431c859720a100de01b9145007e2ed401e84832286036c04385970b4e16ac2d180b7127618e43d086f5018e2be406e8605134103763d08af90b02272a063cb351292281c5cb89c0816f00f431c80f6810f450c06d8037228a00fc5da80b7018e17e404389151df5021e5008561007a021c56c893d02462c742c487b6818f45148a180f1018e256c1d784830892103406d8bb5007a12bc06e40b7816e2ed48a280371276450c07880c712b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3434e830f066200ec1a840a5881e1ce439d90d70eaa31da04fc0a31d9e139c3238597091e2a74052857303161d4426083f902b100a60508c990b2e01bc12780e30052022204bc2951a8d00a62738ad5155a1ac437082950dea164c1128233057e047412e829f043200a2029c17300a5016619186e080170164005801a80f33df41828d7c80eb192c303824d0bbe189c22440738e4202cc1ea406580ca0c0408a8d7880cb0c646bf405180a235d41858f7680a30dc41828d76806b010401a82f505aa04f4166823501b20274112809104fe17942f3800b04920a7c1d78c5f111e001201ac0350bce010402882850421014602a85ab053a179c16a87df0c2e01fc4218273052e0b1c14f40358082022c0288065000a16a416a8641006a1e24039815310863ae414b825f17e101ce16a82750c2e01e409f8219013e0a5c14f40658016092431a80d90b323452028c2d50c82169411a8b2702a609ba020c05100ea08d42d2809700ca058402087f10fbe2182032c051001601d4843887c80a3014434b813900e90146005806500ea014411a82d51e860b340398ceb0f4a033409c80bb098d04e614c87a480e708d47a1829b053a1aac03f896480a308d42d2809705aa21842f2829d0b26014416681f502720244039885b050e1f7a0fac29b0bce33ac88981f080a308d443085e500a23bac2d285930d2e16f413e813921a21e9209cc5a500030f0c000407580ca06140058249024201d4045406580ca04e4037406585aa190412780d900ca19b42bd4139811610b400581f7115e048201ec139007906862cd81f483270a541ea417981b2066c371416f9ed20c347b5413580460a6c0e481c71252216a099cecb02570b1469a40ff92de19ec0c9816a81d729842bf86950451029e50d8d8c80ef18d404540658aee08f202cc0870b420082018c1f709890086320807702f2016408e802100de00c40328c3b19ca383a03bc12100ca46040454021810e002c0108641014e05e402c801b026603ac1b680771cbd029e53688c90cd9021e10b800b010e001403281e314fa00c42ce8059023a0c4c037803703da21e42ba8ee4810f01f43208179042d01f6329800b0b46014a033d07b006900c609c803080b30b5c03381a90abe002c00d8021026a0c0c02c406785ae002c010801b034205bc03383cf00ee0b5c23a827f053a01f2033c2d7001600840d0855f00ce0b5c81c40678016008400d827f0bce1f7c133917a804319040108179012e006a018c03100ce029a018c2d70062021c07f847504ba00f410c8439005103fe00582d70256178c2f285d701fd04ae01e800b05ae179c813902b229a04ac28d8004810f19040bc82d7013a00f42f386608063190416b80870016006c018828f014d00c6005801b04ba0b5c23a82830abe00c401442838cda06860d084d884bb0a0c143829e842f002c17140658096002e032808f0015019616b8217027216ac04081690cda1f6c5628064842f085c0b4825d0cd9085e05181690cda0284002808b023a085c06c84dd194618d403785ff082241148b7425d835231e2032c08100ca04e43fe809f052e029a10bc2350b4a19040408169110219b40a9825c814f04e4156400b8016022a00ac089044602bc090400b8142020416e85ab0c820c7c005870520da0052005c0a102c619b418f8641010216ac09080a7042e44341448c070015085e16e823112d641ac4ff40a781020b7405085ab1dea1d140c880a70612085c679418b8e863fac276813706420ebc2c685ad0d1e022a060c3e1018104a647581290a3a07da094c0db0cd606c416d8d1b011e05b426a818b02510c8e3a1832181463f6c09b431f83c2001218ec6971d2e102a18dc02d08990c661858f8a862f0a541084315856e299a188c29505590c3e1b7834a822b0dec08a430d86ee0452185c37d02290c161c4811486030e0c08a42fb87220452179c55d02290bc62b1811485df0e1c08a42ed871e045216cc38b02290b161c9811485870e5c08a42bd86a6045215bc46702290ace248842a807b12a401e42ad895600f214fc4ad00790a5e1de803c852b0f1401e428f878e00f209ec13d00790a36252803c850f0f2401e4285878200f209fc13f007904e609c803c8507109c01e4219885200f2031c063043109fe16987c084fb0c2c304419d885a067213bc3cd022909b62b3878c8317062c1cc426789e60d02130c6f914ed0976699882a82f717840bd424f993209420cec24900d612c416d819d0079092607184b3007a0974508824e848711fc71f4229845209246f482431bdd09261248bc284bb01bc25c80e284a700dc129424f81c612dc0514245940226bc4bf423f8f560dfa114cebf1bb6091476440cb91ea2802000c2d50066019c03f80290002032c114423d88fe0c82002c005167108de00288b2844700143b04213800a19fa0ffc005168507e6002877283ef00145d341c5800a1f120dec005143106be002849683470014455419b800a42820c7c00522b10616002896082a3001447d4137800a2bca090c00514b1038e002895681b300145a340c3800a26da051c005165502560028a5c811700145a64089800a285203dc005134101c6002892e80df0014563405b800a170c4b04053800a068c8308b38809b001449a404b800a273a01ac5a709d100c63eb803c805b) (ReplayFast.packedGroup 6 0x13602f8446809740843a74049800219a416d80490656447428e816905fd01260008669023e042a022c3f300010106000820501a2178c696403b8076010404d82ef1b3501066d582ed1f6d00ee6da8fbf060a3f4a01ac0dd214900ce44a8000806300043f38c0e805f34446bb8337005b11545744029805200b46c281e71f3500b60b3830d1b1500a67ca8d830d2a3e42010c293005e31947a440159226241c473400b9dfe01b42df8bd700c900167e18fcf0d2a36aa000c00b02a2028c0028015083a0002005c001000a028400a8037097a00140008015045631f40ed8a910892117c1d980c5114602b41fc8049075e0a1454c81368003002c00a8001005a0d940008249000a169c00a80a5031e036431b802d089e036c224847f002a00dc0028595076500060458005002a0004025859b01b2276c0ec84e7006e191c2cb8137006200ec07180290d1e16b42c683af1fb21d1c86b903f0ea60082014c015026e1ecc3dc906d0eae0086153831501b6278c0514001805200840198015026e105c12480050b4e00dc0008d8d035e0a4c13b8b0107b60ebc1344033802a094c0024029811600a4044861f026d00a60008005002a0924014807b042617f475d905703b234ba014c033011100160148087000a00d40a287b30002052c0d1804d015e198c04a40358052021c044403385ca23ba014c005005200cc00a82490116038c01a805b030a08ec6fe40359a9204da019c0290002088a014c0010081002e0008120800b0b8c000c01511d604dc04580010016001401480a3095e0adc53180450f9a064408e8c7901c500a60008005005200cc0618deb1e361eca019c417046e12bc02581a101b2168c0c586e1187500060008088801700dc00a4005800200a4002800b0492005402d818f037a1924375823901b60a940ec8d8d063d002e00a802d06c90016002804f0491001600a800502a2002c02d81848017005401680a103b631f418b8049050a228a002c001002a06f432486eb0016001402b82a2801700040de874d002a00b40f09138800300a400a82d3001600cc000803500a6066c06c800b049201646c68005030a13743a6808b026e105c3ba4059802a066c06c8037001609240ec8135009200140c281791e1e0b6405182ef0f3d012600a80370b56297c22980730cea228a01ac0150052002c01980370002066c1208249056a0ebc3908035065a108c71b8a8b050a036c080804900ba36340ec805880bb0364002818500ce1e8413481e50ece026201ac3af002a00a40058033006e16ac52f800101b20924169864100ba00d414b806f1b1a0014447822510be054c319406f802a002c09a901f097603a42274067802a061489c874c806b005401b85ab14be0364005824904ae00d410381d9027e343443c8f0f000901762d5803700fe0f7407983ed04ea095c0169112800316ac01b864109da08d47758b73215e00040a183dc806701742eb85d90016019c00a82d30052165c0e2818f0d36363401981ea80cf002c124807080bb002c1248641005200540a8808b009618d46048c3b0b2e07140c786e11b1a029c033818b005a05d411c405b852a014a02cc059054d014e01682108053005401b857300520eac00a4029811600a4124863503fe220c2b7800509b6005409b831f16ca3be406c8597006e18f466282bd1dbe3e140789111058100a60ff88830052013e65180148053001426d86c9038a141a00ac06f002a028c014802103ee426409b4029811201bc02780e30c7600a4135404f811218ec00a806b0052192437586ff00ba00540278005011201ac01481f912fd013e0148089002a01ac050863b00b50056027801500de169c0ce813702520a8c3748733081e074c220404f802a01bc0298249026e0014207812905461ba4399804f00be1112029c0050cd604a404782db00a606c40bf804b03f2022406c82270a020cfc2624071811618d402dcc090095005602d8015049200a40fb8dfd00830104044405b8052005403780e300b6036431b804b03ba245a02dc2e3002a038c037802909d601dc48b4015802a008603e8020802b068c00a812111de012a026ca33038201c2014c029000a01bc0e281370116103c0a8859901b218f432386430b2e013414a805b01be0104044809f17ea16440ff822508d2172204fc5ad02620474156405b852a022c09b80a3027602245b985e304210136045863d009a028c09d80890082072c2d681d0809b022c06f8041034600540448d4901c500ee2cb8021011100c642a824719f900a60188029026e013403780a303ee4262018c02901b2166c09b804b009a016c07180410112022c11185fd007619942bc80308077106c09040298c8e165c273802900de04dc20780b10a36022c01d85ad0d1e1ecc86b849b075e0f6c1ea809f171900ee01480b109ce191c2cb858d075e1af403781370076022c2fe87490f72415c3a3872f081e191c066844102ae0f82066c5970252088c044802103ed02c62cb80a4807700a42cb803b014b0a5427385930a36064c1ed9103013f0084580403b9d9e028c0378137081e139c2bb84f70c8e165c04f9089215a07fc30080a506ae11641aa803b205a417439583f90e86126c1d7859321fa0f5a01dc40f01621d4c39690d70efe126c01d83b51c1a0c3a058c4c3098202c41ff87250e46)) (q (ReplayFast.packedGroup 6 0x3fa01ac0450b5600d407881ed008a168c2d58073211a00d40d781a9003e008c008834303ae14f40ac80b901d6072c0144073806a01140d4865b003e008c00883430126009c3ef82c9039a01cc0ce40ff8b760672039c0f1004e007c008807303da03fa022c093004e408402241418fca0912022c27d0122008c0ac80bf017201144b5865505ba0b540a08121005206c409684d3029e0adc108404582b202e405f8045006a03c40d480290336074c0e581df01d607b40d1c9a90c261a540b38d3a81d720cc84080ea833706a42f380f1003e008c00883430126024401381ed01fe066c419820105a227fc32a85f7116a459207fc0930a72209c2dd40dd82ce079c6b440c79ace3d3434a8f50808b00d400f802300220d0c09f827d01260244013811f01ba00fc06380b70fbe408407e80ff018a092406d81a3031e08e402241a38352006412640ff8caa054c03a807181c6065a01ac01f004600441a1813f004e058432580350bce04fc0b086550122194c13c8283034606a40a8801f004600441a18093004e40848528c6b08b60794419807501c6093407f896d00e2086c6a14283803e008c0088343027e024c04880270bee4084852854510662eba13cc5e7027e058432a8653003e008c008834304fa024c048802705064084852854510662ebc10082788507058432a903884fb009c049902104f909fe01582c51b3509f605e8158800b001411cc2391b46061c6d74239858a0c2c7e340459f1238cc084810d04fa3e24719810d04fe38cc7c4810d008a05642c182910a7a08e41438f891c6604342cb806b0526333482842399b2e3c44141820f04723d3a149c06b008a165c0f38b7f20a10a460228583051f169c2b8427f808a160c13f82879f12052c0ac871b08920ce42f3853d029a08b4140c5851f6e079c6d5427f808a056413f828101ce40341ea4281808a0a0409982871f6a3e4c0de917504210a1e09982851f46079c6c44285837a017c0e942819c663e24022871b0b06052c0ac85710a6a033c1408013105e1c72141cd9712c63c42140c0f704ff01147c480a702a6160a04bc2090251011604b8daa804301140104015808a0052005c045001509ee022831c81ff011407f4075808a09ea000c075000109f64248000815301140544277808a264a139c3d9000109be02286a484db1a7c000418383060002125c24b000109ae1df800083e701140f9426988060002133c373000106b60d6800081cf039c0004265808a25f212fc26d00010976022890684b701147ac42598fc60002129c7a70001093602287fa849301145124247808a2f8211dc0451a1d08e60228264845b01141164237808a3192119c04521a105de0bb8000846301145d2422b808a21f2114c04510c1089e0228e46844701145164219808a28ba10bc04505010856022887a8427011474b4211808a21da100c04505f907fe0228998802f005c00041f9877600020fbcefd000107d67d5800083d7011472d412d808a04b20f2cbe50001074e02288e283a3011445f41cb808a233a0e2c04512dd06f602287d2836f011441841b1808a22120d7c045040106a60228696834b121c00041a3808a19820d0cd01000106765fb800083373acc000419389c200020bec04502f9063e0228bd683172d4c000418593f600020bfc045219105e602282de82eb12340004173891600020b0c6290001054e311800082a3199c000414b8c3a00020a2c61b0001050e30a8000827f181c000413d808a246a09dc045145504e60228846826f01144824135808a2472099c04505f104c602281b6825301145254121808a0bda08ac04514a903ce0228a5081e3159c00040e98ad60002071c0450525037e2b6800081b3189c00040cd8c560002064c62f000103163168000818701144ba40b1808a290a057c04514b502b63108000814f189400040a588fa0002051c04513c1027e0228d16812f025c000848d0759025e04b8f21000215ac1024099808a0a4c0f68eca812f0004022856b012e07ec52840978002025c105856b03f644345a24097841e000404b848d075a15ac10a82051d69025e71982891f12025c08683ac812f00042b689fd10ad0256000804504b1023e0228a328117096c14840898002199c73784d6810f168c04b407f965a0adc57a407d8212114203dc2f3168901de1788b3a80e71f7c1188f4280e33b8c6a286951dbd01be02281ed0cf63d64149813300c901b6242800080cf01140f6867b1eb20a4c6114065808a07b433d8f5905263b3202ec0010cce039c3df8c111be9016e1d78fd90529015e5648053808a082451540499866011600082b10002016c02480450a3a01ac02980c908be0fdc5748057212a2aba02dc0530409015e024805b0dd21ccc3bf805680b70a8c024c05b00a6012410283f71299016e070805780a6011410283f71579014e0008049008a36f427f880b0aa2014c28e806b155e24fc58c805f11e5014e00080531016154427f8dbd00ae011425e806b21322b8402cc05f05cd015e0008045097a01ac029880b0aa213fc5648ab715fa0162029c0011016154427f8dbd008a04a4035804900a618d402b8ab710ba01665b2898f06b22b0202bc001008a04a403580c908be03844a381e100be069400440538092011456480e112b1013e7698ed1061a34da024c1a90091) (ReplayFast.packedGroup 6 0x2c00680b1187605443738763001e062c0fc80f30ce204a2007c00b001a30ec37087430162054409a8139011e077403680e3048638dc07d80110106003c0f6871d01d6068a007c243004600440368183047a219c02e80d7010e12cc02d400d80160a2c0ee806d221a2cb401b800d09f601da006cc3b0dce1b3c14581dd221a1ed47eb8b450306019459d81e70be1002e061820913a1001e003802102ea00640098015004205d400c800b0ae200340a28007023e003c0b9891318d603f4069803f0a22065a005c007004205d400c8013001e002a00cc00f004205cc0ba813f004a00642a4854b09da17741ca4019800e0084080813f004a033485381050caa05b40ba8173003200ea012c021000e05cc0ba802501fa244c03c8f88804b08bc010800f02ea00c400380d301aa19bc0c6804a802b00840ba874e801f001c0be802102e605d40038205027e003c29e822f01a231ac489874e801f081409f8021000e0414080817302ea429c066865502da003c00a803a801f001c0108205027e033432a864b00da05d4011800f004a034c06a8527028e00fc2728035050a00b200cc007004204045c080250029004e1b4836b004a027407e400d845a063c00c4007804205d400340098caa194c419908100e9001e0038013012200c4010806d155e01ac22f8b19009a2b6a003c00d0012004c003809100a220cc038818f110200c48549081004e2e04364804e80e30144010806d00d6117c03880611006038c3648ec305162fac4c7804d046d01c613580a117f21b72028c03100a20184401807080c3200c0f640518042063c117819703da16fc056810a80130084004806d02750026009800d00a200c4004812880a3008404784b508be03c4094804d80be07843534013804205d400380910042004c0b48205015a083400585bf124208b41b34013800e081411780210026042c04080a10b5602b4106800b149e34aa009ceff0266038c05f86a0800f00840368007006208140488007001a047c009811104ba07fc00ccf8906d60142009c02100260da40058145009a033c3a7850f031e0062026c45d0097065c0c7874e803300842df8197028a1482003c09100d6001c006801900ae008422f804b2132013405b404b95d2012c179805915c9012e047806115d100660068007040a3bfc0fd844304120062006c1750041001e0108175000d002602f82f11efd001e0108091001202b400382f103c2003476b80db0222293c12e81ff0095001e035802108be015c0038093016e2cec6d38128801304fc048806b0042117c066855101d200240068057016e426457040b7a12a2b62049c92b213224f2006c06b00b2015a004c13f019a03a40068021012201ac22f805700be038400486810e6902460b98020806b3dfc7bb83011ae900b60b78d7280430084134802d03da02dc01781e11da900be11d8e81025100b605c8021005a00bc04e822d01fa065c2df80df0cdd00be04980c1005e008405c803501760ca42de8eff0d4202440e840c1805e00b4853822f004202e416a82cb0bce176c06980c901fa046c06f8233025e065a017c02d214e084c0d48e290266056c167402d804200d405c802d042616f404f8eff13ae02ec194802e805b00d401685b7036e16b405c8eff016e045c06d8685032e1a840ec81b10a9a1ecc347402d805a024e119817f099500b6016803501260ca401080b9017716fc0cb80df149d024e0168021012602741f7819310060302016c0b91dfe00d40168f8d005f02ec01740c18262132a05dc20f1e8100b605c8035004200b477f8233045a02ec3398f430bb63e3401780c90416037c76a8263018102ee11980bb0995030611682330ce63d0c2ed829b018a091c67481f0805b3bfc05f8e4f01f23dac0168f70817f07ec0e84021806a008205cc0b9106602fc102813f02ee03144398ea6817f08cc11683b88173081409f80c50ca619544f840b7816e00d609f818501d203140a88034816f11945a240919dfe0d2419b852b1c9100d601a802181223e3445b8020806b3e3409f80c50ca600d47c480b30041024601a8f8880e70544269404585d202c201ac03500560b146ba40359ef60c146bd4021804235dc0f38f768043059c34a8d74803f008400f82c5030e3612010cd891f321a547d1401f9b160c2c7cd401b87c20adc55740198276038409e4005818e037400c824a8007001401a8571000a00d4011801f0022219c001828f0a35000e01a8003000a024c013836702b2006c45a8035000a144c0118011038e007c43386d7006a024c013836702b20014289916504fa0084048814b09950086049802704ae004400181c7003e458414681a905a1006e63e8011003e008c43380930122194c32a81510286146c8b281c90b7a4584130801b0bed001601a802706fd000e01a8005012616f42c180bf2106009c1b38091004603f4102800304ee0b0200cc30d035900160498027006a0d9c002804500e602e405f80110046009c04980910242047c01a836704fa03f408c81130296054c06d80ef00d603d40d9810b02ca00641888a13005209340de81cb04ee07f4060828b04610066011809101fa08140138121023e0acc05b8021003206c2077cc7d0af603bc0bc407382a209f420484d6808b15c401ac045006a073c2d1801f004600441a18093004e))) (q (q (ReplayFast.packedGroup 6 0x994013801307ea069a010c00300d6065467a80e1060e0574144801700d21e9200fc0af0456088c00b8959032a43fa009ca4f0b561d1404080ed180e022c04f896a801f000c5648259027e001c57a8b451676103c36d4007800e003c12c85d7109d003e596800f00322bd40428958801f0284003c003000e004c007806b003e039c3298032803f01ec4e88c0903ee4572007c183000e004c007807a8027004c0c18015815e2d145bb89d08027038c12d80071eca01fc007cdcf211208fa003c175001e05cc59685a71b9e00541b4807b000e038c12d8e4d04a63d6c1858f6104f63d2c10282a91de5001e00181751b9e169c00a83690042004c0038a1d0886080c0fd82671c3e3a5415e8219032a24c200cc0031591005e0f982e91001003617880588017000c02b808f010a04d2004c92d129a0af4160400580ae000e002800300aa002a002c00500120004099806d006e00a2002c005001206c4000803704ee0adc03683391f8d002601b806d000600ac00c8005026611242ef85e7001206c415b8daf1f760c141868fcf03723f1a004c00d097d00160048211003e00dc0048211005a001400b402d800a000400581db0ae100260998037005a002400080a500530ce4014402d8012007e052807280132b6c01b8009003e01b4001802b864a058200fc1330022006422485df0bce00360dc802880130024099806d000200dc19c801e801300345008133085a01b401580091d06048c0928127165a198c7d38ea11f4a1ecc83682a1054600e4072883e8013003408e8ad1001100ae00682070636047406d8008801b000c4284009897e032a001c0370006006c00685828007194c005801b02a200340598e370006002420583f10a9208fa013cec10b4a0b5411a8b11013e386a012c5090541008e0fd8023004a00b40a4802709b616bc2fd85ad011e0af4298876d0d0600ac155402d804a136c2fd8635005a0aac3778783006e04ec207808e805b009c2d785ad00570b8408a80c3162207ca013c0250c6a1f2c2ce81e30dce1b8481f87630dda28dc46a9097081a148c0a4902f0e9a10c462a813a804b009c0948027004a09042d785ad022a1efc1d78c3b0dc21d0c005813b11a20a52013c2e911de00962d785ad041204a408a80c30332093c11281f301460ae48238dd880470ba437840079322001a010c10f000d006e0a980068033052c0034013821a001a008c0d9000d003e0838006801b029c00340058212001a000c0070002004c07480d9000a1c7c38d802b0d8500160028001001900160038019001e00140008013032205fc08490a30036015c00380e901b200848ba81590a7a342400880e1025900862d5806b127e2ab407086e90d7e057403483dc801f001c002801302a6003c02a801b802601ac07480f10aa2006c02b890b037e01644df401b800e004c078800101d20364037800700d603c4074815301b2154431a80570d92006c04a805f2039003e003801301d2001400080f102a603642a8819100aa01bc00780230041006e0f680e300360262011c057005e017c2ce815e8043001c06c85510042015c25c81bf00b200ba010c089026d006e09581f48033001c00980d901d200040ac853d02a6042c07180f100c20a0413f8612800b001c00980d900f90006003801301d2054c002800100160064085825c8033001c002810913c50016003801301d2054c09f800507de006402a811f036900660038013221203a407880d90032006c0f686c91d9a079c69a401b800e0064009910901e207b400d8ec703ba26fa00dc007002603c400c81ed2212078476340198092001c00980e902a6036400d8094800b001c084801301d203c40a980d90032001402a813300520a1409681bd01c238b2002c007002603a40a980d90aa2442400280950092006e11b805f07c23eea00cc007002603a405e80f102a603640d5840b02d2084c014824d050a006c7dd4013800e043c00940159b9e097a009c13f02c219540a88013002a05fc0ff801900421e9411a8f170169008609f816102a2004c0048019002a07fc32585bb02f6152413780bd075a053200cc019026604fc0b0817f002600244ce4019800e04fc0b0801502fe0424009812d001200740708057006e249200ac17f00260204003819f027e058408181090caa45a40098653042e09c44198015031213bc003813f02c21954329801304ea05441388833021208940ec8171182e006403180a90042008c0de899c804711840f740218362267200cc007027e05843298013020604248b4815111f9005609f84ed15e1004e0058013075a0fe4009813f02c2054403586550ca606441d48aa71122100400a88330a7e150478b90bd02821d94509905a802b04fc0b08653112207b407182ea802704fc0b081510c96004c6b083f107de01042a44013827e05840a8819101c6004c00c8049002a45d401082ef01363662010c00702c209b41828fbc8033038c0098057002a45d47e8821b1b5100564da85550161004e00980151ec20b0c6b64015858a0bec6b840139ade3d7404d8f6480233414712820f1c39003e0b581c4801b05cc0a884ce800700dc036808d000638fa005c1a100160034007828b03ba1554886819512b1003e036808f027204d40578c3b096e18d4370903f0e9a1d0c2cb82311c7e016c008895a801b) (ReplayFast.packedGroup 5 0x760098129002f007400b881112b1007600a80a10039005e00a801d0006015c070860303f62ab40aa87a30dc2240400b82511692382427184932181007640880131675005600e801f002a04d200fc003004a077400385510026015c07082a70dce1b3c00f823b03f6268a00fc0090006009402b801f03ba038415386e70ed6001c2a885fb004607ec39382210a66171c18688ba804b0054061402187c2023a00ac0070aa2147c4088014803b007400fc0070aa2147c00a401d8046004c0fd8bb70252006c00e802303f62edc0038551003e1c9c2718017022a168407b401f804607ec5db80c2803b008c0fd8bb71bb21bbc8368c3b0185004e00980048037006c003401389b6155c0f080250b16103c209841503f607842ab860309b60d1c21a82a70442153437080470d9a1bbc3b4821f1bb21c541578503132e32c405586af0302070c1f584de801f15c4003400b81d2001a004c0df000f000c00380530016002400f80070c6a08240588259011e04fc20786db01e5002e0038009003e18d4104808f0016103c36d80f3000238ec84c4009802607b407185a70012003c13981830266005c888899c801f000c00981d903da0a843708feb00d6001c31a800f178e0082007c01303b2001c88689ab046d0026004800f002607640038045016225745bd40098006004c698805703da169c071818302ae3314888800901c2007200fc003004e00a402b85ab002624840ec801f026a0a8407086e11fd61bb401980030272004c0f48a1d000e03cc101802303f6349488580a305c20b543ad804316f23882013c01303b2001c0508a350251004e001802700260bc401681a502ea078400f813b0162023c2308ee0805b155c003802b841203ca013c0270a3200a604b8006804f009c00388f11a7a2cba013c027005223c409440298006009c00980070c6a13dc00b821d05e2155c81f80f3034a01ac3a681eb04560852013c2e9000d004e01380170026054402a801301c6096409f89d8804f004c12c813f004e027c4ec402784b204fc102875e8027009c00f8003002601ac00386350252345411382230429009e001806b000e18d42dc801f0042075450e80f30b6e080c0fd80231e5500861188c090185007e10480068027000c003800f155e02c4454893e801f001c104800a800f001c0078bc71c11003e009800f015d004e003864304b204fc59d8e8d1689003e001800700ce18ec31c8ac9165a2cec7048a17043a1ba483686bf0e0a08a401085e7007a2562003c0031592000c007806b000e02bc5968b3b120208740f0885d0dd241b480289d10d7e1c1472e801f0042256416e81c1142e)) (q (ReplayFast.packedGroup 3 0xc0088b3b000a2fac0064005800a0aec502400d96760044364910c8003001c2a8801500be078400b8011000600540078001001a217406d82090e8a274200bc64702bd005600c82090021004e00d81ba800b006c0b140038006001402b801307c22b82009c003128e015c55686e90e66038425c86bb0881001600385510022001402f88f704122562008c1290022001c001801b03c204ec2a880e900be23dc09a846d02be04540dd8214802303cc004c013002e04a400a80a1003a005400b801f0006008c0038011001207ec09d851f004a081412785b700423c9a012c00303f6180c09d813503e6095200fc017015d) (ReplayFast.packedGroup 1 0x40058009000500060028001000e03c4004c00900550016000800701e2000e0048b448003000c000863500ce004c70440018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28136 : (runProg 6 (evenMask 217) (s28136,get4 s28136 0) p28136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h47 h56 h64 h68 h76 h84 h87 h90 h91 h98 h102 h107 h110 h111 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28136 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4240,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5569 u56 56) u120 120),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u102 Z2057 102),Z6292,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3032 57),Z7018,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4580 u56 56) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1145 7),(R (R Z5695 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2282,(R (R Z6522 u47 47) u111 111),Z2282,Z2282⟩,⟨Z3333,(R (R (R Z7359 u28 28) u47 47) u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,Z5824,Z1606,Z1606⟩,⟨Z2576,(R Z6741 u68 68),Z2576,Z2576⟩,⟨Z3613,(R Z7595 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5255 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,(R Z6012 u68 68),Z1827,Z1827⟩,⟨Z2740,(R (R Z6847 u28 28) u68 68),Z2740,Z2740⟩,⟨Z3833,(R Z7749 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4402,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5595 u56 56) u120 120),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u121 Z2115 121),Z6358,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3114,Z7106,Z3114,Z3114⟩⟩,⟨⟨Z334,(R (R (R Z4612 u56 56) u107 107) u120 120),Z334,Z334⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5762,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2320,Z6574,Z2320,Z2320⟩,⟨Z3386,(R (R Z7458 u47 47) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z606,(R (R Z4999 u56 56) u120 120),Z606,Z606⟩,⟨Z1653,(R (R Z5844 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2619,(R Z6780 u68 68),Z2619,Z2619⟩,⟨Z3689,(R (R Z7624 u47 47) u111 111),Z3689,Z3689⟩⟩,⟨⟨Z787,(R Z5283 u107 107),Z787,Z787⟩,⟨Z1861,Z6060,Z1861,Z1861⟩,⟨(R u126 Z2803 126),(R Z6865 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3873,Z7781,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5634,Z1076,Z1076⟩,⟨(R Z2159 u58 58),(R Z6412 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7204,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4660,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1476,(R (R Z5783 u56 56) u120 120),Z1476,Z1476⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6642 u47 47) u111 111),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3458,Z7508,Z3458,Z3458⟩⟩,⟨⟨Z646,Z5040,Z646,Z646⟩,⟨(R Z1706 u98 98),(R Z5865 u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2658,(R Z6802 u68 68),Z2658,Z2658⟩,⟨Z3729,(R (R (R Z7694 u28 28) u47 47) u111 111),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z827 1),Z5301,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1902 102),Z6136,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2938 57),Z6918,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3939 u107 107),Z7823,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4504 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5665,Z1108,Z1108⟩,⟨Z2243,(R Z6456 u28 28),Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z7276,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4699 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1553,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R (R Z6708 u47 47) u111 111),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3563,(R (R Z7561 u47 47) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z680,Z5231,Z680,Z680⟩,⟨Z1794,(R Z5980 u68 68),Z1794,Z1794⟩,⟨(R u20 Z2681 20),(R Z6823 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3778,Z7725,Z3778,Z3778⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z5518 u56 56) u120 120),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1981 7),(R (R Z6224 u47 47) u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6964,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4251 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z971 20),(R Z5576 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z2071 102),Z6316,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z7031 u47 47) u111 111),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4590 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z5702 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u76 Z2286 76),(R (R Z6538 u28 28) u98 98),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3353,Z7379,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z584 76),Z4933,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5829 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),(R Z6746 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3619,(R (R Z7602 u47 47) u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z742 71),Z5271,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R (R (R Z6020 u47 47) u68 68) u111 111),Z1831,Z1831⟩,⟨Z2761,(R Z6851 u68 68),Z2761,Z2761⟩,⟨Z3840,(R (R (R Z7760 u28 28) u47 47) u111 111),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4411 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z5611,Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z6370 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3118,(R Z7145 u98 98),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4620 u107 107) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u27 Z1358 27),(R Z5767 u127 127),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6586,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3417,(R (R Z7483 u47 47) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z620,(R Z5021 u107 107),Z620,Z620⟩,⟨Z1657,(R Z5849 u127 127),Z1657,Z1657⟩,⟨Z2629,(R Z6787 u68 68),Z2629,Z2629⟩,⟨Z3703,(R (R Z7630 u47 47) u111 111),Z3703,Z3703⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5289 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1868 u68 68) u98 98),Z6075,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u126 Z2816 126),(R Z6874 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,Z7796,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4462,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5639,Z1082,Z1082⟩,⟨(R (R Z2183 u98 98) u110 110),Z6424,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7228 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1495,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1495,Z1495⟩,⟨Z2497,(R (R Z6664 u47 47) u111 111),Z2497,Z2497⟩,⟨Z3472,Z7515,Z3472,Z3472⟩⟩,⟨⟨Z651,Z5045,Z651,Z651⟩,⟨(R Z1734 u38 38),(R (R (R Z5870 u56 56) u120 120) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2662,(R Z6807 u68 68),Z2662,Z2662⟩,⟨Z3739,(R (R Z7702 u47 47) u111 111),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5307 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,(R (R Z6158 u47 47) u111 111),Z1914,Z1914⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z6922 u28 28),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩,⟨Z4082,Z7828,Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z247,(R Z4555 u107 107),Z247,Z247⟩,⟨Z1119,(R (R Z5669 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2248,(R (R Z6484 u47 47) u111 111),Z2248,Z2248⟩,⟨(R u126 Z3303 126),Z7295,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4708 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u27 Z1560 27),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2541 121),(R Z6717 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R (R Z7575 u47 47) u111 111),Z3569,Z3569⟩⟩,⟨⟨Z689,Z5237,Z689,Z689⟩,⟨(R Z1815 u107 107),(R Z5988 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2695,(R Z6832 u68 68),Z2695,Z2695⟩,⟨Z3786,(R (R Z7733 u28 28) u98 98),Z3786,Z3786⟩⟩,⟨⟨Z909,(R Z5531 u127 127),Z909,Z909⟩,⟨(R u7 Z1993 7),Z6244,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z6975,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4374,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z977 20),Z5582,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2089 57),Z6332,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7056,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4596 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5753 u107 107),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2295,(R Z6550 u28 28),Z2295,Z2295⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4976 u56 56) u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1638,(R Z5834 u127 127),Z1638,Z1638⟩,⟨Z2590,(R (R Z6754 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3642,(R Z7607 u98 98),Z3642,Z3642⟩⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨Z1835,Z6038,Z1835,Z1835⟩,⟨Z2769,(R Z6855 u68 68),Z2769,Z2769⟩,⟨Z3859,(R Z7769 u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4422,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R Z5618 u107 107),Z1054,Z1054⟩,⟨Z2141,(R (R Z6390 u47 47) u111 111),Z2141,Z2141⟩,⟨Z3123,(R (R Z7155 u47 47) u111 111),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4639 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u76 Z1439 76),Z5772,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2354 62),(R Z6602 u98 98),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z7492,Z3427,Z3427⟩⟩,⟨⟨Z626,(R (R Z5028 u107 107) u127 127),Z626,Z626⟩,⟨(R u1 Z1666 1),(R Z5856 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,(R Z6793 u68 68),Z2637,Z2637⟩,⟨Z3712,(R Z7643 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z800,Z5293,Z800,Z800⟩,⟨Z1888,Z6086,Z1888,Z1888⟩,⟨Z2838,(R Z6879 u68 68),Z2838,Z2838⟩,⟨Z3881,(R Z7801 u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4482,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,(R (R Z5644 u56 56) u120 120),Z1092,Z1092⟩,⟨(R (R Z2188 u98 98) u110 110),Z6434,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u126 Z3200 126),(R Z7251 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4680,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,(R Z5792 u107 107),Z1499,Z1499⟩,⟨(R (R Z2502 u110 110) u111 111),Z6682,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3517,(R (R Z7523 u28 28) u98 98),Z3517,Z3517⟩⟩,⟨⟨Z656,(R (R Z5051 u56 56) u120 120),Z656,Z656⟩,⟨Z1771,(R Z5954 u68 68),Z1771,Z1771⟩,⟨Z2666,(R Z6811 u68 68),Z2666,Z2666⟩,⟨Z3758,(R Z7708 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1960 102),Z6190,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2952 121),(R (R Z6929 u47 47) u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4091,Z7844,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4562,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1126,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1126,Z1126⟩,⟨Z2256,Z6500,Z2256,Z2256⟩,⟨Z3319,Z7309,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z481 76),Z4714,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u27 Z1571 27),(R (R Z5813 u107 107) u127 127),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2548 121),(R (R Z6723 u68 68) u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z7584,Z3575,Z3575⟩⟩,⟨⟨(R Z703 u110 110),Z5242,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1819,(R (R Z5998 u68 68) u98 98),Z1819,Z1819⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6837 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3803,(R Z7737 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5550 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z6256 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z6988,Z3018,Z3018⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4386 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z986 20),(R Z5586 u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u57 Z2097 57),Z6342,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3104,Z7082,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z327 71),(R Z4607 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5757 u107 107),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2313,(R (R (R Z6560 u28 28) u47 47) u111 111),Z2313,Z2313⟩,⟨Z3380,Z7437,Z3380,Z3380⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4985,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1643,(R (R Z5840 u56 56) u120 120),Z1643,Z1643⟩,⟨(R Z2610 u98 98),(R Z6764 u68 68),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3656,Z7614,Z3656,Z3656⟩⟩,⟨⟨(R Z779 u12 12),(R Z5279 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1839,Z6050,Z1839,Z1839⟩,⟨(R u62 Z2777 62),(R (R Z6859 u68 68) u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,Z7777,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4439,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u87 87),(R (R Z5629 u56 56) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2149,Z6398,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7178 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4647 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1469 u25 25) u30 30),Z5777,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u62 Z2367 62),(R Z6622 u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3451,Z7499,Z3451,Z3451⟩⟩,⟨⟨Z635,(R (R Z5033 u56 56) u120 120),Z635,Z635⟩,⟨(R u65 Z1700 65),(R (R Z5860 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z6797 u68 68),Z2646,Z2646⟩,⟨Z3718,(R Z7688 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z811,(R Z5297 u127 127),Z811,Z811⟩,⟨Z1897,Z6118,Z1897,Z1897⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z6891 u28 28),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,⟨Z3885,(R Z7810 u98 98),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5650 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2210 u47 47),Z6446,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3206 126),(R Z7270 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4684 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5796 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6694,Z2507,Z2507⟩,⟨Z3531,Z7537,Z3531,Z3531⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1787,(R Z5970 u68 68),Z1787,Z1787⟩,⟨Z2674,(R Z6816 u68 68),Z2674,Z2674⟩,⟨Z3763,(R (R Z7715 u47 47) u111 111),Z3763,Z3763⟩⟩,⟨⟨Z864,Z5514,Z864,Z864⟩,⟨(R (R u102 Z1974 102) u110 110),Z6212,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2956 121),Z6950,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4102⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4574,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1135 7),Z5689,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2268 u12 12),Z6512,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3325,Z7325,Z3325,Z3325⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4723 u56 56) u120 120),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5817,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2561,(R Z6729 u68 68),Z2561,Z2561⟩,⟨Z3593,(R Z7590 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z710 7),(R Z5246 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,(R Z6006 u68 68),Z1823,Z1823⟩,⟨Z2723,(R (R Z6843 u28 28) u68 68),Z2723,Z2723⟩,⟨Z3809,(R (R Z7743 u28 28) u98 98),Z3809,Z3809⟩⟩,⟨⟨(R u27 (R u20 Z922 20) 27),Z5562,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z2030,Z6268,Z2030,Z2030⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z6999 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4242 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5571 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u102 Z2058 102),Z6306,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R (R Z7019 u47 47) u111 111),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z294,Z4582,Z294,Z294⟩,⟨(R u7 Z1146 7),Z5696,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2283 76),(R (R Z6524 u47 47) u111 111),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3339,(R (R Z7367 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z578 76),(R Z4730 u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1614,(R (R Z5825 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2579,(R Z6743 u68 68),Z2579,Z2579⟩,⟨Z3614,(R Z7596 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z733 71),(R Z5268 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1828,(R Z6014 u68 68),Z1828,Z1828⟩,⟨Z2741,(R (R Z6848 u68 68) u98 98),Z2741,Z2741⟩,⟨Z3835,(R (R (R Z7751 u28 28) u47 47) u111 111),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5597 u127 127),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u121 Z2117 121),Z6359,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3115,(R (R Z7115 u47 47) u111 111),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z335 7),(R Z4614 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5764,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u47 47),Z6576,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3388,(R Z7461 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z609,(R Z5012 u107 107),Z609,Z609⟩,⟨Z1654,(R Z5846 u127 127),Z1654,Z1654⟩,⟨Z2620,(R Z6782 u68 68),Z2620,Z2620⟩,⟨Z3690,(R (R Z7627 u47 47) u111 111),Z3690,Z3690⟩⟩,⟨⟨Z788,(R (R Z5284 u107 107) u127 127),Z788,Z788⟩,⟨(R Z1865 u98 98),(R Z6062 u28 28),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R (R Z6866 u47 47) u68 68) u111 111),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3874,Z7787,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4458 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5635 u56 56) u120 120),Z1077,Z1077⟩,⟨(R Z2160 u58 58),Z6416,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 Z3181 62),Z7216,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4662 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,Z5784,Z1481,Z1481⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6644 u47 47) u111 111),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3469,(R Z7512 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z647,Z5042,Z647,Z647⟩,⟨Z1714,(R (R Z5866 u56 56) u120 120),Z1714,Z1714⟩,⟨Z2659,(R (R (R Z6803 u47 47) u68 68) u111 111),Z2659,Z2659⟩,⟨Z3733,(R Z7695 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z833 u25 25),(R Z5302 u127 127),(R Z833 u25 25),(R Z833 u25 25)⟩,⟨(R u102 Z1903 102),Z6142,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2939 57),Z6919,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4071,(R (R Z7824 u47 47) u111 111),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4510 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5666,Z1114,Z1114⟩,⟨Z2244,Z6460,Z2244,Z2244⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7284 u47 47) u111 111),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4700 u56 56) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u27 Z1554 27),(R Z5805 u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2518 57),Z6710,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z7562,Z3564,Z3564⟩⟩,⟨⟨Z683,(R (R Z5232 u56 56) u120 120),Z683,Z683⟩,⟨Z1797,(R Z5982 u68 68),Z1797,Z1797⟩,⟨(R u20 Z2682 20),(R (R Z6829 u28 28) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3780,(R (R Z7727 u47 47) u111 111),Z3780,Z3780⟩⟩,⟨⟨(R u26 Z882 26),Z5519,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1984 7),Z6232,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R (R Z6968 u47 47) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4252 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z973 20),(R (R Z5578 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2081 u120 120),(R Z6318 u98 98),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,(R (R Z7035 u47 47) u111 111),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R Z4591 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),Z5703,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u76 Z2287 76),(R Z6542 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3355,(R (R Z7392 u47 47) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4934 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1633,(R Z5831 u127 127),Z1633,Z1633⟩,⟨(R Z2585 u58 58),(R Z6750 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3620,Z7603,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),Z5272,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1832,(R Z6022 u68 68),Z1832,Z1832⟩,⟨Z2764,(R Z6852 u68 68),Z2764,Z2764⟩,⟨Z3841,(R Z7761 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4412 u56 56) u120 120),Z35,Z35⟩,⟨Z1046,(R (R Z5614 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z2131 u107 107),Z6374,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3119,(R Z7147 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z340 7),Z4628,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z5768,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6592 u47 47) u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3422,Z7489,Z3422,Z3422⟩⟩,⟨⟨Z621,(R Z5023 u107 107),Z621,Z621⟩,⟨Z1658,(R (R Z5850 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2632,(R Z6788 u68 68),Z2632,Z2632⟩,⟨Z3707,Z7632,Z3707,Z3707⟩⟩,⟨⟨(R u76 Z797 76),Z5290,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1869 u68 68),Z6076,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R (R Z6875 u47 47) u68 68) u111 111),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3878,(R Z7798 u98 98),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1083,(R (R Z5640 u56 56) u120 120),Z1083,Z1083⟩,⟨(R Z2185 u110 110),Z6428,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3195 126),(R (R Z7245 u47 47) u111 111),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4670 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1496,(R Z5788 u127 127),Z1496,Z1496⟩,⟨Z2498,Z6674,Z2498,Z2498⟩,⟨Z3477,Z7517,Z3477,Z3477⟩⟩,⟨⟨Z652,(R Z5046 u127 127),Z652,Z652⟩,⟨(R Z1735 u38 38),(R Z5871 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2663,(R (R Z6808 u28 28) u68 68),Z2663,Z2663⟩,⟨Z3741,Z7703,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z847 65),Z5308,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,(R (R Z6160 u47 47) u111 111),Z1923,Z1923⟩,⟨(R u121 Z2949 121),Z6923,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4084,Z7829,Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z261,(R Z4556 u107 107),Z261,Z261⟩,⟨Z1123,Z5670,Z1123,Z1123⟩,⟨Z2250,Z6492,Z2250,Z2250⟩,⟨(R u126 Z3306 126),Z7298,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z473,(R (R Z4710 u56 56) u120 120),Z473,Z473⟩,⟨(R u27 Z1564 27),(R (R Z5810 u107 107) u127 127),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2542 121),(R Z6718 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z7578 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z700 u110 110),(R Z5238 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1816 u107 107),(R (R Z5990 u28 28) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2700,(R Z6833 u68 68),Z2700,Z2700⟩,⟨Z3789,(R Z7734 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5545,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6248,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6978,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),(R Z5583 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u57 Z2091 57),Z6334,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7059,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4598 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5754 u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2300,(R Z6554 u28 28),Z2300,Z2300⟩,⟨Z3375,Z7416,Z3375,Z3375⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4978 u127 127),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1639,(R (R Z5835 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2599,(R Z6757 u68 68),Z2599,Z2599⟩,⟨Z3645,(R Z7608 u98 98),Z3645,Z3645⟩⟩,⟨⟨Z768,(R Z5276 u127 127),Z768,Z768⟩,⟨Z1836,Z6040,Z1836,Z1836⟩,⟨Z2770,(R (R Z6856 u68 68) u98 98),Z2770,Z2770⟩,⟨Z3860,(R Z7771 u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1056,Z1056⟩,⟨Z2143,(R (R Z6392 u47 47) u111 111),Z2143,Z2143⟩,⟨Z3124,(R (R Z7164 u47 47) u111 111),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4640 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5774,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2358 62),(R Z6610 u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,Z7494,Z3441,Z3441⟩⟩,⟨⟨Z628,Z5029,Z628,Z628⟩,⟨(R u1 Z1668 1),(R (R Z5857 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2638,(R Z6794 u68 68),Z2638,Z2638⟩,⟨Z3713,(R Z7646 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z802 76),Z5294,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1893 u38 38),(R (R Z6092 u47 47) u111 111),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2839,(R Z6880 u68 68),Z2839,Z2839⟩,⟨Z3882,(R Z7806 u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4483,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,(R Z5646 u127 127),Z1095,Z1095⟩,⟨Z2191,(R (R Z6438 u47 47) u111 111),Z2191,Z2191⟩,⟨(R u126 Z3201 126),(R (R (R Z7254 u28 28) u47 47) u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4681 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6684,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3519,(R Z7524 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z657,Z5052,Z657,Z657⟩,⟨Z1773,(R Z5956 u68 68),Z1773,Z1773⟩,⟨Z2668,(R Z6812 u68 68),Z2668,Z2668⟩,⟨Z3759,(R (R (R Z7709 u47 47) u98 98) u111 111),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z854 65),(R Z5312 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1966 102),Z6200,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2953 121),Z6934,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4092,(R (R Z7846 u47 47) u111 111),Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z285,Z4564,Z285,Z285⟩,⟨Z1127,(R Z5678 u107 107),Z1127,Z1127⟩,⟨Z2259,(R Z6502 u98 98),Z2259,Z2259⟩,⟨Z3320,Z7313,Z3320,Z3320⟩⟩,⟨⟨Z484,(R Z4718 u127 127),Z484,Z484⟩,⟨(R u27 Z1572 27),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2550 121),(R Z6725 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,Z7586,Z3579,Z3579⟩⟩,⟨⟨(R Z704 u110 110),Z5243,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1820,(R (R Z6000 u68 68) u98 98),Z1820,Z1820⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6839 u28 28) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3805,(R (R (R Z7738 u28 28) u47 47) u111 111),Z3805,Z3805⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5554 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6260,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z6990,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4387 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z989 20),Z5588,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u57 Z2099 57),Z6348,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3105,Z7096,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z329 71),(R Z4608 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u47 47),(R Z6562 u28 28),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3382,(R Z7446 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4986,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1649,Z5841,Z1649,Z1649⟩,⟨(R Z2611 u98 98),(R Z6767 u68 68),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3663,(R (R Z7615 u47 47) u111 111),Z3663,Z3663⟩⟩,⟨⟨(R Z780 u12 12),(R Z5280 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1849,Z6054,Z1849,Z1849⟩,⟨(R u62 Z2781 62),(R (R (R (R Z6860 u47 47) u68 68) u98 98) u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3864,Z7778,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4442,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u87 87),(R Z5631 u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2151,Z6404,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7195,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4648 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z5778 u127 127),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R Z2370 u38 38),Z6634,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3452,Z7501,Z3452,Z3452⟩⟩,⟨⟨Z638,Z5034,Z638,Z638⟩,⟨(R u65 Z1701 65),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,(R (R Z6798 u68 68) u98 98),Z2647,Z2647⟩,⟨Z3719,(R (R Z7689 u28 28) u98 98),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),Z5298,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1898 102),Z6126,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z6892,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩,⟨Z3886,(R (R (R Z7812 u47 47) u98 98) u111 111),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4498,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2212 u47 47),Z6448,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3208 126),Z7273,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,(R Z4690 u127 127),Z440,Z440⟩,⟨(R u126 Z1542 126),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6698,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z7541 u98 98),Z3534,Z3534⟩⟩,⟨⟨(R Z677 u30 30),Z5222,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1788,(R Z5974 u68 68),Z1788,Z1788⟩,⟨(R u20 Z2675 20),(R Z6817 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3764,Z7716,Z3764,Z3764⟩⟩,⟨⟨(R u26 Z873 26),Z5515,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6214,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R u121 Z2957 121),Z6952,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4108⟩⟩,⟨⟨⟨Z290,Z4576,Z290,Z290⟩,⟨(R u7 Z1137 7),(R (R Z5690 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2279,Z6514,Z2279,Z2279⟩,⟨Z3326,(R (R Z7329 u47 47) u111 111),Z3326,Z3326⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4724 u56 56) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5819,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2564,(R Z6735 u68 68),Z2564,Z2564⟩,⟨Z3594,(R Z7591 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z713 7),Z5248,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1824,(R Z6008 u68 68),Z1824,Z1824⟩,⟨Z2726,(R (R Z6844 u28 28) u68 68),Z2726,Z2726⟩,⟨Z3810,(R (R Z7744 u28 28) u98 98),Z3810,Z3810⟩⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R (R Z5563 u56 56) u120 120),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z2035,Z6272,Z2035,Z2035⟩,⟨(R u57 Z3029 57),Z7002,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4243 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R Z5574 u56 56) u120 120),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u102 Z2067 102),Z6308,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7020,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4586 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2284 76),Z6526,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,(R Z7370 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z579 76),Z4924,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5826,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u58 58),(R Z6744 u68 68),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3615,Z7598,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z736 71),Z5269,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,(R Z6016 u68 68),Z1829,Z1829⟩,⟨Z2744,(R Z6849 u68 68),Z2744,Z2744⟩,⟨Z3837,(R Z7752 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4406,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5608 u107 107),Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z6362 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3116,Z7124,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4618 u107 107) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z5765 u56 56) u120 120),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2339,Z6580,Z2339,Z2339⟩,⟨Z3390,(R Z7466 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z615,Z5015,Z615,Z615⟩,⟨Z1655,(R (R Z5847 u56 56) u120 120),Z1655,Z1655⟩,⟨Z2623,(R (R Z6785 u68 68) u98 98),Z2623,Z2623⟩,⟨Z3691,Z7628,Z3691,Z3691⟩⟩,⟨⟨(R u76 Z790 76),Z5286,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6068,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u126 Z2807 126),(R Z6867 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3875,(R (R Z7788 u47 47) u111 111),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4459 u56 56) u120 120),Z88,Z88⟩,⟨Z1079,(R Z5637 u127 127),Z1079,Z1079⟩,⟨(R Z2161 u58 58),(R Z6418 u98 98),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3182 62),(R (R Z7224 u47 47) u111 111),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4663 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1487,(R Z5785 u127 127),Z1487,Z1487⟩,⟨(R (R Z2478 u47 47) u64 64),Z6646,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3470,Z7513,Z3470,Z3470⟩⟩,⟨⟨Z649,Z5043,Z649,Z649⟩,⟨Z1726,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1726,Z1726⟩,⟨Z2660,(R Z6804 u68 68),Z2660,Z2660⟩,⟨Z3735,(R Z7696 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5304 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1905 102),Z6144,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4074,Z7825,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4511 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,Z5667,Z1115,Z1115⟩,⟨Z2245,Z6468,Z2245,Z2245⟩,⟨(R Z3237 u47 47),(R (R Z7287 u47 47) u111 111),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z462 u12 12),Z4704,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1557,(R (R Z5806 u107 107) u127 127),Z1557,Z1557⟩,⟨(R u121 Z2535 121),(R Z6715 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R (R Z7564 u47 47) u111 111),Z3566,Z3566⟩⟩,⟨⟨Z684,Z5233,Z684,Z684⟩,⟨(R Z1813 u107 107),(R Z5984 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2686 20),(R Z6830 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3783,Z7728,Z3783,Z3783⟩⟩,⟨⟨(R u26 Z884 26),Z5527,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1987 7),Z6234,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6969,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4371,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z974 20),(R Z5580 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨(R (R Z3092 u58 58) u64 64),Z7037,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4592 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R (R Z5705 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2288 76),(R Z6544 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3359,Z7398,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z588 76),Z4966,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1634,(R (R Z5832 u56 56) u120 120),Z1634,Z1634⟩,⟨(R Z2586 u58 58),(R Z6751 u68 68),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3635,Z7604,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z748 71),Z5273,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,(R Z6024 u68 68),Z1833,Z1833⟩,⟨Z2766,(R (R (R Z6853 u47 47) u68 68) u111 111),Z2766,Z2766⟩,⟨Z3854,(R (R (R Z7763 u28 28) u47 47) u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4418 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,Z5615,Z1047,Z1047⟩,⟨Z2136,Z6376,Z2136,Z2136⟩,⟨Z3120,(R (R (R Z7149 u47 47) u98 98) u111 111),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z341 7),Z4635,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5770,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R Z2347 u111 111),Z6594,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3424,Z7490,Z3424,Z3424⟩⟩,⟨⟨Z623,(R (R (R Z5026 u56 56) u107 107) u120 120),Z623,Z623⟩,⟨Z1659,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1659,Z1659⟩,⟨Z2634,(R (R (R Z6790 u47 47) u68 68) u111 111),Z2634,Z2634⟩,⟨Z3708,Z7636,Z3708,Z3708⟩⟩,⟨⟨Z798,(R Z5291 u127 127),Z798,Z798⟩,⟨(R (R Z1870 u68 68) u98 98),Z6080,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2825,(R Z6876 u68 68),Z2825,Z2825⟩,⟨Z3879,(R Z7799 u98 98),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4474,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1086,(R Z5642 u127 127),Z1086,Z1086⟩,⟨(R Z2186 u98 98),Z6430,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3197 126),Z7246,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4671 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1497,(R Z5789 u107 107),Z1497,Z1497⟩,⟨Z2500,Z6675,Z2500,Z2500⟩,⟨Z3509,Z7518,Z3509,Z3509⟩⟩,⟨⟨Z653,(R (R Z5048 u56 56) u120 120),Z653,Z653⟩,⟨Z1765,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1765,Z1765⟩,⟨Z2664,(R Z6809 u68 68),Z2664,Z2664⟩,⟨Z3742,(R Z7705 u98 98),Z3742,Z3742⟩⟩,⟨⟨(R u65 Z849 65),(R Z5309 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1953 102),Z6168,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2950 121),Z6925,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4086 u107 107),(R (R Z7830 u47 47) u111 111),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨Z268,Z4558,Z268,Z268⟩,⟨Z1124,(R Z5674 u107 107),Z1124,Z1124⟩,⟨Z2253,(R Z6494 u28 28),Z2253,Z2253⟩,⟨(R (R Z3315 u120 120) u127 127),Z7300,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4711 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u27 Z1565 27),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2544 121),(R Z6719 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z7579,Z3572,Z3572⟩⟩,⟨⟨(R Z701 u110 110),Z5240,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1817 u107 107),(R (R Z5992 u28 28) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2706,(R Z6834 u68 68),Z2706,Z2706⟩,⟨Z3792,(R Z7735 u28 28),Z3792,Z3792⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5547,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6252,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6979 u47 47) u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4382,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z982 20),(R (R Z5584 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2093 57),(R (R Z6338 u47 47) u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3102,Z7070,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z324 71),(R Z4600 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5755 u107 107),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2302,(R Z6555 u28 28),Z2302,Z2302⟩,⟨Z3376,Z7421,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z595 76),Z4981,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1640,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1640,Z1640⟩,⟨(R Z2607 u98 98),(R Z6758 u68 68),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3647,(R (R (R Z7609 u47 47) u98 98) u111 111),Z3647,Z3647⟩⟩,⟨⟨Z774,(R Z5277 u107 107),Z774,Z774⟩,⟨Z1837,Z6046,Z1837,Z1837⟩,⟨Z2771,(R (R Z6857 u68 68) u98 98),Z2771,Z2771⟩,⟨Z3861,(R Z7772 u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4431,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,(R (R Z5624 u107 107) u127 127),Z1058,Z1058⟩,⟨Z2145,Z6394,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7167 u47 47) u111 111),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4642,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1447,Z5775,Z1447,Z1447⟩,⟨(R u62 Z2360 62),(R Z6614 u98 98),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z7496,Z3443,Z3443⟩⟩,⟨⟨Z631,Z5030,Z631,Z631⟩,⟨(R u1 Z1672 1),Z5858,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,(R Z6795 u68 68),Z2642,Z2642⟩,⟨Z3715,(R Z7650 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5295 u56 56) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1894 u38 38),Z6100,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2863,(R (R (R Z6881 u47 47) u68 68) u111 111),Z2863,Z2863⟩,⟨Z3883,(R Z7808 u98 98),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4486,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1097 u30 30),(R (R Z5647 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2198,(R (R Z6440 u47 47) u111 111),Z2198,Z2198⟩,⟨(R u126 Z3203 126),(R (R Z7262 u47 47) u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4682 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1535 126),(R Z5794 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6686,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3521,(R (R (R Z7528 u28 28) u47 47) u111 111),Z3521,Z3521⟩⟩,⟨⟨Z663,(R Z5053 u127 127),Z663,Z663⟩,⟨Z1779,(R Z5962 u68 68),Z1779,Z1779⟩,⟨Z2669,(R Z6814 u68 68),Z2669,Z2669⟩,⟨Z3760,Z7713,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z856 65),Z5509,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),Z6206,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨(R u121 Z2954 121),Z6937,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4099,(R (R Z7849 u47 47) u111 111),Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z287,Z4566,Z287,Z287⟩,⟨Z1128,(R (R Z5684 u56 56) u120 120),Z1128,Z1128⟩,⟨(R Z2266 u12 12),Z6506,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3321,Z7320,Z3321,Z3321⟩⟩,⟨⟨(R Z491 u90 90),(R Z4720 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1582,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1582,Z1582⟩,⟨(R u121 Z2551 121),(R Z6726 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,(R Z7588 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z705,(R (R Z5244 u56 56) u120 120),Z705,Z705⟩,⟨Z1821,(R Z6002 u68 68),Z1821,Z1821⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R (R Z6840 u28 28) u68 68) u98 98),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3806,(R Z7740 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z917,(R Z5555 u107 107),Z917,Z917⟩,⟨(R u71 Z2019 71),(R Z6264 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6994 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4391,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z5589 u107 107),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u57 Z2102 57),Z6350,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3106,Z7103,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5759 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u47 47),(R Z6566 u28 28),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3384,(R Z7451 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z599,(R (R Z4988 u56 56) u120 120),Z599,Z599⟩,⟨Z1650,(R Z5842 u127 127),Z1650,Z1650⟩,⟨(R Z2612 u98 98),(R Z6773 u68 68),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3665,Z7616,Z3665,Z3665⟩⟩,⟨⟨(R Z783 u12 12),(R Z5281 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1850,Z6056,Z1850,Z1850⟩,⟨(R u62 Z2790 62),(R (R Z6861 u68 68) u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,(R (R Z7779 u47 47) u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4443,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1073 u87 87),Z5632,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2154,Z6406,Z2154,Z2154⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7202,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4652,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1471 u30 30),(R (R Z5780 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2454,Z6636,Z2454,Z2454⟩,⟨Z3455,Z7503,Z3455,Z3455⟩⟩,⟨⟨Z641,Z5036,Z641,Z641⟩,⟨(R u65 Z1703 65),(R Z5862 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z6799 u68 68),Z2649,Z2649⟩,⟨Z3722,(R Z7690 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),Z5299,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1899 102),(R Z6130 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z6898 u47 47) u111 111),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3899,(R Z7813 u98 98),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4500,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5652 u127 127),Z1103,Z1103⟩,⟨Z2213,Z6450,Z2213,Z2213⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7274,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u26 Z446 26),Z4696,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 Z1546 126),(R Z5800 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R (R Z6702 u47 47) u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z7547,Z3545,Z3545⟩⟩,⟨⟨(R Z678 u30 30),Z5225,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1790,(R Z5975 u68 68),Z1790,Z1790⟩,⟨(R u20 Z2676 20),(R Z6818 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3775,Z7723,Z3775,Z3775⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5516,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),Z6218,(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨(R u121 Z2958 121),Z6955,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4109 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z4578 u56 56) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1141 7),Z5691,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2280,Z6516,Z2280,Z2280⟩,⟨Z3327,Z7332,Z3327,Z3327⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z4726 u56 56) u120 120) u127 127),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R Z5820 u56 56) u120 120),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2566,(R Z6737 u68 68),Z2566,Z2566⟩,⟨Z3595,(R Z7593 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),(R Z5249 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,(R Z6010 u68 68),Z1825,Z1825⟩,⟨Z2731,(R (R (R (R Z6845 u28 28) u47 47) u68 68) u111 111),Z2731,Z2731⟩,⟨Z3823,(R (R (R (R Z7745 u28 28) u47 47) u98 98) u111 111),Z3823,Z3823⟩⟩,⟨⟨(R u27 Z928 27),Z5566,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z2048,Z6276,Z2048,Z2048⟩,⟨(R u57 Z3030 57),(R Z7009 u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4244 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z969 u87 87) u91 91),Z5575,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u102 Z2069 102),(R Z6312 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z3046 121),(R (R Z7024 u47 47) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4587 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z5701 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2285,Z6530,Z2285,Z2285⟩,⟨Z3351,Z7378,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z582 76),Z4931,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5827 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u58 58),(R (R (R Z6745 u47 47) u68 68) u111 111),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3616,Z7601,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z739 71),Z5270,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1830,(R (R (R Z6018 u47 47) u68 68) u111 111),Z1830,Z1830⟩,⟨Z2745,(R Z6850 u68 68),Z2745,Z2745⟩,⟨Z3839,(R Z7759 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4408,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5610,Z1032,Z1032⟩,⟨(R u121 Z2126 121),Z6368,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,Z7126,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4619 u107 107) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5766,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6582,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3413,Z7469,Z3413,Z3413⟩⟩,⟨⟨Z618,(R (R Z5018 u56 56) u120 120),Z618,Z618⟩,⟨Z1656,Z5848,Z1656,Z1656⟩,⟨Z2625,(R Z6786 u68 68),Z2625,Z2625⟩,⟨Z3696,Z7629,Z3696,Z3696⟩⟩,⟨⟨(R u76 Z795 76),Z5288,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1867 u68 68) u98 98),Z6074,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6868 u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3876,(R (R Z7791 u47 47) u111 111),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4460 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1080,Z5638,Z1080,Z1080⟩,⟨(R Z2162 u58 58),Z6422,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 Z3191 62),Z7225,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4664 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R (R Z5786 u56 56) u120 120),Z1490,Z1490⟩,⟨(R Z2480 u64 64),Z6658,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3471,(R Z7514 u98 98),Z3471,Z3471⟩⟩,⟨⟨Z650,(R (R Z5044 u56 56) u120 120),Z650,Z650⟩,⟨Z1732,(R (R Z5869 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2661,(R Z6806 u68 68),Z2661,Z2661⟩,⟨Z3737,Z7701,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z843 65),(R Z5306 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1911,Z6148,Z1911,Z1911⟩,⟨(R u57 Z2945 57),Z6921,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4075,(R (R Z7827 u47 47) u111 111),Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,Z5668,Z1116,Z1116⟩,⟨Z2247,Z6472,Z2247,Z2247⟩,⟨(R u126 Z3302 126),Z7294,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4706 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u27 Z1558 27),(R Z5807 u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2538 121),(R Z6716 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,(R Z7568 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z686,(R Z5234 u127 127),Z686,Z686⟩,⟨Z1814,(R Z5986 u68 68),Z1814,Z1814⟩,⟨Z2694,(R (R Z6831 u68 68) u98 98),Z2694,Z2694⟩,⟨Z3784,Z7729,Z3784,Z3784⟩⟩,⟨⟨Z897,(R (R Z5529 u56 56) u120 120),Z897,Z897⟩,⟨(R u7 Z1990 7),Z6240,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6972 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z976 20),(R (R Z5581 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2086 57),Z6324,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7055,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4594 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1222,Z1222⟩,⟨(R Z2289 u107 107),(R Z6548 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,Z7400,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z591 76),Z4973,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1637,Z5833,Z1637,Z1637⟩,⟨Z2587,(R Z6753 u68 68),Z2587,Z2587⟩,⟨Z3641,(R Z7605 u98 98),Z3641,Z3641⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5274 u56 56) u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1834,(R Z6026 u68 68),Z1834,Z1834⟩,⟨Z2767,(R Z6854 u68 68),Z2767,Z2767⟩,⟨Z3858,(R (R (R Z7766 u28 28) u47 47) u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4420 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R Z5616 u127 127),Z1049,Z1049⟩,⟨Z2140,Z6386,Z2140,Z2140⟩,⟨Z3121,Z7153,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z342 7),Z4636,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R Z5771 u56 56) u120 120),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u62 Z2351 62),Z6600,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z5027 u107 107),Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5854 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6791 u68 68),Z2635,Z2635⟩,⟨Z3710,Z7639,Z3710,Z3710⟩⟩,⟨⟨Z799,Z5292,Z799,Z799⟩,⟨Z1871,Z6084,Z1871,Z1871⟩,⟨Z2836,(R (R (R Z6878 u47 47) u68 68) u111 111),Z2836,Z2836⟩,⟨Z3880,(R (R (R Z7800 u47 47) u98 98) u111 111),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5643,Z1088,Z1088⟩,⟨(R (R Z2187 u98 98) u110 110),Z6432,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u126 Z3199 126),(R Z7248 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4676,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,(R Z5790 u107 107),Z1498,Z1498⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z6680 u47 47) u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3512,Z7520,Z3512,Z3512⟩⟩,⟨⟨Z654,(R Z5050 u127 127),Z654,Z654⟩,⟨Z1770,(R Z5875 u68 68),Z1770,Z1770⟩,⟨Z2665,(R (R Z6810 u68 68) u98 98),Z2665,Z2665⟩,⟨Z3756,(R Z7707 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5310 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1954 102),Z6188,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2951 121),Z6926,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4087 u107 107),(R (R Z7843 u47 47) u111 111),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4559,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1125,(R Z5676 u107 107),Z1125,Z1125⟩,⟨Z2254,Z6498,Z2254,Z2254⟩,⟨Z3318,Z7308,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4712 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u27 Z1566 27),(R Z5812 u107 107),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2547 121),(R Z6720 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z7581,Z3574,Z3574⟩⟩,⟨⟨(R Z702 u110 110),Z5241,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1818,(R Z5994 u68 68),Z1818,Z1818⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6835 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3801,(R Z7736 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5548 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),(R Z6254 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6985,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4383,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z983 20),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u57 Z2095 57),(R (R Z6340 u47 47) u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3103,Z7073,Z3103,Z3103⟩⟩,⟨⟨(R u71 Z326 71),(R Z4602 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5756 u107 107),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2304,(R (R (R Z6558 u28 28) u47 47) u111 111),Z2304,Z2304⟩,⟨Z3378,(R Z7424 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4984,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1641,Z5838,Z1641,Z1641⟩,⟨Z2608,(R (R (R Z6761 u47 47) u68 68) u111 111),Z2608,Z2608⟩,⟨Z3651,Z7613,Z3651,Z3651⟩⟩,⟨⟨Z778,(R Z5278 u107 107),Z778,Z778⟩,⟨Z1838,Z6048,Z1838,Z1838⟩,⟨Z2772,(R (R Z6858 u68 68) u98 98),Z2772,Z2772⟩,⟨Z3862,(R (R (R Z7773 u47 47) u98 98) u111 111),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4434 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1067,Z5628,Z1067,Z1067⟩,⟨Z2147,Z6395,Z2147,Z2147⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7173,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4646 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R (R Z5776 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2364 62),(R (R (R Z6620 u47 47) u98 98) u111 111),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,Z7497,Z3446,Z3446⟩⟩,⟨⟨Z632,Z5032,Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z5859 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R (R Z6796 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3716,Z7668,Z3716,Z3716⟩⟩,⟨⟨Z808,Z5296,Z808,Z808⟩,⟨(R Z1895 u38 38),Z6106,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6889,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,⟨Z3884,(R (R (R Z7809 u47 47) u98 98) u111 111),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z194,Z4490,Z194,Z194⟩,⟨(R Z1098 u30 30),(R Z5649 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2204,Z6442,Z2204,Z2204⟩,⟨(R u126 Z3204 126),(R (R (R Z7269 u47 47) u98 98) u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4683 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1536 126),(R (R Z5795 u107 107) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2506 u110 110),(R (R Z6690 u47 47) u111 111),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3524,(R Z7529 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z665,(R (R Z5054 u56 56) u120 120),Z665,Z665⟩,⟨Z1782,(R Z5968 u68 68),Z1782,Z1782⟩,⟨(R u20 Z2670 20),(R (R (R Z6815 u47 47) u68 68) u111 111),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3762,Z7714,Z3762,Z3762⟩⟩,⟨⟨Z859,Z5511,Z859,Z859⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z6208,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨(R u121 Z2955 121),Z6939,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4100⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4570,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1132 7),(R Z5686 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2267 u12 12),Z6508,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3323,(R Z7322 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z493,(R (R Z4722 u56 56) u120 120),Z493,Z493⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5816 u107 107) u127 127),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2560,(R (R (R Z6728 u47 47) u68 68) u111 111),Z2560,Z2560⟩,⟨Z3591,(R (R Z7589 u28 28) u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),Z5245,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R Z6004 u68 68),Z1822,Z1822⟩,⟨Z2719,(R (R Z6841 u28 28) u68 68),Z2719,Z2719⟩,⟨Z3808,(R (R Z7741 u28 28) u98 98),Z3808,Z3808⟩⟩,⟨⟨(R u27 (R u20 Z919 20) 27),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u71 Z2022 71),Z6266,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R Z6997 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4399,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5591,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2105,Z6354,Z2105,Z2105⟩,⟨Z3107,Z7105,Z3107,Z3107⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4611 u56 56) u107 107) u120 120),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5760 u107 107) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2319 u47 47),(R Z6570 u98 98),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3385,Z7454,Z3385,Z3385⟩⟩,⟨⟨Z605,(R Z4990 u127 127),Z605,Z605⟩,⟨Z1652,Z5843,Z1652,Z1652⟩,⟨Z2613,(R Z6779 u68 68),Z2613,Z2613⟩,⟨Z3670,Z7623,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1852,Z6058,Z1852,Z1852⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6864 u68 68),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3868,Z7780,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4450,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u87 87),Z5633,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2157 u58 58),Z6408,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7203,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4654,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5782 u127 127),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2472,Z6638,Z2472,Z2472⟩,⟨Z3456,Z7505,Z3456,Z3456⟩⟩,⟨⟨Z644,(R (R Z5039 u56 56) u120 120),Z644,Z644⟩,⟨(R u65 Z1704 65),(R (R Z5863 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z6800 u68 68),Z2655,Z2655⟩,⟨Z3725,(R Z7693 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5300 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1900 102),(R Z6132 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6901,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,⟨Z3927,(R (R (R Z7815 u47 47) u98 98) u111 111),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4502 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5663 u107 107),Z1105,Z1105⟩,⟨Z2242,Z6452,Z2242,Z2242⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7275 u47 47) u111 111),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4698 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1547 u90 90),(R Z5803 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2515 57),(R (R Z6704 u47 47) u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,Z7550,Z3550,Z3550⟩⟩,⟨⟨Z679,Z5229,Z679,Z679⟩,⟨Z1792,(R Z5978 u68 68),Z1792,Z1792⟩,⟨Z2680,(R Z6820 u68 68),Z2680,Z2680⟩,⟨Z3776,(R (R Z7724 u47 47) u111 111),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z877 20),Z5517,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,(R (R Z6222 u47 47) u111 111),Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6960,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4579 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1143 7),Z5693,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2281 76),Z6518,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z5821,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2573,(R (R Z6740 u68 68) u98 98),Z2573,Z2573⟩,⟨Z3596,(R (R (R Z7594 u28 28) u47 47) u111 111),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),Z5254,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1826,(R Z6011 u68 68),Z1826,Z1826⟩,⟨Z2735,(R (R Z6846 u28 28) u68 68),Z2735,Z2735⟩,⟨Z3830,(R (R Z7746 u28 28) u98 98),Z3830,Z3830⟩⟩,⟨⟨(R u27 Z935 27),Z5568,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6284 u47 47) u111 111),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7017,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩,Z4239⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28136 ok28136)
