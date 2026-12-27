import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s26387 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885426187) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 1116998268758081600) (lf 1417261) (lf 1417261)) (node (lf 12544182333624451366932) (lf 891820483057057800) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203773386943) (lf 7969885257028256448574) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 774704907479523466) (lf 8486276978811053899804) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11437512784544503578646) (lf 9150621013826612281444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810645) (lf 7969885229540465754124) (lf 1810645) (lf 1810645)) (lf 3506477)) (node (node (lf 3691241495) (lf 9150449846254446313516) (lf 3691241495) (lf 3691241495)) (node (lf 175926222913568) (lf 134702523793446) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 7674584209669826576410) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 10625756950164884652048) (lf 1116992771199942710) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490512069) (lf 999880487445102600) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 972868784883105830) (lf 2023669) (lf 2023669)) (lf 954848891969896476))) (node (node (node (lf 1597587) (lf 1117002667811340360) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674276) (lf 8486511190180933402696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5973270551) (lf 5534689831825006821388) (lf 5973270551) (lf 5973270551)) (lf 3383707)) (node (node (lf 1433759) (lf 8412580074508629049372) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 134703328296968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621381278) (lf 828753600833699860) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473723)) (node (node (lf 10404224882845061103626) (lf 8265096202707324796972) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624729795) (lf 134704670638128) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 891803990382395424) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 15235113123) (lf 1144024264971190330) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 972862187813158920) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 7674737338654227218470) (lf 8121147495) (lf 8121147495)) (lf 954857688062918700))) (node (node (node (lf 13221601413) (lf 16643981323) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (node (lf 8120901705) (lf 7231799293808627335180) (lf 8120901705) (lf 8120901705)) (lf 3326223)) (node (node (lf 13959831692) (lf 8486457122796149047324) (lf 13959831692) (lf 13959831692)) (node (lf 12684992669) (lf 134700240994326) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 7674737328758622568468) (lf 123709958095064) (lf 123709958095064)) (lf 3162439)) (node (node (lf 121506572230805) (lf 12214288438) (lf 121506572230805) (lf 121506572230805)) (node (lf 954873085387358340) (lf 1103500669249847366) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 7305658340891777351716) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 125355869642884) (lf 1035953265466703930) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 999889283538255880) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 108863999754288) (lf 2039929) (lf 2039929)) (lf 12214255627))) (node (node (node (lf 352267) (lf 1144037459110920203) (lf 352267) (lf 352267)) (node (lf 417827) (lf 9150593983432754987092) (lf 417827) (lf 417827)) (node (lf 14967087259) (lf 7010510422517748121612) (lf 14967087259) (lf 14967087259)) (lf 3490079)) (node (node (lf 14161240211) (lf 9150404810258172526636) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372703) (lf 134704670638112) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162520133) (lf 882787994900496406) (lf 59930162520133) (lf 59930162520133)) (lf 3375445)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 882782497342062600) (lf 1646665) (lf 1646665)) (node (lf 1144045712428351662) (lf 1071957877390688292) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3441023)) (node (node (lf 8486322024707295297670) (lf 123158187999296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 696403) (lf 108856349163528) (lf 696403) (lf 696403)) (node (lf 2007277) (lf 891817192172601406) (lf 2007277) (lf 2007277)) (lf 475147)))) (node (node (node (node (lf 1106053) (lf 1026926277217255488) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 125357748158536) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 999906875724562440) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203706269886) (lf 7674737355146901635140) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 81605370723245044590002182) (lf 8412535038512355262492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 1144050653250650218) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 8781650055176219508748) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 819742003734659206) (lf 8412616112101741101100) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953567416) (lf 1103490771497566246) (lf 12953567416) (lf 12953567416)) (node (lf 13208400242012121219142) (lf 828755800259641370) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613)) (node (node (lf 2885984291) (lf 12885426234) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013061) (lf 82466593488904) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023651) (lf 891813892429758502) (lf 2023651) (lf 2023651)) (lf 1026906483658555403))) (node (node (node (lf 872488965) (lf 14228185172) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 1026930673317609544) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375923735) (lf 6124985642184786214924) (lf 6375923735) (lf 6375923735)) (lf 3260681)) (node (node (lf 1187857) (lf 7822320292945868685340) (lf 1187857) (lf 1187857)) (node (lf 12953526455) (lf 134704133701640) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018385) (lf 8191102047635353419796) (lf 53332690018385) (lf 53332690018385)) (lf 3277119)) (node (node (lf 1286173) (lf 9371900847131911159852) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 134703329247300) (lf 15235375299) (lf 15235375299)) (node (lf 15504023753) (lf 108856349163552) (lf 15504023753) (lf 15504023753)) (lf 3285391)) (node (node (lf 6778298403) (lf 15435874362) (lf 6778298403) (lf 6778298403)) (node (lf 6375989319) (lf 12348293128) (lf 6375989319) (lf 6375989319)) (node (lf 1040503) (lf 8781623047872106397734) (lf 1040503) (lf 1040503)) (lf 1026915282100977708))) (node (node (node (lf 882795696851353733) (lf 1026937272333533268) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16040452263) (lf 126459138850916) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 693631311650439180) (lf 66526963769417) (lf 66526963769417)) (lf 3277077)) (node (node (lf 3422724115) (lf 8412724189696705167388) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244527) (lf 134700241125398) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 747680004065984534) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 121506572181645) (lf 1116992771199549494) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404100) (lf 1103500669920936016) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941733) (lf 828755800930730020) (lf 1941733) (lf 1941733)) (lf 3187075)) (node (node (lf 3691372583) (lf 1144040757645852730) (lf 3691372583) (lf 3691372583)) (node (lf 12396644407632502259728) (lf 882796790993436680) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924184) (lf 130854232637488) (lf 25233924184) (lf 25233924184)) (lf 1008906378532012043))) (node (node (node (lf 1400971) (lf 1117018059967332363) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 9150611997831264501844) (lf 12282388643) (lf 12282388643)) (node (lf 14161633435) (lf 7010528436916257636364) (lf 14161633435) (lf 14161633435)) (lf 3277089)) (node (node (lf 1946329093) (lf 1008900880973905964) (lf 1946329093) (lf 1946329093)) (node (lf 140200551833775) (lf 1103475378200330276) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603340847750594628) (lf 891813891356016662) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3490133)) (node (node (lf 86441664369572614550798358) (lf 8265096208204882935862) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 48933703852103) (lf 675621309442588680) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973843152) (lf 7674737337554715590692) (lf 15973843152) (lf 15973843152)) (lf 109960223064075)) (node (node (lf 3288637449) (lf 136352327729216) (lf 3288637449) (lf 3288637449)) (node (lf 14295916739) (lf 104465953177608) (lf 14295916739) (lf 14295916739)) (node (lf 1941693) (lf 936856486981271620) (lf 1941693) (lf 1941693)) (lf 125353386082362)))) (node (node (node (node (lf 1597573) (lf 13422878792) (lf 1597573) (lf 1597573)) (node (lf 11068262641749675245580) (lf 139651399532616) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510330671253) (lf 972886377069330440) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 7969930297422576746566) (lf 3227907) (lf 3227907))) (node (node (lf 1433745) (lf 1026906483658801180) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 82471626653704) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 882786895388737556) (lf 6510338079) (lf 6510338079)) (lf 3522869)) (node (node (lf 14564139157) (lf 9371846803936382615596) (lf 14564139157) (lf 14564139157)) (node (lf 5033730115) (lf 1103512761730449446) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 8191120065332397817882) (lf 16040911075) (lf 16040911075)) (lf 3359079)) (node (node (lf 11208532131) (lf 1035933474257109050) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819716) (lf 936831191234035720) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1859763) (lf 999900283486847014) (lf 1859763) (lf 1859763)) (lf 1144000075715018763))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 9372062992111659581512) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856315781142) (lf 7010429357724455305228) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3244301)) (node (node (lf 5435957261) (lf 116558702215196) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 1103472078054785036) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517712) (lf 891813891221798932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408193)) (node (node (lf 15944730714125) (lf 8486529189186280128556) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530236715075) (lf 134705074077790) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876169) (lf 909831583300042784) (lf 1876169) (lf 1876169)) (lf 3359091)) (node (node (lf 6778363941) (lf 1026937269984591930) (lf 6778363941) (lf 6778363941)) (node (lf 14027448519) (lf 118753161641992) (lf 14027448519) (lf 14027448519)) (node (lf 974903) (lf 909828291207708714) (lf 974903) (lf 974903)) (lf 1144008871808172043))) (node (node (node (lf 319495) (lf 1144030862645379156) (lf 319495) (lf 319495)) (node (lf 4362477615) (lf 15435907174) (lf 4362477615) (lf 4362477615)) (node (lf 14564368585) (lf 882782497342226444) (lf 14564368585) (lf 14564368585)) (lf 3162395)) (node (node (lf 10134659219) (lf 9150611967044938924060) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 1103500666028621846) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 6125057705276382412822) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 990895282651873420) (lf 864791191127326774) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6912794691) (lf 666609712007053320) (lf 6912794691) (lf 6912794691)) (node (lf 69826438324327) (lf 936838887815643172) (lf 69826438324327) (lf 69826438324327)) (lf 3416479)) (node (node (lf 56628540137507) (lf 7822320312737077985344) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448521) (lf 999890383049900040) (lf 14027448521) (lf 14027448521)) (node (lf 1121531563521802424) (lf 972885277557686320) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1116992772206690358))) (node (node (node (lf 9887580933094851559428) (lf 1144040758250029158) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 20669939732) (lf 1117009263874359380) (lf 20669939732) (lf 20669939732)) (node (lf 120960373571738) (lf 8191120057635816423436) (lf 120960373571738) (lf 120960373571738)) (lf 3522857)) (node (node (lf 14295408787) (lf 1116987273641410604) (lf 14295408787) (lf 14295408787)) (node (lf 1144019871287656606) (lf 1103486373316771876) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1603340847750348836) (lf 7674728322658879438870) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3424599)) (node (node (lf 12819095703) (lf 9150539923744552026166) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 747678904554258440) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 8191327236412815376420) (lf 974899) (lf 974899)) (lf 774704906874748956)) (node (node (lf 90067113590792198824411146) (lf 8486457142587358347328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 114361557975048) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 936857586492899398) (lf 69826438225983) (lf 69826438225983)) (lf 136348502523962)))) (node (node (node (node (lf 1204363) (lf 1008916277022687304) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 954873079279550536) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 972888576092618760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326211)) (node (node (lf 1695883) (lf 7379562406379015110684) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 134701583253512) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862863) (lf 738671705970737172) (lf 140202833862863) (lf 140202833862863)) (lf 3522871)) (node (node (lf 14497022102) (lf 126455380754476) (lf 14497022102) (lf 14497022102)) (node (lf 13356277955) (lf 134702925594672) (lf 13356277955) (lf 13356277955)) (node (lf 16040911015) (lf 747687700647411744) (lf 16040911015) (lf 16040911015)) (lf 3539303)) (node (node (lf 11476983971) (lf 954873077803057210) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 765696601867108360) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 7305793449980110340134) (lf 2007269) (lf 2007269)) (lf 900814492534374444))) (node (node (node (lf 4630683653) (lf 1106026) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 14227947604) (lf 7449468971) (lf 7449468971)) (node (lf 5973385289) (lf 7674512144379207122956) (lf 5973385289) (lf 5973385289)) (lf 3211535)) (node (node (lf 3288604689) (lf 10469851164) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957843482) (lf 134700106776596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212113) (lf 7305793440084505690132) (lf 123710025212113) (lf 123710025212113)) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 9371981911925203976236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377182403) (lf 1103496271069052996) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 999917870841004064) (lf 61030076604459) (lf 61030076604459)) (lf 3252619)) (node (node (lf 125355869642914) (lf 1144030862041055290) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 101166075904008) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 8781505956480817807402) (lf 17114783975) (lf 17114783975)) (lf 864791188308672523))) (node (node (node (lf 1630343) (lf 1035951068658057312) (lf 1630343) (lf 1630343)) (node (lf 11215908654132681342992) (lf 17046683754) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950553) (lf 828752500785184780) (lf 16711950553) (lf 16711950553)) (lf 3391773)) (node (node (lf 10403111059) (lf 9372062967922403770396) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705567) (lf 16442064928) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007363) (lf 7305658333195195957270) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 2214846487) (lf 8486403093894271664182) (lf 2214846487) (lf 2214846487)) (node (lf 8486430125394151096454) (lf 738667307118723080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584176538181550126) (lf 891813892295540772) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539325)) (node (node (lf 819750800901554310) (lf 900825485704495168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399313) (lf 936842186350477320) (lf 14027399313) (lf 14027399313)) (node (lf 1007725) (lf 972891874627551280) (lf 1007725) (lf 1007725)) (lf 105557411708939))) (node (node (node (lf 95118293049477) (lf 774704901707366428) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239992635415) (lf 1026943867457142880) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 7305766414088694906892) (lf 6510321693) (lf 6510321693)) (lf 3375405)) (node (node (lf 117108525670533) (lf 8265006130714777223212) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581121) (lf 1103500666968145956) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 765696601867157530) (lf 15906676933) (lf 15906676933)) (lf 3375457)) (node (node (lf 53330676293663) (lf 8486529194683838267446) (lf 53330676293663) (lf 53330676293663)) (node (lf 12101460469257547055112) (lf 882786895388639240) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 811091) (lf 101166210220070) (lf 811091) (lf 811091)) (lf 864776894657298443)) (node (node (lf 783720904639398026) (lf 1026926275271098432) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972254741) (lf 882809985133166600) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544365527102) (lf 999913478834339920) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 900825487650652224))))) (node (node (node (node (node (lf 155653) (lf 954868683179196480) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 9372062987713613070400) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544200348022960848916) (lf 909834881834975240) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204243271902) (lf 7969903271426765963326) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 774704907278172292) (lf 774704904928591900) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11437512780695877238806) (lf 1117018059967381604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810589) (lf 8191246158425383026700) (lf 1810589) (lf 1810589)) (lf 3522861)) (node (node (lf 10256632915856606773254) (lf 109962706092076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115624304824) (lf 101166210834470) (lf 106115624304824) (lf 106115624304824)) (node (lf 61029808365639) (lf 6272640667264605274138) (lf 61029808365639) (lf 61029808365639)) (lf 3539297)) (node (node (lf 10625756967207516225552) (lf 1144014369366818870) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119311039013063) (lf 82465519747080) (lf 119311039013063) (lf 119311039013063)) (node (lf 2007267) (lf 1071947978161651750) (lf 2007267) (lf 2007267)) (lf 954848888546885643))) (node (node (node (lf 1597603) (lf 1117002668079775816) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 1008916274808094792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376022087) (lf 5682263784414951669772) (lf 6376022087) (lf 6376022087)) (lf 3178761)) (node (node (lf 1695903) (lf 8486367050803601473564) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 134703462531080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 7231871355800711905300) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 10671595675) (lf 8486457131592242069548) (lf 10671595675) (lf 10671595675)) (node (lf 14161600707) (lf 134705073340464) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 936839987327189024) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539307)) (node (node (lf 1351717) (lf 14227767354) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 90162369658888) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 7969885243834116915238) (lf 991351) (lf 991351)) (lf 954857684640038923))) (node (node (node (lf 11074183301) (lf 17046757502) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 15033253984) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 8781325796003048243212) (lf 53332287332425) (lf 53332287332425)) (lf 3178773)) (node (node (lf 1204243) (lf 954848890023739420) (lf 1204243) (lf 1204243)) (node (lf 105565801250972) (lf 1103472078725873686) (lf 105565801250972) (lf 105565801250972)) (node (lf 123709958095056) (lf 7969885233938512265236) (lf 123709958095056) (lf 123709958095056)) (lf 3227975)) (node (node (lf 103914386186381) (lf 1026920777309962294) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 1103503967784779846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742821) (lf 7674593222366639472676) (lf 7315742821) (lf 7315742821)) (lf 3473785)) (node (node (lf 1368103) (lf 125351439925306) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 765703198936973320) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 111063023042608) (lf 206716307161176) (lf 206716307161176)) (lf 954863185621057590))) (node (node (node (lf 614411) (lf 1035953267681312868) (lf 614411) (lf 614411)) (node (lf 417811) (lf 9371954912317672259668) (lf 417811) (lf 417811)) (node (lf 14967005387) (lf 7305658327697637818380) (lf 14967005387) (lf 14967005387)) (lf 3178785)) (node (node (lf 1220629) (lf 900814488306401324) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 118755510911008) (lf 140200686117047) (lf 140200686117047)) (node (lf 59930162520101) (lf 891795194289455126) (lf 59930162520101) (lf 59930162520101)) (lf 3391829)) (node (node (lf 4228112407) (lf 12214681654) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 891789696731021320) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958125) (lf 7969849213937586257956) (lf 1958125) (lf 1958125)) (lf 3506559)) (node (node (lf 3288653861) (lf 125357211287616) (lf 3288653861) (lf 3288653861)) (node (lf 680003) (lf 114354578391048) (lf 680003) (lf 680003)) (node (lf 2007261) (lf 909831590682116158) (lf 2007261) (lf 2007261)) (lf 1138746)))) (node (node (node (node (lf 1138821) (lf 1116998269764829248) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 126457259802696) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 1071964470836232200) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371))) (node (node (lf 1187979) (lf 9150404801462079504412) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 134700106678280) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 7231817312605183361044) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 12416376981) (lf 8486403088396713525292) (lf 12416376981) (lf 12416376981)) (node (lf 12953551032) (lf 1103496269055787046) (lf 12953551032) (lf 12953551032)) (node (lf 13208400242012121219110) (lf 7010528444612839030810) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)) (node (node (lf 2886000675) (lf 954868679756480570) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 101165136265224) (lf 14027399365) (lf 14027399365)) (node (lf 2023635) (lf 909828290939273254) (lf 2023635) (lf 2023635)) (lf 85769020735499))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 9150611991234194735176) (lf 1433647) (lf 1433647)) (node (lf 7986733079) (lf 6272559594774731063308) (lf 7986733079) (lf 7986733079)) (lf 3326217)) (node (node (lf 1140957193) (lf 8265042150715703230492) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184567) (lf 134704670638088) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018337) (lf 882786895388868628) (lf 53332690018337) (lf 53332690018337)) (lf 3309887)) (node (node (lf 18143888236565) (lf 8412724198492798189612) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 134703463465030) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 107764488110112) (lf 2040039) (lf 2040039)) (lf 3309935)) (node (node (lf 368677) (lf 868410) (lf 368677) (lf 368677)) (node (lf 7449731143) (lf 107756703186952) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 101166478655530) (lf 8523800631) (lf 8523800631)) (lf 1026915279751708683))) (node (node (node (lf 1105927) (lf 1026937269984591883) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 15301689444) (lf 16040583343) (lf 16040583343)) (node (lf 123709622493385) (lf 7231817308207136849932) (lf 123709622493385) (lf 123709622493385)) (lf 3162391)) (node (node (lf 5570207763) (lf 1008892085552283676) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956091) (lf 1103489670912180246) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 82466593570838) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 846763051944411276) (lf 105565330604086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 1103503968455868496) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 7969759141945038684196) (lf 1941677) (lf 1941677)) (lf 3219847)) (node (node (lf 6912598055) (lf 136347495776314) (lf 6912598055) (lf 6912598055)) (node (lf 1513254010252492816) (lf 891803990382395400) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130777) (lf 972881979022753840) (lf 16712130777) (lf 16712130777)) (lf 1026920779659116598))) (node (node (node (lf 1663115) (lf 1144039658738401380) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 9371972926716181774420) (lf 12282388627) (lf 12282388627)) (node (lf 122060556353738) (lf 7305676342096147333132) (lf 122060556353738) (lf 122060556353738)) (lf 3293473)) (node (node (lf 5704491029) (lf 1026915279751823404) (lf 5704491029) (lf 5704491029)) (node (lf 140200551833759) (lf 134701180649508) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603340847750594596) (lf 972878684648833046) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3539285)) (node (node (lf 10671579287) (lf 8412670160794827784246) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 693635708220506120) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007735) (lf 7969885242734605287460) (lf 1007735) (lf 1007735)) (lf 1105931)) (node (node (lf 162730942447652) (lf 139650862661696) (lf 162730942447652) (lf 162730942447652)) (node (lf 14295916691) (lf 107764488110088) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 972885284000301124) (lf 1810621) (lf 1810621)) (lf 125351036928011)))) (node (node (node (node (lf 1204359) (lf 954873081225707592) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786292772) (lf 8265096218100487585864) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406084) (lf 999907975236206600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 8191327255104513048646) (lf 3260675) (lf 3260675))) (node (node (lf 1695889) (lf 85769020981276) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 16441933832) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321423) (lf 891794094777696276) (lf 15101321423) (lf 15101321423)) (lf 3359031)) (node (node (lf 12349259924) (lf 116559775957036) (lf 12349259924) (lf 12349259924)) (node (lf 5570601027) (lf 134701583302698) (lf 5570601027) (lf 5570601027)) (node (lf 15504007335) (lf 909828290133966874) (lf 15504007335) (lf 15504007335)) (lf 3408231)) (node (node (lf 11476967587) (lf 105560230330426) (lf 11476967587) (lf 11476967587)) (node (lf 1486230763019452426) (lf 972859988789870600) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1728691) (lf 1071957877524906022) (lf 1728691) (lf 1728691)) (lf 819749693805658123))) (node (node (node (lf 2483134469) (lf 15301959780) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (node (lf 12618104419557378146326) (lf 7231790286609372577804) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3260685)) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 1103475376589717516) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517664) (lf 936849887495585812) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440961)) (node (node (lf 18143888187405) (lf 9150611975841031946284) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1103500668712976446) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040009) (lf 972881979022753824) (lf 2040009) (lf 2040009)) (lf 3391859)) (node (node (lf 125905692565667) (lf 1035944469373550650) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 122052099178504) (lf 14966989007) (lf 14966989007)) (node (lf 17114800375) (lf 999900283755282474) (lf 17114800375) (lf 17114800375)) (lf 100064618299446))) (node (node (node (lf 581639) (lf 1144030862041055243) (lf 581639) (lf 581639)) (node (lf 4362477613) (lf 136354877866086) (lf 4362477613) (lf 4362477613)) (node (lf 16711885013) (lf 891789696731185164) (lf 16711885013) (lf 16711885013)) (lf 3195163)) (node (node (lf 10403094675) (lf 9371972895929856196636) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956079) (lf 1103503964563554326) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913024067) (lf 7305649325995941199894) (lf 6913024067) (lf 6913024067)) (lf 3293515)) (node (node (lf 990895282651824268) (lf 9150449851752004452406) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6912860231) (lf 675616911396012040) (lf 6912860231) (lf 6912860231)) (node (lf 61030076833839) (lf 972867685371478052) (lf 61030076833839) (lf 61030076833839)) (lf 3441021)) (node (node (lf 56628540203047) (lf 8265042170506912530496) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206735) (lf 93461709930504) (lf 15101206735) (lf 15101206735)) (node (lf 1040507) (lf 999906875724562480) (lf 1040507) (lf 1040507)) (lf 1144014369970962486))) (node (node (node (lf 9887652990688889487364) (lf 136347495776267) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 169328146415636) (lf 1144030862041235540) (lf 169328146415636) (lf 169328146415636)) (node (lf 122059885199514) (lf 891789696731316236) (lf 122059885199514) (lf 122059885199514)) (lf 3244331)) (node (node (lf 10537312389) (lf 1144008871808286764) (lf 10537312389) (lf 10537312389)) (node (lf 1144019871287591070) (lf 1103489671851704356) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789637) (lf 7674737329858134196246) (lf 15369789637) (lf 15369789637)) (lf 3490135)) (node (node (lf 14966579351) (lf 8412724203990356328502) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 81367081844744) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007715) (lf 8781623046772594769956) (lf 1007715) (lf 1007715)) (lf 774704900767711243)) (node (node (lf 90068884478223274941366282) (lf 9150539929242110165056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 118759604551688) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902529118) (lf 972886383511928902) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 136347495383051)))) (node (node (node (node (lf 1335435) (lf 1026930675263766600) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 9150539933640156676168) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002018649834291348) (lf 972891874627551240) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3350935)) (node (node (lf 1302663) (lf 105563585773596) (lf 1302663) (lf 1302663)) (node (lf 135802505322647) (lf 16442064904) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862815) (lf 7305649324896429572116) (lf 140202833862815) (lf 140202833862815)) (lf 3359035)) (node (node (lf 14497022100) (lf 11543593004) (lf 14497022100) (lf 14497022100)) (node (lf 13624713411) (lf 134703328297008) (lf 13624713411) (lf 13624713411)) (node (lf 16577781959) (lf 90163174998048) (lf 16577781959) (lf 16577781959)) (lf 3359083)) (node (node (lf 12013854883) (lf 1008916274136809530) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 84665616777224) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 7674728331454972461094) (lf 2007253) (lf 2007253)) (lf 11543830572))) (node (node (node (lf 4630814725) (lf 868363) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (node (lf 8120901717) (lf 7969660049559096819724) (lf 8120901717) (lf 8120901717)) (lf 3244303)) (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (node (lf 11585104749883086422042) (lf 1103486372243030036) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025179345) (lf 7674728321559367811092) (lf 123710025179345) (lf 123710025179345)) (lf 3195205)) (node (node (lf 10478164982626875768844) (lf 1116987273641803820) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125908377215173) (lf 1103500669115629636) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609002) (lf 1071975465952673824) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 1026943867054456890) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 891802890870751240) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 7969885246033140170794) (lf 17114783927) (lf 17114783927)) (lf 900819990092513334))) (node (node (node (lf 9740205138888510980100) (lf 123154362876000) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 7969732107153134878732) (lf 16711885001) (lf 16711885001)) (lf 3440925)) (node (node (lf 12013723795) (lf 7379517379178834346028) (lf 12013723795) (lf 12013723795)) (node (lf 96111964126363120197550110) (lf 16443179040) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 7674593214670058078230) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 4228128799) (lf 116560447045686) (lf 4228128799) (lf 4228128799)) (node (lf 1035937878814244998) (lf 747674506507681800) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718439) (lf 909828290805055524) (lf 17114718439) (lf 17114718439)) (lf 3359103)) (node (node (lf 1035923583015338118) (lf 9150485886046581620800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206673) (lf 972870983906312200) (lf 15101206673) (lf 15101206673)) (node (lf 1007709) (lf 999917870841004080) (lf 1007709) (lf 1007709)) (lf 109960223064122))) (node (node (node (lf 6346382602072256233604) (lf 94568469331996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 9150612004428334268512) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 7453340366678639755276) (lf 6241820701) (lf 6241820701)) (lf 3391789)) (node (node (lf 954848892909928580) (lf 8412580083304722071596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356162593) (lf 972867687720615972) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676901) (lf 882790193923620890) (lf 15906676901) (lf 15906676901)) (lf 3408225)) (node (node (lf 53330676293661) (lf 1026920777712959542) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039095304) (lf 891794094777597960) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 811059) (lf 891803990382477350) (lf 811059) (lf 811059)) (lf 900805696441352220)) (node (node (lf 95669055742090) (lf 9371972915721065496640) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132995510293) (lf 891817184522125320) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310388959) (lf 999917876880851032) (lf 140204310388959) (lf 140204310388959)) (lf 900825483422728203))))) (node (node (node (node (node (lf 548875) (lf 954868679756480523) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 116561655005256) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200349672429617172) (lf 936856480001851400) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140204243271870) (lf 8191327250706466537534) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 139275) (lf 9150359765465805717532) (lf 139275) (lf 139275)) (node (lf 11437512784544503480342) (lf 1144039658134257764) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305045) (lf 8781541968785162420236) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 12282159251) (lf 7822320301741961707564) (lf 12282159251) (lf 12282159251)) (node (lf 106115624304824) (lf 1103486373450989606) (lf 106115624304824) (lf 106115624304824)) (node (lf 56631493189671) (lf 828753601236353050) (lf 56631493189671) (lf 56631493189671)) (lf 3375461)) (node (node (lf 1335331) (lf 9372062982216054931510) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 738672804676943880) (lf 14027399367) (lf 14027399367)) (node (lf 2007251) (lf 855785095410728998) (lf 2007251) (lf 2007251)) (lf 1008892084880637963))) (node (node (node (lf 7158066364012550996100) (lf 1144024265575612488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 9150593976835685220424) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6376022039) (lf 666609712812425228) (lf 6376022039) (lf 6376022039)) (lf 3211529)) (node (node (lf 1695919) (lf 9150449837458353291292) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 108859906113544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690051161) (lf 7305658332095684329492) (lf 53332690051161) (lf 53332690051161)) (lf 3522875)) (node (node (lf 10537361555) (lf 954857686116761644) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 134706147213360) (lf 15235342531) (lf 15235342531)) (node (lf 1892581) (lf 972868784883023904) (lf 1892581) (lf 1892581)) (lf 3162479)) (node (node (lf 303139) (lf 15033172026) (lf 303139) (lf 303139)) (node (lf 6375989323) (lf 91262015504392) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 7969930279830390702118) (lf 8121147447) (lf 8121147447)) (lf 1008900880973791243))) (node (node (node (lf 13221666949) (lf 17046790270) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 6125012663782550487052) (lf 66526963769429) (lf 66526963769429)) (lf 3195157)) (node (node (lf 1543675923) (lf 9150539909450900865052) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1103473178237517846) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 7969930269934786052116) (lf 123709958062288) (lf 123709958062288)) (lf 3260743)) (node (node (lf 121506572230797) (lf 1035927976698921014) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670170696942895236) (lf 1103512763877933126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 7969741127546529169444) (lf 7315742765) (lf 7315742765)) (lf 3506553)) (node (node (lf 3691307043) (lf 1144039658134208570) (lf 3691307043) (lf 3691307043)) (node (lf 53331750412361) (lf 101166210138120) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924214) (lf 114361557975088) (lf 25233924214) (lf 25233924214)) (lf 954863182198259723))) (node (node (node (lf 1155211) (lf 125353386131556) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 8486529211176512684116) (lf 3959873587) (lf 3959873587)) (node (lf 14967005339) (lf 8191102043237306908684) (lf 14967005339) (lf 14967005339)) (lf 3211553)) (node (node (lf 1946329107) (lf 11543199788) (lf 1946329107) (lf 1946329107)) (node (lf 140200686117039) (lf 134705073340448) (lf 140200686117039) (lf 140200686117039)) (node (lf 55531981545509) (lf 999881586956959766) (lf 55531981545509) (lf 55531981545509)) (lf 3424597)) (node (node (lf 6375596055) (lf 136351656640566) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 936825693675814920) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958097) (lf 7305793448880598712356) (lf 1958097) (lf 1958097)) (lf 3539327)) (node (node (lf 2617548809) (lf 126456722931776) (lf 2617548809) (lf 2617548809)) (node (lf 679955) (lf 118753161773064) (lf 679955) (lf 679955)) (node (lf 2007229) (lf 972881985465417790) (lf 2007229) (lf 2007229)) (lf 116557292929082)))) (node (node (node (node (lf 1204357) (lf 1144019867529101376) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 13422641224) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237829) (lf 909835981346619400) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 7969930296323065118788) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 900805692213379100) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 81372115009544) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338127) (lf 7305604288900155785236) (lf 6510338127) (lf 6510338127)) (lf 3473717)) (node (node (lf 14563860629) (lf 900814490588217388) (lf 14563860629) (lf 14563860629)) (node (lf 1597507) (lf 1103500667102363686) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 7453250302382673575962) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506533)) (node (node (lf 3422871587) (lf 1008911876090232890) (lf 3422871587) (lf 3422871587)) (node (lf 14564270277) (lf 882787994900283400) (lf 14564270277) (lf 14564270277)) (node (lf 2023603) (lf 936849888703545382) (lf 2023603) (lf 2023603)) (lf 1116978478555529244))) (node (node (node (lf 2483101701) (lf 15033171979) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 9371981927318366765128) (lf 3288719403) (lf 3288719403)) (node (lf 7986536471) (lf 666609713886167052) (lf 7986536471) (lf 7986536471)) (lf 3178765)) (node (node (lf 2214731789) (lf 8412616103305648078876) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 134705073340424) (lf 16711622839) (lf 16711622839)) (node (lf 53332689952801) (lf 891794094777827348) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 18143888236557) (lf 9150593961442522431532) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 134704134553680) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 108863999754272) (lf 1892553) (lf 1892553)) (lf 3342703)) (node (node (lf 6778363941) (lf 16643981370) (lf 6778363941) (lf 6778363941)) (node (lf 7449862223) (lf 108856349032456) (lf 7449862223) (lf 7449862223)) (node (lf 974951) (lf 909820588183650346) (lf 974951) (lf 974951)) (lf 1116987274916986924))) (node (node (node (lf 73735) (lf 1035944471588290644) (lf 73735) (lf 73735)) (node (lf 1071961176664260774) (lf 136354743648356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101272277) (lf 7305604284502109274124) (lf 15101272277) (lf 15101272277)) (lf 3227927)) (node (node (lf 1812127763) (lf 9150593952646429409308) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211759) (lf 1103490770423824406) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 972859988789952534) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 990878240020267148) (lf 8412580088802280210486) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5302198343) (lf 1103503968992739416) (lf 5302198343) (lf 5302198343)) (node (lf 15906676909) (lf 101166076002340) (lf 15906676909) (lf 15906676909)) (lf 3375485)) (node (node (lf 6912663591) (lf 1144050653250650170) (lf 6912663591) (lf 6912663591)) (node (lf 1513262256791076880) (lf 936839987327189000) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130745) (lf 891820483057057840) (lf 16712130745) (lf 16712130745)) (lf 1026920777309929483))) (node (node (node (lf 1155085) (lf 1144039658134208523) (lf 1155085) (lf 1155085)) (node (lf 100067571941522) (lf 1035944469642133588) (lf 100067571941522) (lf 100067571941522)) (node (lf 122060556353690) (lf 7453250294686092181516) (lf 122060556353690) (lf 122060556353690)) (lf 3309863)) (node (node (lf 5704425477) (lf 1035922479140782124) (lf 5704425477) (lf 5704425477)) (node (lf 864796144030826654) (lf 134702523777060) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 999900282413105174) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359063)) (node (node (lf 12819095707) (lf 8486457137089800208438) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 81366008102920) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 7969903257133114802212) (lf 974947) (lf 974947)) (lf 123154362793995)) (node (node (lf 1400875) (lf 8265096213702441074752) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 108863999754248) (lf 1728707) (lf 1728707)) (node (lf 134156258083004) (lf 999906881764573252) (lf 134156258083004) (lf 134156258083004)) (lf 126452897726522)))) (node (node (node (node (lf 1335431) (lf 954873077803057163) (lf 1335431) (lf 1335431)) (node (lf 11068532857727317475340) (lf 8412670170690432434248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406036) (lf 1071965570347876360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3285391) (lf 8781623067663315697738) (lf 3285391) (lf 3285391))) (node (node (lf 1302667) (lf 1116978477548388380) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 134701180551176) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114603743) (lf 936830091722489876) (lf 17114603743) (lf 17114603743)) (lf 3408183)) (node (node (lf 14496743572) (lf 123156845821996) (lf 14496743572) (lf 14496743572)) (node (lf 5033746499) (lf 1103512761998884906) (lf 5033746499) (lf 5033746499)) (node (lf 16577847527) (lf 7453340374375221149722) (lf 16577847527) (lf 16577847527)) (lf 3424615)) (node (node (lf 12013838499) (lf 1116998268757737530) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 999881586956746760) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108019663920054450) (lf 7969849215037097885734) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94561892663307))) (node (node (node (lf 4630618117) (lf 15436144742) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 7305577262904345001996) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 134699570036748) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944728738332016672) (lf 7453340371076686266388) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3506497)) (node (node (lf 51129505521685) (lf 9371972904725949218860) (lf 51129505521685) (lf 51129505521685)) (node (lf 11953868501719538221060) (lf 1103503967247908926) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136354878750920) (lf 972886377069330464) (lf 136354878750920) (lf 136354878750920)) (lf 3506547)) (node (node (lf 125905692565637) (lf 116555346772026) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 765702099425329160) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 7969849217236121141290) (lf 16712130791) (lf 16712130791)) (lf 100059450884107))) (node (node (node (lf 1237127) (lf 1026943869403299936) (lf 1237127) (lf 1237127)) (node (lf 3288702993) (lf 139653412798566) (lf 3288702993) (lf 3288702993)) (node (lf 136904298930377) (lf 936825693675978764) (lf 136904298930377) (lf 136904298930377)) (lf 3277083)) (node (node (lf 12013707411) (lf 1035913683316555804) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956063) (lf 1103486372645683226) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 7674584207470803320854) (lf 15369789635) (lf 15369789635)) (lf 3342667)) (node (node (lf 1302559) (lf 109963377180726) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 693631310173929480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 855785095276511268) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473789)) (node (node (lf 88859811120685952352403462) (lf 8412616123096857378880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206729) (lf 101166478606344) (lf 15101206729) (lf 15101206729)) (node (lf 1007723) (lf 936857579513495600) (lf 1007723) (lf 1007723)) (lf 1144014369366392843))) (node (node (node (lf 86321394720901) (lf 139646433312779) (lf 86321394720901) (lf 86321394720901)) (node (lf 20669825044) (lf 9372062998708729348180) (lf 20669825044) (lf 20669825044)) (node (lf 1810525) (lf 972854491231944716) (lf 1810525) (lf 1810525)) (lf 3309867)) (node (node (lf 14295474325) (lf 105564659515436) (lf 14295474325) (lf 14295474325)) (node (lf 9371810785588483047582) (lf 1103490771363348516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789605) (lf 8191246163922941165590) (lf 15369789605) (lf 15369789605)) (lf 3178845)) (node (node (lf 14966841503) (lf 8486511180285328752694) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 101165002031112) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007699) (lf 765703199339659302) (lf 1007699) (lf 1007699)) (lf 819740903148535836)) (node (node (lf 96218878664867) (lf 9371900858127027437632) (lf 96218878664867) (lf 96218878664867)) (node (lf 51132995624981) (lf 122058139484168) (lf 51132995624981) (lf 51132995624981)) (node (lf 14093884496544902529086) (lf 999907981276201030) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 139647037456442)))) (node (node (node (node (lf 1597579) (lf 1035937874518523976) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 9371900862525073948744) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376071239) (lf 999917870841004040) (lf 6376071239) (lf 6376071239)) (lf 3449251)) (node (node (lf 1433735) (lf 7822284264148849655836) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 16443179016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587343) (lf 7674584206371291693076) (lf 17114587343) (lf 17114587343)) (lf 3391803)) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 134703462531120) (lf 14161584323) (lf 14161584323)) (node (lf 16577781927) (lf 91262686642208) (lf 16577781927) (lf 16577781927)) (lf 3391851)) (node (node (lf 15235080355) (lf 109958276907066) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 882790193923571720) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 7969876236634862157862) (lf 2023543) (lf 2023543)) (lf 11543085067))) (node (node (node (lf 10000375941) (lf 1138794) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (node (lf 6510288969) (lf 8191020978444014092300) (lf 6510288969) (lf 6510288969)) (lf 3260687)) (node (node (lf 5436219409) (lf 139648446742556) (lf 5436219409) (lf 5436219409)) (node (lf 12953559213) (lf 1103490770289606676) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961617) (lf 7969876226739257507860) (lf 123709890961617) (lf 123709890961617)) (lf 3227973)) (node (node (lf 86322065875085) (lf 9372062976718496792620) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 1103503967650562116) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288167125515646877738) (lf 6272640672762163413028) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249)) (node (node (lf 125355399856260) (lf 123152416636986) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 936838887815544840) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 104465953177648) (lf 16577781943) (lf 16577781943)) (lf 12214255623))) (node (node (node (lf 106507) (lf 123152416636939) (lf 106507) (lf 106507)) (node (lf 450611) (lf 8412724220483030745172) (lf 450611) (lf 450611)) (node (lf 1117015867454554312) (lf 6272640659568023879692) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3490077)) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (node (lf 96114251527134608856825886) (lf 134702925594656) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1035953273856082082) (lf 7969741119849947774998) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3260753)) (node (node (lf 6375612447) (lf 123157516910646) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177416278150) (lf 765688905285599240) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718415) (lf 936849888569327652) (lf 17114718415) (lf 17114718415)) (lf 3383707)) (node (node (lf 1035927981061849222) (lf 9371846814931498893376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1008921229322158224) (lf 12348424200) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 893021) (lf 1071975465952673840) (lf 893021) (lf 893021)) (lf 109955995090955))) (node (node (node (lf 702640716170477700) (lf 7822194192156302082076) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437260579116744491030) (lf 1117015860944126048) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1567305453124878364) (lf 7969849200743446724620) (lf 1567305453124878364) (lf 1567305453124878364)) (lf 3440941)) (node (node (lf 1237015) (lf 8486367059599694495788) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 1103503965503078436) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 891797393312579610) (lf 15369543845) (lf 15369543845)) (lf 3440993)) (node (node (lf 53330676293649) (lf 9371972910223507357750) (lf 53330676293649) (lf 53330676293649)) (node (lf 114912455614661) (lf 936830091722391560) (lf 114912455614661) (lf 114912455614661)) (node (lf 679987) (lf 909818389160394790) (lf 679987) (lf 679987)) (lf 10470088732)) (node (node (lf 94569476931722) (lf 9150620994035402981440) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544200349672429731908) (lf 972881979022753800) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310388927) (lf 1071975470918910040) (lf 140204310388927) (lf 140204310388927)) (lf 12885426183))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 123158724870216) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 972885277557686280) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204243140798) (lf 8781623061066245931070) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 647199) (lf 100066027552796) (lf 647199) (lf 647199)) (node (lf 105015777091763) (lf 9372063008604333998182) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101304989) (lf 8781559983183671934988) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 12282224791) (lf 8265042159511796252716) (lf 12282224791) (lf 12282224791)) (node (lf 12953567420) (lf 1103489671985922086) (lf 12953567420) (lf 12953567420)) (node (lf 61029808136231) (lf 765696602269892634) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 2617548835) (lf 900825483422728250) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 747680004065902600) (lf 14564270279) (lf 14564270279)) (node (lf 2007219) (lf 882806693175001126) (lf 2007219) (lf 2007219)) (lf 1026906486007955484))) (node (node (node (lf 1089541) (lf 1144024264971190283) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 9371954905720602493000) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5570617367) (lf 6051198665889813790732) (lf 5570617367) (lf 5570617367)) (lf 3227913)) (node (node (lf 7600842271574581133446) (lf 109961632350236) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 134703730999304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690051105) (lf 7674593213570546450452) (lf 53332690051105) (lf 53332690051105)) (lf 3162431)) (node (node (lf 711654513434574986) (lf 9150539918246993887276) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 134702926594110) (lf 14161633475) (lf 14161633475)) (node (lf 16711999717) (lf 999890383049900064) (lf 16711999717) (lf 16711999717)) (lf 3244399)) (node (node (lf 3020202019) (lf 15301640250) (lf 3020202019) (lf 3020202019)) (node (lf 7449731147) (lf 3221487624) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 8191327237512327004198) (lf 8523800679) (lf 8523800679)) (lf 1026915279751708679))) (node (node (node (lf 13221798021) (lf 1008922873824018516) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 139653010145376) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 6272586616372495335436) (lf 66526426865737) (lf 66526426865737)) (lf 3227925)) (node (node (lf 1812111379) (lf 9371900838335818137628) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 747680009770287126) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709823844560) (lf 8191327227616722354196) (lf 123709823844560) (lf 123709823844560)) (lf 3342663)) (node (node (lf 103914386137229) (lf 100062672142390) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276495052932) (lf 1103512764146368586) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 765702099828031524) (lf 7315693613) (lf 7315693613)) (lf 3539321)) (node (node (lf 6912532515) (lf 1117019159478976570) (lf 6912532515) (lf 6912532515)) (node (lf 53331750363153) (lf 855775192826560520) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161176) (lf 118759604551728) (lf 206716307161176) (lf 206716307161176)) (lf 1008906381149601846))) (node (node (node (lf 1269899) (lf 1117018060974129252) (lf 1269899) (lf 1269899)) (node (lf 3691405347) (lf 1026937270387376212) (lf 3691405347) (lf 3691405347)) (node (lf 14966939803) (lf 828755799320117260) (lf 14966939803) (lf 14966939803)) (lf 3244321)) (node (node (lf 5704425491) (lf 954857684640153644) (lf 5704425491) (lf 5704425491)) (node (lf 140200686117023) (lf 1103473179177041956) (lf 140200686117023) (lf 140200686117023)) (node (lf 59930162274341) (lf 855785094336987158) (lf 59930162274341) (lf 59930162274341)) (lf 3473749)) (node (node (lf 6375858207) (lf 139650191573046) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 972854491231649800) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941713) (lf 7674728330355460833316) (lf 1941713) (lf 1941713)) (lf 9060171787)) (node (node (lf 3288653833) (lf 12885770304) (lf 3288653833) (lf 3288653833)) (node (lf 1745107) (lf 122052099309576) (lf 1745107) (lf 1745107)) (node (lf 1941725) (lf 891820490707484740) (lf 1941725) (lf 1941725)) (lf 116553870163979)))) (node (node (node (node (lf 1335429) (lf 1144019866924613643) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 136352864600136) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307415701) (lf 936857579513495560) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 8781623064364780814404) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 10469457948) (lf 1302673) (lf 1302673)) (node (lf 135802505339063) (lf 134700240912392) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523620447) (lf 7674539170375017906196) (lf 8523620447) (lf 8523620447)) (lf 3506485)) (node (node (lf 14564139159) (lf 9150485875051465343020) (lf 14564139159) (lf 14564139159)) (node (lf 4765294659) (lf 1103503965637296166) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012120989734) (lf 7674611231267590848538) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539301)) (node (node (lf 6644097059) (lf 1026926274868150330) (lf 6644097059) (lf 6644097059)) (node (lf 14564335817) (lf 891795194289242120) (lf 14564335817) (lf 14564335817)) (node (lf 1859795) (lf 972878685722574886) (lf 1859795) (lf 1859795)) (lf 1144000076319801372))) (node (node (node (lf 4630585349) (lf 15301927012) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 1117002666804592712) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856315781190) (lf 828743704692031500) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3195149)) (node (node (lf 3288473613) (lf 9150485866255372320796) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 1103463281961631756) (lf 16711688377) (lf 16711688377)) (node (lf 53332287299617) (lf 882806691967041556) (lf 53332287299617) (lf 53332287299617)) (lf 3375425)) (node (node (lf 51129505521691) (lf 9371954890327439704108) (lf 51129505521691) (lf 51129505521691)) (node (lf 46734143692867) (lf 134704671424600) (lf 46734143692867) (lf 46734143692867)) (node (lf 2040037) (lf 111063023042592) (lf 2040037) (lf 2040037)) (lf 3482023)) (node (node (lf 827429) (lf 17046683706) (lf 827429) (lf 827429)) (node (lf 14027448523) (lf 114354578259976) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 972870983906361386) (lf 7986798647) (lf 7986798647)) (lf 1144008872412823596))) (node (node (node (lf 188423) (lf 1117009264881107028) (lf 188423) (lf 188423)) (node (lf 3288719405) (lf 139653278580836) (lf 3288719405) (lf 3288719405)) (node (lf 136903762026697) (lf 7674539165976971395084) (lf 136903762026697) (lf 136903762026697)) (lf 3277079)) (node (node (lf 5570224147) (lf 1026906484061798428) (lf 5570224147) (lf 5570224147)) (node (lf 35738356211743) (lf 1103496267982045206) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 999881586956828694) (lf 6778806339) (lf 6778806339)) (lf 3195211)) (node (node (lf 990895282651873428) (lf 8486367065097252634678) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6912811079) (lf 1103512765085892696) (lf 6912811079) (lf 6912811079)) (node (lf 1957999) (lf 891802890870849572) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 30239724199971) (lf 109964048269376) (lf 30239724199971) (lf 30239724199971)) (node (lf 12396644407632502259728) (lf 972868784883023880) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16711884985) (lf 936856480001851440) (lf 16711884985) (lf 16711884985)) (lf 1035927978913873974))) (node (node (node (lf 80999653353768227677749252) (lf 1117019160485757030) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669939748) (lf 9150621005030519259220) (lf 20669939748) (lf 20669939748)) (node (lf 122060556288154) (lf 7969759128750899150860) (lf 122060556288154) (lf 122060556288154)) (lf 3457321)) (node (node (lf 10182981046450943836164) (lf 94565114003500) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1144019871287656622) (lf 101166076616740) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13134568224772871192612) (lf 7305793441184017317910) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408215)) (node (node (lf 14966579355) (lf 954863183674900534) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 738671705165299720) (lf 48933703852101) (lf 48933703852101)) (node (lf 974931) (lf 7969930278730879074340) (lf 974931) (lf 974931)) (lf 136348502523915)) (node (node (lf 58827831877675) (lf 8412670166292385923136) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728659) (lf 111063023042568) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 909835988728627270) (lf 2089087) (lf 2089087)) (lf 7114014731)))) (node (node (node (node (lf 1597575) (lf 1008916276754251848) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786243596) (lf 8486457146985404858440) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9002984002601856041108) (lf 936859778536783880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3318163)) (node (node (lf 1433739) (lf 1144000075715264540) (lf 1433739) (lf 1433739)) (node (lf 100617327796375) (lf 134701314785288) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 6125057704176870785044) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 118759605059732) (lf 125355869110316) (lf 118759605059732) (lf 118759605059732)) (node (lf 6644359235) (lf 16443179056) (lf 6644359235) (lf 6644359235)) (node (lf 16040911047) (lf 7969885237237047148570) (lf 16040911047) (lf 16040911047)) (lf 3457383)) (node (node (lf 15235063971) (lf 13422362682) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 84664543035400) (lf 113263322349706) (lf 113263322349706)) (node (lf 2040053) (lf 8191210143922015158310) (lf 2040053) (lf 2040053)) (lf 864785690750451723))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 6510288981) (lf 7453151215494289850380) (lf 6510288981) (lf 6510288981)) (lf 3162383)) (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909018) (lf 1103490769752735756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944727638820388896) (lf 7969849205141493235732) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522881)) (node (node (lf 10478164982626875817996) (lf 9150620983040286703660) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953940559313576148996) (lf 1103490773510832196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030211084387) (lf 999907975236206624) (lf 61030211084387) (lf 61030211084387)) (lf 3539315)) (node (node (lf 94569074278532) (lf 1117009263874179130) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 90163174998024) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 8191210146121038413866) (lf 16712130743) (lf 16712130743)) (lf 864791193073483830))) (node (node (node (lf 1368199) (lf 1026943867054456843) (lf 1368199) (lf 1368199)) (node (lf 4362477585) (lf 16643981418) (lf 4362477585) (lf 4362477585)) (node (lf 15101272265) (lf 6125057699778824273932) (lf 15101272265) (lf 15101272265)) (lf 3375389)) (node (node (lf 14161191059) (lf 1116978477548781596) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 134701314785312) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 828753600967917590) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 2214846491) (lf 8265042165009354391606) (lf 2214846491) (lf 2214846491)) (node (lf 927851487757353094) (lf 76967961526280) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503584176538449985582) (lf 882806693040783396) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3506557)) (node (node (lf 127005338427555) (lf 8486403099391829803072) (lf 127005338427555) (lf 127005338427555)) (node (lf 123709085524113) (lf 882798990016725000) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007675) (lf 972886377069330480) (lf 1007675) (lf 1007675)) (lf 105562176487482))) (node (node (node (lf 95118293082253) (lf 1144050653854679160) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 8486529217773582450784) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 909828289194442764) (lf 6510321749) (lf 6510321749)) (lf 3326251)) (node (node (lf 14295408773) (lf 7822284272944942678060) (lf 14295408773) (lf 14295408773)) (node (lf 1144019320927797406) (lf 1103496268921569316) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 125909316706469) (lf 8191327228716233981974) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)) (node (node (lf 53328528793629) (lf 9150593966940080570422) (lf 53328528793629) (lf 53328528793629)) (node (lf 12101460473106039095364) (lf 855765297221763080) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1007667) (lf 828755801064947750) (lf 1007667) (lf 1007667)) (lf 85765799510027)) (node (node (lf 783720904639398026) (lf 9150593972437638709312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51133264076869) (lf 130854232637448) (lf 51133264076869) (lf 51133264076869)) (node (lf 14093884496544902398014) (lf 1071967774337515594) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 139646432919563)))) (node (node (node (node (lf 1335443) (lf 109960223342664) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 8412724213885960978504) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376071191) (lf 1071975465952673800) (lf 6376071191) (lf 6376071191)) (lf 3547567)) (node (node (lf 1695879) (lf 8265006121918684200988) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 134702925594632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587295) (lf 747678905225494548) (lf 17114587295) (lf 17114587295)) (lf 3440955)) (node (node (lf 10404098780955983101962) (lf 139649520484396) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 134704133701680) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 101166210138144) (lf 15503777959) (lf 15503777959)) (lf 3441003)) (node (node (lf 12013887651) (lf 1117002666804314170) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 891797393312530440) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 8191237165519779430438) (lf 8523817079) (lf 8523817079)) (lf 11543863340))) (node (node (node (lf 11074117765) (lf 16644104312) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (node (lf 8120967257) (lf 8781316788803793485836) (lf 8120967257) (lf 8120967257)) (lf 3293455)) (node (node (lf 14026940557) (lf 8412670146501176623132) (lf 14026940557) (lf 14026940557)) (node (lf 12953559197) (lf 1103500665894404116) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 8191237155624174780436) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342661)) (node (node (lf 103914386186389) (lf 900819985864540214) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276696404162) (lf 1103496271203270726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 109412288176132714901618730) (lf 828753601907441700) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 1117015860944044090) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 972867685371379720) (lf 16040714439) (lf 16040714439)) (node (lf 1144050661371723958) (lf 107764488110128) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 12214919222))) (node (node (node (lf 221195) (lf 1117015861950873696) (lf 221195) (lf 221195)) (node (lf 483379) (lf 1008922871877861460) (lf 483379) (lf 483379)) (node (lf 14967087315) (lf 828753600296828940) (lf 14967087315) (lf 14967087315)) (lf 3522845)) (node (node (lf 12013756563) (lf 7822239236948668891180) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372719) (lf 134703462531104) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 8191102048734865047574) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 2080595991) (lf 125356540198966) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 76969035268104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718383) (lf 972878685588357156) (lf 17114718383) (lf 17114718383)) (lf 3408255)) (node (node (lf 1035927981531652230) (lf 116561118134336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 107756703318024) (lf 1728595) (lf 1728595)) (node (lf 208915397443676) (lf 882809992917844030) (lf 208915397443676) (lf 208915397443676)) (lf 1105978))) (node (node (node (lf 774698310208405636) (lf 8412490002516081475612) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503578662) (lf 9372063005305799114848) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843421) (lf 7453376395475658784780) (lf 1843421) (lf 1843421)) (lf 3457325)) (node (node (lf 3691175955) (lf 864785693569187884) (lf 3691175955) (lf 3691175955)) (node (lf 175926223028256) (lf 134701314867238) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074083391570215076) (lf 936833390257373210) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490145)) (node (node (lf 10625612834976808796176) (lf 9371981917422762115126) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502125765) (lf 972858889278226440) (lf 119310502125765) (lf 119310502125765)) (node (lf 13651140118577370775602) (lf 936839987327270950) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 10469212171)) (node (node (lf 95668988559498) (lf 9371981922920320254016) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544200349672429731860) (lf 999903577189629960) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310257855) (lf 1071978769453793374) (lf 140204310257855) (lf 140204310257855)) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p26387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0e35c86828ce31ae4338465f8d72197a0b4c70102d11bfe38086fe8de71c0437946e98e021ba2365c7010d951976380865c8e431cbc39047178e5e1c5a364c72f0d911c2e397870a8c331d7430c471b8eba1c6a388c75d0e211ab6356872c8dbf1ab436f46bf8d5a1afa37bc6f70e5519a639486688c1f1d2c30746bb8e961aea2efc7590bbd1cde3ab85de8e6b1d3c2ef47318eaa177a37ac7530bbd15fe39b857e8cc31cd42bf46198e6215fa23ec6f508f905a63308168800f186400346138c26001a308c611000d183e30780068c17182c00342db8566058411b82da9e4f090c0ff4ea5819a013c7524eff87623bfa2fbc5d30bed39160348e448107019404141d980ae07621cbc06b072d078602b81e083bb015c0ee41db80ae076a0efc05703bd07fe03481fe83f301a40fc41fb80d207ea0fbc06903ed07f603481fc882b166c20a435980b20d62084c055021101ee032807a8103019404044ff8b3213fa20dc59b0835105e2cd84168827166c20944198b3610622e8c5970ba1049e033812686b701641ad435d80b20d7271ac3211c69386e02b8e1a865713541954f25842a3ba6346867f8e5e19fa0a6c2bd0441052e0a685eb0295193633987390c9a0584028827b1dd13c8e36b83cc86bf01641af46ab8dee1aaa36ac5eb060519b635686d48ca31d2432841d58cda0752790c0c502053c7e25783c89e3b14cc1584f1b83220924789c0571e253c6601183469e2f06440de4e2980d238a231ec3b30ad1022631e80889e2b115c2634eb19d6201ca324c7290c913c4e28c81da9e231b04311461b809a018c30d86369dff015c1c28efe9df30c5477c4f0f8dae0f3a367c74b0d9d3c3614c82f69e170f042b44f09935626bc783c55113513c161b883c88c7f022431f8f038dee1cac2ac46378736013418a86369e03013431bc36b06a91836044860d0c6d3bfe28f835c9dfb0e0c1ee46418c82022277dc0d101f53be629c83949c5b12b47164ef78c4e1b6a77ac63701111cce3a887330afd3bce18c840f06813bc625683ce8d531ca43544e9f800e022474f860e8ceb1bdc33a4ea180d23a8235ec7390d793bbe0c982248d8f1ab43634eb19d620222776c03f0432064c0db46398c720222716c089079e38b431b4ed780d23b5a754c1911d513bae02680ab00de016c31386309dd3033408141f1856607c2773c06103e11a263a886889dcb094c1804ee385960bf2770c1ed04413b7e3af869d8ea21a7276ec16d048e0bca76dc6df0d5a18d21abc05907620c641ab4ed98e7e1aca76bc199048207fa76ac5c51da7177c39e87510e9d19be346872f0cdd3b4634886b90e8e3b32767ce4f09653b362cf85c49d9716942e2473f8e821cfa764c63f01113b1e15483049d8b0f542634ec38de61c043b146e38ea21b8a73ac25f04e11a6e73a869a8bef16a424785f69d83097c1374ebf82da0bda75ec26505ae0ada3adc75d0eb63a1275cc25f1d713aee33386278e72189a75cc26f033a0ada75bc75d0d353ad61378eb39d06171203fc06500fd1a26344826e8c5f1d2c31746218c4217da758c6370e9218b230dc6c70112186c320463b8c760222757c30f01120d5431d86c38e721b0a756c0cd0c293aae03583af014d185630a80888d0b1ce432646158c2a18f230bc6170d09192e3a4864a9d37022474d86229d53091c02b828b03b1195639486549d4f0df41a1464f8d82198a30ac6150c9e040a03ec06500f93a960af81029d470aa418546538e96194a750c19303fd1b063a486c09d3f1d2c31c4e9d8cc60602322c6650e9619120e0c06903811c763a8871c8cdb19b404486170c7d070612181fa837306e400781c09d371d2431b4e99811e024417b4e9780ae091c0c881d89d2b167c2fa8e219c42170a749c05906320d6a748c0111d1f008c0db46218eb618843a6c74d0bbd388e2cf8e2285e30ef425f42ef85e202841774e6981460bca34cc55b0c09187e30f8698833b39a434d419b833606742ca4cdd839a3372746c5b31d17114c744c597055e1742743c0e302293a162cf8e6c9cbb397434d4e838e7a3a063a886888c3b1cfc30e86b305f9183630686d7079539fe2d6834f085d39f62db8e7b8b2e0ab42e84e798b6e165c15585d09cef38dc0124e758c421aba739c5ab0bed39c617f82810d5e1a4e3ae86929cdf05ec17f4e6d8ba617da345c68b05fe18743594e6b8eb639a63ae86869ccf09c471cc5df1c721a2a732c25d039a09fa731c65b0dcb1d043724e618b66181272fc5690bce173c2634e5d8eba1cea72dc42f0dc21bb63ae86ec9caf395c2ca4e598e821a2a2b1c5630bd9395e00f802109b9395615f85ec9ca7170c728c4b11c9f1cfc3a086fc9c9b16ac168827e9c9710e4724c3e107f9391e00680210681391612181f89c870af447246a78e921a9a720c2bd0bd938fe02c83569c7b1ca432740998132027c0124e3b8bbe1c2471cc7410ea538de0ca81970b2938d602c83b706ad38ce1e080a69c630e6c1e64e2f8b2e16cc2e84e2d8e921b5a715c3b100b20df418c83589c5309140fd41f7833207da713c5c509d6389639e87078ea21c1a711c5c50bea388639d8e1f8eba1d6a2e3c5a50b8d0fae1f483eb004938762eb8265058e0ad270dc199048207824e9c43f0882274a4abc43f0882255a70cc9f7087a276a70bc34f06ed) (q (ReplayFast.packedGroup 6 0x14e46c950758dea3964137507388a61742838c44908f23e9a6c1c5391b051a662dc8698a0df01ac033848308dd41b618a8e9ea037406c259506b88b2174279fcf3f0e8141a633086e907f9419e2a782c50c09414623f9050907b1cf47408e748f3f20f43cf506581d6418e13890618d221d1c2e1479fa0721e7a82fc54f0c09089e032800b00d2006c0de8226a0bb13ac823c70b0d1940e615e806500d2411a6a3c25d04e120f641e87e29a7b0afc81c4bc38dee3b2241ec83d0036080400581b71786025c00d81d900d234f482e8d469787025c00d81d900d2417c5e181e91ae9417e034905aa0bb079c5da505b83ca078c5e950599c723b0282bc73d20ab3a04760483d83de20f2829c4cd09d541460358067092a11ba825c06b00ce1204825504f87fe09c4826c6910dd5412e1f38470a093002c00d81b68a2314442ca50478a960892822c54503de0aec29d87210d41410e390853aa083002c00d81bc9f6f3edc29d503f8bae1c9230fc5a50c3d40f634e86948c3f0a042e1861f0e8d40ee12f8e66a0730194033848702a1313e099812b189d3f2e7e586f4a06f3f841fe5035848206640ed50338ada15e4217420f9d021c9410782748343067c0d08594a06301841168ec8a05f06440ed502d9c460b0403e502b80a2061c305502980c60e943805027815e02e45ab5025816a02dc6a8502382da049a810c3bf06b91d6e3ad873a905f38942e244ef899a13ba142c811066620ba13ec27d0ae20a1280fc02900e1407677b83caa0371bfc39b4f2b80723caa80cc0690486029a80bc54b00fd40563078624a027011c808c4fd0379403e0238024a01b13642de8594a01708b40c4820303e540260b580d902113fb61db8feca00f05b412182eca00b39643594305858a0c12801c1cd1b09400626584ea9fff0f8421b83fe9ff70f847fd4ffd8dfe1d8a7fdc4370bee0ffc37287609ff311647fbc48709813fd624284129fe7034c0934ff189260e5a7f7c3e708253fb619083589fd715ec2774fe98a9217b27f3c59706930b042a585ec867f0cfc00883489fcb011c1a44fe384ba1a441374fe18dd21cda7efc48107ce10527eec5431f513f6e1f384189fb30b2c15c4fd784ba0b44140453d8e621c8429e46798e3619e27eac69f1cb239d27e9c43b1fa33f341ff4fcf8df612c27e6c6e90e8a170a7e5c6e507fd3f262cf85c29f8f135c26a80249f4b11e47d24fc587ce11aa7e1c55f0aba029c1ed84c29f83157c0534fbf9db20bfa7dec0f508293eee07581389f731a0c10a4fb78e421cc27daceb70cad3ece088814e9f63177c2b585c29f5f1d3412f8eb705753eb612f82ba9f57064c0fc4fa980c601847cf4fa79da6170a7d2c05f00ba3e8e0bd81369f431cfc2e14f9f899a14f275fc2431d7d3e7603183a70e013e6e00681b69f330c641bf8e3e9f2f010403e4f95808606f27c9c13300dd3e462cc81bc9f1f02bc01a87569f1b121c0a94f11805e0d9c1aa8f1100b537466438dd706e63732643c36706da374263fcc870a0e31fa7c5c16b01b2049a262c45709893d5e0378f5703013e260b1827b02053e1e27e8343068e0e3424084149f0b049c070846a9f07010403f4f81876612827bfc5050e653df624485ec9ef716ec3014325864a0c8c2ca4f79863e0d027bbc3b106b137de2ae86029bdf0e841ce8df71bde145c1c083589eeb0e7c3804f7380aa05c40534f7180520dc47b44f6f86ea016c7b6c62b0dbe0f3a7b5c03d00fd3da67a6805a9ecf18b40384f65814a0f727b1c00900f93d860ba82ec9ebf00f403e4f5d8582152c1134e3382ea38ca7adc0d102113d660c080711eaf18bc3324f5585360a542ca4f53877a0d7a719c24b1c653d461de835c9e9f0c641de8e3e9c33189c3238e1900b53d36312862f00e13d2e12f82b49de701147794f49876238fa7a3c26f1d021ac417e4f45895e06027a1c3811c7d3d0628b835e9e7f38f43094f3d87620f7279dc5670bd93ce60a385ec9e6f02fc0a4807c9e6b18042b04f33863238fa798c31906813cbe01183429e5b165c2f64e9d8e023a72795c3f901dd3bae77582ec9e5303bc790c6490c253c1618c835e9e0300540db4ef9807e01f277ace37037d3bc630c86869dd7092c301422387620d7a10fc2230bd2087a75ece3b09dd3ae627e83449d630d841ee4e958de61982739c03f017e01f2711c0bf00fd386621c80ee8ebb177c35b82fe863f0c7c18e85948eb31a4c34342a58e6e1bfc258429d853a1634152475780ba3ac2310c5d30c41186e1d1861a83e301840f84755816e3c123a9c39f1de11d460318ef88e9f0174775474b8ba6388a3a4c9d31c311d060ac8f208e730e7478047358bae3ae2397c5d71d791cb602181b68e57174c74a47298ba639ca02dc04d00b514fe2ea853e8a7b175429e453b8baa14ea039c05d00e507ce03081f2823f017c08f412180be04821aac05306a901be02e806e8207013c081439380c60e4a038c05d00e10e5603183948be7174c2f942b58bae0ad215dc5d705750ae62eb82b8856f175c15b45f58ba617d22fcc5d30bf11c563a087148de31d0437846978e821a5a384c7410e111c963a887348cf71d4433d46598ea21962308c7390c21191e39c86468e031d2477a460b8e92182a366c7490e491ae63a486cc8d6f1ae435b46a58d721a92348c6b90d21) (ReplayFast.packedGroup 6 0xac1b08267172e3054606845d06ea0f9c2408419034e005c00485570685069e1f8804b107e1dac2e485a30e7a1cec74086ed085e0f8c67e8129058203bc3cd87df0c863b040d3860a99fb026c04680590026002403e877d18a7049c626cc4d19fa04c46294c4d826604ac6264c0d86e20dd41b08059181930561e2837106ea2e5c1b0805902223036705805900ae368c00b8009068613f45fdc1e51ad5155e2cc8fe8878f167c2f943c5887a2e5c02c8c130ed6015c5e58aa500aa2e3c1e283c7013e026c0258017182204445bd8bad018a056425085ef2192185431c864104f209ec36786ad17f6180460a85570ab2134485283e307260e5c60650c980ae01645e5823d047630543008bfaa18f0b2c7424d71880e11725cbc36306d60da41338b97180e2fac6b890af87ce120408884189bf3027c00b83969ae30d8c1b58369180e0d8422e4bdb862a0e4a5cbc36104ce2e5c22e8bda97cf03ec0894bdb802e00241b08b97068a13f41b58369177e015c5e78ba183c62f925cbc36109f20dac1b483c5078e027404d8055002a166c5cb8df91726431c2f78fdf090217b48498ba100be057c5f3855b0c0207fc5fe8bdb05660d3c3f64be780ae2f3c0258c1f219208f431f4bc180ae2f3c02a8b930b7617ec2dc85ff219242bc5fe4b9786c213e4206836b0b360f0c2f68b9705822f025e8c6890e792f061b084f9013e026c0048015036e15a45e084a10ab60d3c41a4bc180ae2f445e081e317cd2e5e207840d172e35c43be50d5835e3b026b8c09b011a103c21a8267002600240938d71202b01f45ab4d7196da05ec40587d7107b20f42e44b978b3617b404d808d0026002415e82bf00f6049c3be8b6b96ae2db45a8812d16d52d5e6b88b5702622e5a6b8c13302562d52676c1b10a8e13c240bc40f21ad13e600b800909f20d0a133cced1ae2173c133845306c2016400b8009102e43645f6481786c2005c004836b06c64352330d0bb17d9099e6b890eb21c214cc2d8845310260f8440b85cf21ca1da4676805900ae01540258017001214ac29790df10360d140e684cb1b122f1466b8b031b0e0d4405b80ff0cc200bc133901500b543ae29980551ae2173c2e580570546096c40b845310264394347805521c609c2874c6e30df6439e23b84b2a1cb11dc02a86e91ffe438e0718112a1c3116c3dd50df88b6207286ec3e11cfd436e15e830a8ef7204c075877aa1b30dac1b8852f068a379a86bc0550225435686a8beaa17b016485e836b06e232e285ec05916f60d8c5bc50bb86d60dc46f350af84f61f3a73ec1bd1bff15342f64df980b230741b58e129ae337e46768d711bfe0ab402c80570012005473e90af06d6368c29781e5037a35aa857c057001200545e7852f037a2efc29590bc9cfb14bc02b8009002a06f485d8d450a6606bc40d4d719bf2015c0048015183a369c0f290a31ae137e673e85331bf13d1e12e8f469bf337e46768059002e002429790af06d20dd41b783431801435629783449e230c3c7884df98a6637e2869c05900ae2f2c868cd4103d235ea6fccced1afe016402b8817095e348402b8055084233226bfc05900ae0da41ba8bca99db33b41568df921a2027c046853307ba016402b805519b610846d04d4380ae2f346a181e91afd434685d852b087a1f1a85ec1af0f9607344314df99bf242f2867c1e303ca2f92866d04704dd42f602b8009002a14bc0de90bd21972f3c6a290c583d2360285ec009002a14bc0de90c503ca42f2862cbbf03ce4312864c059183e141c60850c7813e026c25050bd80ae2f3c00480152179431600480150a5e06f46a950c3909a07343e150c180aa2e1485fc1e3171142f65f281e321462efa85dc533215f1eec29590ae8d771aec19a47c78f8e073442c4fcf85a2365a676cdf91bfe015402c8dfb1bea10846764dff813e026c2e885b3094137e62e78fcf013e026c02b84a11b223f3c85d809b013e12842e780591bf215946fa85071bfd42ee2e78fcf013e026c22d84530942005c004852b0a5e20744268863068a0ccc6f650b985a21ca485bc2fd216b1adc3b250a9a05642a438050b38bda12241a047a9835606bc3d450b1890617b26a6c1e703ca3532857c1cd10393f3e21a845b08a6173c7e750a9859a09fa7e7d0a90b6614ac29790a7002e00241a290ad1f9e2074426886306662fac0f28d569f9f0d3c7e750ad80b22fb40f28d58a157079c6e04fcf80ae01544098817103a206c2d683e108ee073426587bb05461f6c12d85d70e663f3a854c057178a14bc6bc90a703d234fa853c009002a06f2852c5ad1d2a39fa851c52f037939c604f808d07b905860af81611ce142862418152a13f0efc1ac509d8a3e40ba786c2471e193cd604980911e69426e2dd8604a13308cc057863aa12f013c0b28ec897870ca42ca4677811a022c18d80450049095606e810883e7014c28380630a72062c12a81f30cee1ab42aa425584aa2f0c2aa50959f7e1722849c13f1fe542461dd8329072d423e38d8686a11b156c2dc8602a1170fa41a15089a08e09c2843c333210b1334274504f8ade15c48275083890e130a840c5bb05c6181a7fdc5e9060d3dae23b8ffa82a317a42f381511ed6053a83fc547035a094c10b507d889a3f7a83dc041010541e65e28d8706ce3622338c70f0ce207aa83bcd771b16))) (q (q (ReplayFast.packedGroup 6 0x75402c801508022e4c3968cad183238441b88c9d1c15306602c805506ea107c6794b93883a015c00a8b9306ce0dac7068da51f2a07946b74be183aa2f8460c872d172610743964c1980b230646568c8706ea32ce0f38dd4990f016486c8cac9833015c1b6836b1b4a079c6ec4c138b8a3a0c1384be197c22fee1b08e7097c307545e7c48b0981100602c8401179e330c1ba8cc0979f0db41b58cc4880301642008b7a972701542148b928e5b016402a8c11083e2e3a0eaccd30e5a2f3c1b6836700ae321c0ea8cd30e5a2f3c1b68057002a2f846c08f9503ca354a5f0c1d519a61cb45e7836d00ae00545f08f9503d235125f0c1e70e592f3e3968cd300b22f3c02b8da317c2079c6e84be199a601645e781d50e5a015c6d180151f2a2fea5e7c72d06e607546698015179e2f8402c805703ce36625f0cf9516cd2f3e02c8057002a37446bd8f95178307946a74b6783ce434a396ccd3178207541b080590e5a2f3c6088c0f06de2d9c6004bcf86c22f3c60d836316ce301a5e7c36106d20d945b38c04973f1d6c7664b679bd2131a396cbc103aa334c6098cb316ce0d8425c80590e5a2e7c6fa8b8116c60d945b04b9f80ae00541a28b8116b63e545af81e316b11cb65b3805900ae01543968bcb08422e1a396cb6700b200543968b9f1f2a2eec5d0c1e317c12e7e00a8f9508424302396c0590e5a2f7c1b28be08e5b016402a872d180210845c6472d80da409c02c8055002a0d9401a8b8f175a05645cf8f57040208243968bba973f01640098009025204b407d8b9f08ca3fd25b3c09f0972016402b80550096005c6088aab17262f3c5d8815917022d9c02e80ad1742301c187856517ca307c11783ab0c721b3c1cb839318312e8602b8bcf002a3e545d08bbe970302340048b809beb01645558aa306ca2a8260eceb31a8d0d1600b80090b3616641a24c1386c2016460e8c1306ca30242608de9802e0024208834099a72f040ea8cd31bd212ec0888bf49bd307545e08cd31bd237d4088844d06c62fac65dc3611975383e3808f229beb07546698e0e850b0a144144de999a63f340ea4d9da0661422669cbc103aa334c1b38371065a01646f484bb1b3937a602c81111d71334e5e081d506c2016466984bb0222113465d90bb1bd137b68308e749b3b04446fa4cd386c2113465d81111bd932ee00b800906812f066598cbb17820d3c42c4bc183aa32ec5e08cd300ae36745e2852517ba078c8538bb89b3b2f0408881d499a70d8400b800919a6103c6bfc5250689334e1b380570222331e6698d86978332ec0ea8bc106da35fc6ce4bc1997632cc133885f013e026c02a8cc7183a2e4c7f4834f10b212842168bc10b86216e02c80570e7a1c1c42d855b0a453fa61b0809f011a301c1b190e09b3b0d9c02b8c879b3a079c6434cbb9fd2075465d805900ae04448558d889fd3075465d8fcd80b204445f64cbb80b232ec6638c10997732ec1b0809f011a01646638e0b06e2435a65dccb304ce217c65d81d49aff015c00a90ec9ad315c41384cc7996632fe133844110bd32ee2208361013e02341ee801700120d042078cad00b200546088c9d9f2a079464e4cad80b2015c6d18d7f1b4132766b583751ad1326e1a184fd03ca326a5c0d02d1e7507560ea805916f6015c6528b7783ce32b20eac1d506c22ddc738836706d632725bbc36103aa0d9c1b6836b00ae2ddc5c08ca7197633142268b971ec52e0602a8b7d897604525bbccc7197e2db600b8009031f11341a0418d831e063430c4a8d8b86186439d440196fe0da45be41d596da2e0402a811503aa015408a84bb16fa42f42268361002e00241a2836308b210d45b4834f0a4a21bc4268427085a3f3420041d5886a01545b48159151a015c5b88b81151632cc1b0809f0136016402582670eda128442f845d069e109c216834d07ce120442c84190b7239c45be80bb0b861cf4383885b0b2a148c12d86010e662ddc0c7823b04f6075242dc32d099213cc42a885b0a8613a2659c361013e023425181a719663fa41ee8b7c9fd3128c7f450e187ba306a86fc4cd0a8613aa7f4c361013e023465983dd1fd11b2e3658744a18b1e340bd880a9fd3069c7f4843d18353fa60d38e0f82222fc2659cfe91c1e04446594e0fa1be0db470785c90e7a3a0486281a304e9431602b90c49c1f437c1b683671fd2069c1338057002a43ac43790e11c1e43b68628f9589fa3e52707ce0d0aca383a875c057002a14947ca90c5a1d6079486250eb9a8a43960f38d52a1c30db41b0809f011a015c28383dd1b49437e21e805900ae368c86cc1e71bad435e1ee8e10a1933a0413a4fe9834e0d8404f808d00b23fa41ee8cc09fd3069c1b083671ce2327665d8fe92192429c64e50c980ae07946534fe980ae329c27e8f6383ca3272659c1a706c2027c0468f6307ba32ca7b1c05502320d84133845d081e01641b081a71ce23ae66f88cef86ce37a2669c1e71b7d2e5e00b80091d71069e1b0826700b22e5c0d38bed06ea42ec6f98cd31962103c22e4cd3834e305602a90e2981b03bc1f8845c878b13f485341a7972e0d84133805900ae015400b8009078a0dc460a8c0d08ba069c6778cd9080e07947c38cd2834f0d841338b97078a3054606845d034e42f4203805900ae329400b800903ca3e1c64d4cfd811a3d8a0d3c0c5078a) (ReplayFast.packedGroup 6 0x191c0378b8504022e3a25ec3610bd213e45bf442d86c206340c38b6d081b01545c6836706d633c20d3ce210be5063e01887c6830f0cc40c38361002e00240c781a6839f18742e441a7831a07541988b63030e37e40e7840d085a10a40d3442d8662061c5c08b63031a173c21a809f0136217c1a78429085a170c42c8bb3094216e442d440d83aa06341988b63030e37e40e78361002e002441a834f10b214941a141cf86c2005c0048343018a0d8402b804b002e0024206805d00622de460b8bcd175e0e8c18a8159026602b41a083f1089a114c0778b970c86192c30581cf0e8110361b08aa516ca0d842148b6d081a0d14046800904ce1174203847100fe2dec6ff41879bf2061a142c4bd0bd9061e0c6833116c6061c0ea808d0012183c8168361013e02341ee84bb089a0a142148c08850b17a42f5809b0026002400a82850c2e11ac093858f058219ae0db84fe8c2f038c5ab814b0ef9183e1988b63030e0d8404f808d07ba12f42268f3b0b320a1455044018b36165c22e434d80be0174030809d0136004c00a825916aa2d740fc82c1024d096604680092059061e0c68b6308022da40ea825916c208bc05c809d002a061c03081ff17b1061e6028039061e05645b080c500960d34317876d0c1e2f640c38bbd0ed63bb4396434d869a18e212cc18d16c62d84200822f16d202e40ac81d5018a02340048363106a096417c82fb17f22e740c08129026601f43964259845e02e40ac804b002a060c333866b16fa1a1430b80611f1209645eb8bf9040239125cec1590096199c5be868500c2017c3a08bd7173a09dc8034b97818a1c043218c0c96fb198c1a6870096c3015c5b08bc8954b027c046801700122a925b1cb63031a0d9c1988361013e02345be81e707ba005c00484bb089a0d042148dd296fb2d8c0c6836706620d84738844d066212ec0c68057197610a46cf4b63831a0dac1b3805716c6366c1e28d4296c70dac0f38b6306ce0dac1e281e71b9d2d8e0f28d50866307540718330954b063c1ee4647841201ba081c1650205063602c8647031a34a242ac08d001201fa0c6c18d0c8e016402b81e71a41191e0c6805900ae015442a8b630c8e056466c81e719c5191e0c6805900ae2df40c681d5016600ac1b0805900ae01541b888350302199c3238aa51756079c66c8b971b312eae02c80551b9a338c5cbcb97018a0fc40774835894620d25b1c12903aa04cc02c808d00ae00245b1807d18c52d8e0ea8129031a04cc02c8cfd16c52e461658b9e970330540ea4b7d996636825bdc09b0026050c093485590aa056402a805902ba33d40ea80e316fa2fea42ac361013e023442a83dc96cf0f848524aa596ce01645c84855831a0754552866716f62154059802b00b2015c02a8bab19b22c240628e191702368a5d5c0e300aa07945d58115170312f45c04bab80b2002400a8f9115e92dee0c681d5016600ac332862f00b22dec7c98201171e2d9c5c8cbc121a52e3e0048f0096f7016402b8c6316c7079c6394aa5894606340ea80b30136016400981810252314c42ac12919f920d625681a68ed704cc3b5476d80c2062c307476b815a01c20c6c05906c206343b68c0f0ed630441b78c01098e005c004848506811dae0ea818d089a01643b58bac8f8f04cc7ac476b80b201545c780c500ae2f2c1b0804b002e00241a08c0100720a14292876b106a20a40e3832f039a3cfa3b6c18d0946016402a8b8f154607540718361002e00245d68159066212f42268341170230045b18039026610ae0568f588663015408a418d86c2027c04683dd0319072e2c78418831b01645f68055171e2dec60885cf00b2303c0ea8055171e2dec5d68b91095a0e7c212842b01760564062805717962a9442f8b8b0072170c39d818d0eda012c19888550a4a21643e3827703961852198c331079a1b7c0034b9180b201545c78b7b18220754071836104ce069c22e885f07ce12042d18419065a2e2e2e186cb06f12dee20f843d197d2da602c8bab175e0d8c5d64b6186c62f32396cb6506c62d82200cbdf06c62f8a0eac72d03aa100402c8bed00aa10a45c544018e5a100402c8b6902222dea5c6c055171a0d8c5c8428586c20a125b4c72d08022da40ea4b7f80aa2a3c5c6836317222dde25e8f3a96d30154214811116d11cb6200805900ae2f843968d8902223292396cbe1080201643968b7f190e12f45bb8cb1165617b464e80130012113407d4c9d8012005416081b721592dde02c811116ed321e04f8b7f011a3ac25bfcc8706e22f8420080591be20444660472d990e0dc45f0872d16fe01642b38cc08e5b321c1b8872d00b2159c75c4c9b841201ca643cbe10e5a100402c8de7022232e260cc7430b912f86200872d06ce2f8408883670e5a015c6634be180ae328c0f38caa8e5b10041b0801700120d0420783430e5a075404f808d00aa13f422683dd17c210a45b44be180ae0dac7b18ca6972701540ae816517051cb6396805916f6015c6528361002e002464d472d8e5a2dfe088840096f30d845b68bfa8e5b0d8400b80090e5a0d0240bc69104e91cb640b8400881b005c004840d068110065f08361002e004c0048401090e12141a08b7901f61cb25bcc013001203ec02c8b7916f60dcc65c4b7986da0d945bc440197f61002396c05916fe330c1b38cbc8803)) (q (ReplayFast.packedGroup 6 0x440e12d826ea203152479650ff835609ba85bccd305a242da87ec0e320c533866708418a1f738dc0db50f983563dea87bc5a51f4d43d63588300a1b305ec86c813a9b4310dc6d050f3841209d2878c5a11f4d43be76686899c4e1cf42bd8688a1db15c486650eb81c610d4651cca30b9143a607190e188a63f7a86cc65b0cbe39642ef857704e1435e46785471105434616885f6990f05ec64350c99c4a170a860c48107ce104c7ef831b008a0d0a85ec0e31a8d3e262a48f88a15b27dc23c88a4a14f06ac49750a58b3e42662d08a549f7313447dc49078882241a43fc5430a8a21fa843c8bb20c311e4522504f88a2105281dca3f08f222d2819c0e31fbd40b64f084791135409e24083e7008e010c20c4f378a923cda80dc5431469405e0d582129fff152c2b4461d8c3a17127a3c2d11e8d20be2a1882f21093f363488fcc9fd3110c19983fc9fc31c243594fd38aa2169c2f94a8d84ba2a327e6c57104dd25ce2228972898b0f542624fbf891e17ca7dcc34f0882170c3a187170a113ebe26585a11c4d3ea612e85af0c31305e2688551182d3e7e21f8a5c993b1bfc37986e90b520f842478c9c8dd71bac5b14cbf997e351a6bdcd7b0b8d2f4612e8bd10b853e562d986029f2716bc76a4f899e6e37627c3c54f0ad13dee12e826e97870f841ff4327864e2f0a40bc8170bbd3dc60d882749eb3150c7ac4f378046004479b4f639496151c48d4f598a8a245a7abc58b08d93cde194831b0cd53c8e27f853106813c362228f0181d62e7276cc1870f753b4675888b11d7311e45194eb188ee11ec459475d82f61d72738c4451739393e2a189e2973b413c5ce4e4583c60bf271dc543147d38862a18a4c9c33150c45a4df58b4217126f4c0eb209e35426ecc39718c70ebc6314dd5835e40026e9c0eb183937461d783969b9f1a3c34886e90bbe15d42014dcd8b76181a5cbcb97080536962228a3e9b43123c8748b629b3f123c80d4d9b8a861c926ccc2b1022536062ea84cd0a8638ec2754d7b84ba2f426b7c5650c0535a673a827104ba250a6a8cca30b8534a62598e4f0b8533f634f859f1f411c7e38f8709210933d60c3882499e7061c41047f9830e1fe2678c187103d2e362d18b8c99cb090c671c16d05e53386071827099b709741394cd58a863e7a669c5ab05a217d2665c5d509a216843998cba833b06747a54cc98bae40ea663c2cb1d9a39747a54cc59da239d2291c5b90a451cfe39f8760998739ac2fa4cc1834613fa5cec5c30e7a3a043718b9c997f41341ff4cbd97a217225ecc5d317b132ee39e85c499731c9437a873d1cb235a42e24cb382f604ea656cfe1080532ae2e78ba8994f1a1c1374ca3a1921cf264ec3fd085e0d8c2584c9b8b6637da643c3011db217125f1c3e117c531ce00881bc98c70eec2b44be187c22f82629c741023131067d6819d1d811d6e3ad85c2982f0d3c284453f89a2154429f4c0d81d62d8a604c3331c952fee04e802497f310d42e84be381d62f862d18fd28dd71bac3488d4697bf3efc2e3473f8e7e3b325ecc7250e7a3b325e6c2a905392f2616587349783110c2228a2e977b167c7134bb381d610148268274975f061c4094bad8b66181a5d5cedf0be92b8657084a9095e2b9229ec5d50a8614f25cec3ff172f15f41384b958bae3eba29ec4cd0a792e4e2e9859f1f4d2e3e76985c895c32b842568b4c971b10fc7d341f3845a07ca5c2c0471f0d2e0e0568f5689f302dc27c418f815a063a5c0c05d21312dfe05981808c3702dc30d464b8b46192a019c03319352df62a1908696f302fc80b4b7780623e4a5b6c0b11ee107c611b81f08ea702ec3a9475187461d423a7c0290e9d0d361cd834c8ed700c43b544ef8a8613ba5b4c1711e192d96168872896c711dc7ff4b55817e40b23cec03d1e6d07de12081f6843b08745aa478b80ba01843c587730f3a1e225aacb5500fe003c00881f9014a0e5a5b0c05f00c23eb25aac091012607e45a9c023072d2a961e08245014d22b61de8f9890b70f9c07a8418906306440ec46798a9219e4418479d9f5206c47dc87228cf3152c2a0805d00c21e740d8883b042a19e47d4485985c6426a423c1ad0a8e400241ac01f001a06f23e3c19103b91db62c982a28e833d6c08d4081817e0202396c04301f5192e21d83e10865191e24284148c2f16b42d185a9150d183e50a80eb115913e61ba8f1e897b13f40c981ba885b0f9c236440d81620e843ab43c589b600920d3c59f034d0d3618883928693145c84f4345a1a2079c5e0433185e63dec1764285835606bc43f4259890e0d220eac1d513da10ec4fb41d5886e10fc4f9418d887610fc4234187866207540c3818d04b2061c02a81d5031a2fec2068b8900aa015c5c38361002e00241a184fd03c62e1212cc05500ae0dac5fd840d19b60f140f28cd483ab061c0c681d506c210b412c8367050a2ddc02a834515950a1625d805700aa0a141a6815d19be079c672434d80aa015c1a6428580aa015c142834d9992079c665428586ce0d84142808d00aa00248168b6d18810a16059802b0946015402b81331eae08045c7828503ce07a4668428586ce0d8402a8b6d19c109662168055030e063454784bd050a09641a68b5300aa061c216818d09762e545c983a91706075401880ad0266015402b8b8700962e2411786390c5e) (ReplayFast.packedGroup 6 0x151412f8f2493431cf439d8e810dda3b044e489b921ba26824cac5d3138e46fc4ed8a01132a27f44f9825f09a22d9a4e3cc1f1c0a271c8e585f2938f1d7c3b08e810de23b044e390dd133d307e7c381a69793162c8d782a68cd7091c0ed42f3942619ac8e1852517920bca2b0c24b0ac12f2601f81b703223bb40d1848300fe023c04991ad1ac60e5c1ac845d230e1284237811d17922ff40f98ddd1b52079c60f4bfd9fa623fa5e4cd3903e6469c70341f38be20eb46998dcb1c0236d46ca81f31c050bce47e8525238619ac2a4859909fe135c853858f090643c48b9846d072e424409180a505e6076c5e4845d17f943c6241912721e12f2647f811d17923f4e7e9919b140207bc4ca519b834e463e8cd91a89793465c0d58bc91359429e2c784832216473c1cb83b908da04748dc85c90e7a461c4d785d70e4a463c85351cf890643c68788470a373442c53f89cd200a463c5ca51a788ba34e4165917f091e1d2c16589a491d3123c4745005a34e24f24c9cecd13261d2a702d1b9124d26164e682c7130937f616582fe9bb7444c8028ec08cd7470c47e85490cd534e669c8e0505f6376a04cc483013137966f28dfb0be237f204cc3ef024a02648e6d12708e13f5e15881168133120c8b9846d072e049404c47599ef61d647eb51cb9cda0b2c8c851c99a76377417d874aa38f048c23651c5859617da8e1c549058247062cc90b0a37f17240d389938e7a3a047608992a37b3b3439e8e811d8226228ddc29b022523f629288fca37327cc4db8a71033b07bc0ce517b8b7a2e442ca4953a2f6254a8dbc2cb0e5545fe24789be931b3b04247898c9a9300ac02d49519a9236ac0f48bd48d3706ac62042b9a2261a6c15c4947928e25426a6d17f1772353469f51b587ce45ca8d9c1ab230d07ae0d581eaa36306ac76051af80fe46b6048808f05e546ae6b18568a3533b3439e8e8121fd469e54481ef1399469622e811aa2d7113426350f1828617b2859c48f125923b647681a6972309a48d2493980ae02748b548fda16623f42a491a70ad123f60208e2291db23f45c888ec925f05cc08c48ed91da154447748ff91e624bc47e91971276154449b48fd91fa23fa497c1a7123923ce479892f127a24e488585d7231e43c28d3d0b30082358c03f5145820a04526b1c091012615825fecd730be22ff46b14d739ae6307c0f28da8922324f449489111272170c1f091451cfd45fe8c5917ea16713f485951a584d600928d1c3b307b907ce0ae81f2a34309240ed45f98be617e42d389c7059627f28cfcec11359467624483e708e204f47ef4953932a0b5c4a95189891645ca859c2c10a92088402082c10a9216648c480a521653f4e7e9919b0e7e097c4ca519b84be264a8ccc2cb1cda3b7c15c5197834e2e7c8cac2cb1e0d4626020918900ee0b042a4859922ce464e1ee856892a3069c5cf895105ae264a4a8c9510aa2253a7e9c9e91d9a069c39e869d0576264e4c985511321251e7668b9f0e760b2c1688e1f128e3f4c4a24f079e0e26aa8c8c9cb0aa2271a8c7c477147946367d689aea31707a40f18bc4a3130b042a482210a92166412290b383fe008c8595187935e296c12f8cbca30b3b044dc51838b260a7a5d5c2cb17560ae28c0c2cb056945fe6bc8d4d17b945f6136831ea2f70b441658948a2f31a5c3b0517785961f6a8bac4871e59035e06a80d70b2945ce241846aa2e30ab414f419d9d820b2c0ce516fa0ae3b32735ce6b19a545b60e68e4ca2d7015404d82f3053942662e28ecd213145a6165874aa2cf121c2f6473f8e7e0f1a8b2c45d0229458e16080770449458621a84871d8a45628afc009002e01641a38390a2bb0fb41cb515b8876110448251598876110450c515788822742877c1b121dd3fc67f884709adb352c6b685391ae545566bd895a94e7174c2ea8a72a2a7115c7625151977e079c6a24ec38b523b0c2f9514f8d9e1b62744c4591d1145361998a0e9f87121c7e18602a29711dc51a51498d221d1c76550ed888a28e226cd0ed09d50f1626c83c49d873b0c218475b8b3e1d6a60ccc1909d543362478b9e89df43342774e258a8638928a3c5470a8624ea60cc70b18311c7e38f913c951b16945465053874e0e4a712c5c31c4a414a8a2c6ed0e75450e1998a06a28304740a74b6596ca39ae7358f7aa27f03d4229841491fb154447e513d899a14ea89dc1af227533b60d88ced042a1a0c387513b9ef6411c8295139836244de8669052a0871cc42669042a26b07342854f63a0ba09ba7accf591ec544ce05183dca2630d3c6ac4e8f808e3a3c1a0510fa21e11c2897c253217144b604984a0a2571c943af85f2a253174c2ea8a88a24f0ee41cb512584ba399a891c437148944862458606a23f151446e511d947215144894fb1801e008c1a045719f621a4413785770ae23e9a88dca430a8a245288cc57704dd20460c388109e4b3c9413751178b4a16844b6511584ba169413f511384a60bf2512c5bb0561284e5098437087e444a509ca1308762892509ca610882284a512c4391449444e21e8a1a8cd7008c00884d50cd544461dc83bb1f29443e1dc84a097fb36540f28bfc9f631d1c7d8464581de19140c0510d86360e5a885ca590a8a247a756c04f1d59442652b85451239441e24480f508a2106a882c0f502a533861ef857d19c1)))) (q (q (q (ReplayFast.packedGroup 6 0xf8423b805900ae01546d38cf71c263e343af87630dc61bfc64e83fd0962208419683c307213e362ce8e6d0be609ec28387d10b7a21ba2e5c5cb0b6e026c1578c529ecf12046fc846a9e0f016402b848f0852107c43881cd1b453ae624788249d1f11446c74d458842351272ac4891ca9391624788769c2b0afc0934e03891e1f4a694c477088a34a2202c47b0809334e66991791c9938062eb825f0c3137ee5e2850717d937be13282c704fd37966b981a31dc1376e0d181e321a5072e0e584fe90bf0634427843710bd372e29091a09b5f122489f4d738a8644f26a9c47b1d7102be2a19084806702bc0194b77815a2dda6a5c4811fdd34ee2db82ad20d51856027861482c3055c0b04d33873637ba671c371005e016a107cce3041b1764106820f21e9338e39286f50d6239648798300998712c47fe8e6c97f711fc5fd4cc18b66180c1258bac996f07b410f4c7d81d639d263ac30b0bd215a262dc0450681191e2268646983f15747e04499893237da5fec2e705ca029a5fdc49509852f260bd8479096528c603b82289407019c035847093fb37ec2148df293e728c421c8a7493b323e423849d793ae15444ec49db812e2fea4c9c6530c4923b615f8f8c85e7281423b8a06831f063c16082f30a92166411282290326459c4764985930a280a4a3c4d7128d23b611281ff012202941229192854b123c152431d81ea1134260814b08ca10520c7c525031d06761658cc31d81063e0c78a5b1a7206740c7c8ed031e10d424185490b320c748b38f8907ce3f7c09f8470863b264c2cc854911da063c24182f31f12459c8b0915b21321cf4740869d135e07bc18e8ec1034613fc2c789db08e10c7618e814b13b704748c6431d808a04fc1a0831d08e1264e69c8483031e10d4476899313b5084e0f7821293b723d40d591bc933b10ec8ab49938982122c5cf91950e7d24de2d08eb291db23b40c788ff886a03d47ef48ed9426063e292818e8bf31134260418f831e24da29dc1ef2362423c29d418f9a72063c0cec99d0bf1063e0ce84831a723e242cf85c30e8e1adc39e8e810cf6128c47688ff132607cc0c748ed8b3e170c39e869d11da23d4245846f023a2394474c25f11d1063e12981ab1dca444c10b8d5102b6063a4dfc0e320f926764f489ad059606ac6ed499385963b04663820305f906760ce8937a366247a42dc33907d210620cec525033907ce2a289aa833b067442d81f2833b34e44c985f913d224dc4f9819c932707cc69c8fc90e76387c4c991b50916069c4ed8e8493271524631910c926f26b416591130d5e387c2fb48ff9f921cf44c48e8123611c560f68f4a8bf323c4480893712760b2c2d384d10aa217d43af87610eca3a0438a86b71d823914285419d937e067453e41f383e644a469c9109131a177c34185f9140624f48028253202d1cd616591128bf33e240f991291a7244244c686f51cb2149424185490bf2163c39a84ff0346467a39ace8f132517e647f912922122634392875f22e611c4245811d0bf22ff48c882cb03561cd24c9cd3903e6149447f82f309e6251c0fe845d11e5263651d84771489251e2a48bc891ff42cc47f48f980d6307a479c8f31b5e31d41038d5291e723cc101820918dd23ce62d82051a9523a616582b683e714940f991b311e507ce7c48d390b921d1c35b852509060bcc2a481291a6607cc8cb848b22e611bc22e83ed027e0d6c47c854f0e560b2c47489471dca129c4d249479726267488e48f9a32e17243a386b70ad247244a385f105fe380c65b8dcb18fa38040ae8031017208cc02990291ecd07ce7c48d390b921cf4740852505e615240f9854f034e122c8b9845d0b1e0fb478388f9131a3a3c1a0800f234206ac4fe48f991ee11dc47c41f39f1234e429284830a9215a47038993023a33040f949939f0211ba0f9cd330a9215a47c48d390a4a0bcc08e813f17fa3c1c245917308ba163c4a381f309fe068c4c985f11a76129c4f041f39eee3a3c1a0800f03fa07ca4a3d1ad1eca338a0f9c48b08ba251c6f28115052207cc6b94cc197fa0fb48c4498d99822632701ce150be2380a702c1231c093e1e0218152937b11dc4ef499d9f921d142cf85d31f4e15144de8c9d13393c9679b8396928f251c24582b108ba3792783c9eb1726447488d8b9d01c6052c08e848f17f90ad60f782b49c0f023c8994e058182029a6eec19303f936d604880a5232536a60f78c409b2b007c7cd4d39857e34ce2a491c0983f0c6c0124bc9801e008c79142f385e60afc2a485991efa0bcc15f88fd090e05242a48525234a0c1c60f8569017e0f740528bc8983f15841258bc981462d9e15482f693fb45446a949f3835624b247ec549057e23f24e3c4890aad23f62cc85ec85e70bcc47e885b8912216a345c68b04dd24465f98dc703ce363a179c8fd23860bcc48884351fee121c2a485990926459c0a184c71c46004401f839709fe163c238491185e623f42a48599122213fc26a91670286271a4edc8ed1e0e0b2c8c749c78b1e121c7f8846c93432fa40f28d84932b0a7c08782a692230bcc8e185250a92166401f8e23036e007c0d1848700da459c0a384c3098e122c24b8995022604244888191032a00fc8d7829e932b122c01f81b7032206540d1806d0562043c5e48e37122316744ca89111342170c54489cd200a) (ReplayFast.packedGroup 6 0x21dc04e809b00ae1f4417a8fce819f027c04d84a102d2099c077887705ba0624415809d091a213c06787d105ea0b4432490b8819f0f8423b85d30ede167402582770b7a21bc1a885070a0a17cc761875f0ec61b8c39986ff16c6033c13084b301da3cfa246c2dd01de05a41338cf308a20b2604f809b0942099c43b882b0312162c02c805700aa3e6c7098da719ee213c7c687630dfe2f241e3878c82d30b24077882b1c8a16ec16e85b910de0ac40b443179056016422883c7218a34d20b4c7d1013a026c02c805700aa0c5c6748d8904f60bb40b4431780ae015421481cd19ad0b26415848f0b6616dc2da87d3030e3ae422d848f10e2015c02a8f0719b90626415880b04ce16cc247880c81df0b740c480ef105616742c4848f101a16ec3db87f91af6068c2e1873d0dc609746bd906301c60b2418b8802859311dc724832d0fae175c5c6854109ce13fc404418981de0b74415818908ea12042418013001203ec2ce85c30e7a3a042e0805505923c34089848f144a2142164c013001203ec02a8113091e12d41584189905603bc2ce82dd0b16122c236811d0b7e05740be817b0312097483180e304ee1dd20c4c82b0b1616742e1873d0d3a1d9c74081870096123424787a9096a1da42e587b30f86193c2eb825f0d523b041648fad07c2039c076863b03121ccc26986108b7f03bc41585bf08f21b1441580ef091e16742e1873d1d021efc25ac5bb096a1e3a3d4ceb90b761eea362c0ef105616fc23c84770b3a170c3a386b705fe061c13b82c70d8a1f6c2ce858b0b951da63e985b90f9d16fe2ce882b0b861d1c35b83010e8a1bfc25b80bd00960bfc1188167073e1cf434e8767030e18320b4c05900aa339c2148de081df20ac16e80ef0ffe05a42df464983ce2ffa2dfc5bb0b3a170c3a286ff17921e3c39e8e81096b160424187f51d8246c40d787af10d60b046ff41698eb60b2c3ef40ef81de16e42df81690fa61d6c16587b282d316742e082dd00aa0974294906281df20ac2ce85c30e8a1bfc2df8bc90e761bb4349873d1d02061c2e080550f521eec40e876904ba3dec83180e30c8605a425a80ef07e2459225ac7470d6e1d1437f817d096a02f4180416982f20404167816102d1190e06283e5086103be01b818700b2015c02580ef0c861924314805b108610bc5e583e32055210e1a98351215120e60e9850a8f5320ac2ce85bf0b160b742e187450dfe2f242e5864f01c61dd62e080551b311b1616387e48c9f170c39e86e316c6418c12e87c28b97015422883c70eea045412e90fc8b7f20ac16e859d00aa1edc3fc825d0b7e200c2288e8720c516fe2e085c30e7a1b8c02a8b630a53038c6cc43c789123ef216ec82b0b9610fc16e809f013614a42508f6685bb1ea408e852905ba20ac2e5859d00aa20e41e382a90d8a0b14736875f0d3a044c35480e31ed61f921e3c5c10b7e0f1c2968bae878f17042df850105f216742e183e108ee1cf439d87450dc6387c37686ff193a2d8c7248e85078e10bc25884b301d60c3c0ad83ab0c9d20e62e082f90b3a214423b83e110721b142df8cf50fa614041b085c31a521cf439d87450dc61bb437f8b631c9210c421784b101d60c3c080839d0c9f02ec0bf864f06a920e62ce82c50fea1aa47d0869e8f53027c04d85290942162c00b839708e51e6e25883c31ffd1b1602b8055179914a616e85cb105614a436285fb0f3616742dd85c30e8a1bfc41c84b107861efc6bd8fff030e06ac3cc85310f5120e623c877c8f37160415f84830bda16742e1873d0b1637e4238811d0fbe1a747d6854b107207bc3cd46c58b9614a42c586c51bf245ca362c58b013602340098009024e11b42f385eb090201f42ce85bb0d8a3f4c3ba90650f851b1612e8d7b20c6068c0d582290f4203ac3b84529887e20aa16ec82b0b960b74294859d0b7216ec21f85c30e7a1b8c74084250916162436287cf0fda3d9c2eb8ec1109a2a340d184771c9213945c6832d10c6150427f481381d6351a362c6c508ee122c7b388288d8b061c2ce85b90b7610fc2e1873d1d02109421481650916162402c80570d8a3d9c40987c30fca09742eb8ec10e662e340d184cb0a82212486184ff071a368a3e5c48901ea413a362c6e3087e2d8c07587cb0d891d9e5b087668d8b16043ba8483057e17b43d985410d891f2e0c382f900b2015c60a81cd194a368a067c0cf018a0ffa354c25f056d14a6415848f10850b7641585cb0b82167416e843f091e061c75c86a9055216fc7018bd1035e14a443546c58bae2e32354c5cb105610fc2e4873d0dc60b740c38eb9091e015467584511056015442890e316c50c5e2288fde85bb16ec2dc85ef091620ac2e5859d087e124424687cb0f9e09742e4861f0e7a1cec740869305060b741f08f6710990b7617c8a9104761bb40c380550866186418b83550d8a1aa416e8ec103ca42fa548c05515211f2e41585cb087e167466c85c30e761a4c3e5825d039a0a0a3e5c59d087e16ec2e1873b0dda10cc1a7873d1d021eec7e987cb0b3a3fba3e5c05700aa2b1c30c84cb0a621f2a7f7c0550a0a1864548ca9103ca09ba7e9c5bb04be1eca66cc5bb0b72122c02c805700aa0f842118cd921863d9e2c58f669a43099413f4ca580b2015c5e58111194a348407580ed1f8302cc0bf8ebb00b5172e2e5883e9f37)) (q (ReplayFast.packedGroup 6 0x2cc0508191213a40bc61a85010a3230fc1d58f11202630ca782c1e9184d3b860b881089db708c46164ec387363ae618883948d570bec38086631d921aac13b829105b6308461186151cb6030c067429982b2056c610829918613a7e0ae8c249c5b0e7c7164e8586d60db461c84bb187539c60ad82310e01399e1c28f489cbb079c61646cd985e0a446144637863e403a248c0bd079d001660d8c29032202f436686d70e4e1b0c37b83ab00a60dac1e780050a0240d48178c2b048e40c46188163184207741488c2e800b0dac39c8637000a30dc2488c07187938361458c2e9837079c5a84c0788ce308c0ab8c24800b001411980bd073a014c30645159faa1aa2288c5150a2127261c08348931f0b0403b8152930b10541e38ff28c7b029c60f863d1bed25fe4bf8c0706d638324bfc36306ce306a48fc547123d200e40189c9058e25fa4bec97d13f60b1c4e2494d930a253416b898e930b0b441658942928b200c16882cb1289254e4a989849cb702cc0bf4e458906471a1e5c39d0795372e261845c8a430efc6e5852100460d7a709c10f15391a261ce86889c07031430a4ca5994a2d226fcc03d01f5365e02085990b36365a6f7c5cb0a72379636c86cf0729369e02383469b47011407d4d9786360d1a646c0b71edd312e2cc8597191a312c21d81af14f532362cc85970b3610dc21f8c8c9a6f0efc1af4d278b2e0ac454e4d259db60f2a690c5990b360cfa67dc0b70f6e338c5794cf781be049a674c2ad0539339e23d8a3699bf121c8a94a6581d62992626c5c71cba3872225c44b1d892ede03280691eb91d7623c875c96bb0e8c83647bf989a1efa04bcb5d012e2d641018b5e812f08141038bb6812b025c04a879f05d92f4e23f8470976b04b40c04b5d96ba2ed41048bd299bb008c010826c99b3152c7964ccf8a8644ea666c9ed08f22272654d0c9015d22fe2ee899084c711e423b88be81cb098c0728270994b0dac5a04c9d816a016a649c0b7016a2c7a648c5970b36284a35dc6bb0c4932360d78a68991716947598f7a95af079c56b4c51835e06ac495457b8af609ba625c5990b3606bc52e4c47808e311678c81bc93ff151c4ff4c1586e60dd459c4bff847a08bc5924bd1816e338a530c8cd01d629825e6c3db098d2b8e19f8aa087af178c1eb84c69407178c2c28a02958f108420f8b428577097c0f782ba952306bc8b7466f8b5e44d20f5c66f03d52a067708e1c94cb11ec7334a258b360b047be49ff836213624c9c00f1e5d26460d784d8929f073469048778b3e151c877487185c60c22435c59b090217b2322c0c502b21912428c5e70bd60892426c1af11d5210e0228412901b39241f08e5a901704cc0958c449013162c8c1480393fe264416b894e848b09140ff47f98b5e07346f747f587620d723ebc47b0e491f4e3e98131025631423e9cc4b026633ea3dfc7bf18691f3e645812d19211efe649812d19191ede016805a80df00a403747b3834207e23d7c1591f811ea6289859486af0df41ab478f862a0e8c1aa47758052016a12ac485089a046c2608115082a0aa40b982548edf0ebc8864769890a45aa15bc265056d1d9e0b7812689ef018402f8c46837f13dc0df4763804600848be475981763d1237ec19904820762378ca7714ca111454046c5876e0c841af468986d23c7a33ac31b224d193e0278051050505362a5814c8c9311fc24a846c8be709240ef456d81c6331226cc5f30ada13622f9c6890b891736075847b1739172e1cd83ca837f011c0df45bf8b4215442f943298b1e11b42388329224d15fe17083088a531a44760450f899a1c2c3908de509d5141615e830689a716ac3ac44b58cea1b4a246c19b03b910be28f8f04885b00ac063812b0166047c4c9805a86a70df47a74351818e055c08f431786e63da216ec4ab02ba2dfa16ac4bb23450b4e240842c85930734287427b89063cb2130ce7503a741345b141d18a9639020c4c2c5224105f602a811882d311dc73840ff81c63072067c129024d012e067804b086a01542e68118819f20ac025843f00960b742c5882b01fe033c86240ff85ba012c21a805502322894415809f0136016402a8e450942333c2108d3681df42d46fe40cf886a0f1c42f404b85ba03bc0b480cf04c2099c2c5859d105606242dc886f0b7633cc3e8825d0592213c1f0847706a20d4c3b7858900ae012c13d817902fa0b4c34a86ef05aa074c21880ff03a1074e13385bb0fa216746f787f083a309740e981d10a0a3a7c2bf906900763f8a169ce810dc63dec72482d30e4a0b562eb87f085a70cb40d1854109ce13fc433427b87c2439c37d86fd0e063a0437886b71ef610c418082ff04f607a45d242c984ce20ac02b805508a20f1c84390c5199a12cc6928ae3084e3dfc37d426181de05a413382dd19e6162c18b80ef02d2099c06785bb0fa2097416e859d00aa213c1f0842f0dde3a042948270819f0b74077818902d2099c3b7882b0b3a012c43b82c9019e1234427845d08ee0f841b0842f0de61bc43b186fd1cda17cc25984b105a60b541d0817d0c19033e16e80ef02d20b241338cf308a205a413380ef05ba062404f809b0942033c13085bd10de0d4c13b805700aa337c16488770ede20ac42784b5058a0b4c16a829d0222349c654817d01ce185225acf6b1b2e038c147811284c3) (ReplayFast.packedGroup 6 0x1d1c25386b71bf923e621f85c8906305cc25047a98b423ad23b7c5ad0dda1c446ce4739824e05bc23546cd864a38fa363c47b17651b0e77586068d570e1479e464d86e60b7475d8f6e83e3018c5ae418b831619340f84237857a08da353c32506b5125e24b8e448d0b06bc21782748c3711147d346158c2a186c5d381e51a39186e0f481e31749185668d8ba303ce34620a8c54b02a116f62eb8fa68ac306bc12f8eb48a3b150c82145138ade15ac23d8fca89330b040a7442fa08e13b21dbc485098d0ea61c3851f1fd90b6e2c5859305410ace4bf837118210a6624c8bcd014d0a4e1088ee904dd0a2671c90f884830b0411bc54b10d5088e0ba84a083b30e7c0b3870083af02e411b4199857e0c1a0afce230022374206ec0bb1ee9033e02088f8809f0ac42e78114800b00140278c29045e30b2027c005019e3b6c6184005809e001406080dd186e06640af40dd874e03720ccc3ab01bb037461f404f809e3cfc61480cf9c1a2d4474b8f10809f30b40278b5103d2079c0678c27032230a2067c00501222d440f381d91851013e6188f3f1852013c02f8c2300c630dc0308c2b155e40d461785130b7a0a242348594809f09dc0cc8c2102c600140548b51009a1c0431d86630d0a0664610816316a2013c72e8c25185a3a9417d80ce8333013c72e81091e7e1b320b2c3611c69057e61a83851c69001661680050f51009e3008560800b30b47a28b51009a066411582490482091c61f8c2b186201840eb8c390742009c61a81e9184e0644002815f0a0215642aa85f10a7230f461b9013180e3abc619415f84462d42013c02703ae30e40cc82411856092461f80a5185a3d145a8842f0a3e30cc7f682b3186d009e61681990456090461581d7187201840af8c350526009a0afcb510a3e0a640af8c3c804f30cc5a88c2d185e06641208c2b048e30c40f48c2703ae30e41a5830f0722059401387c682cb2d4402685010e72043c36181651841075e0eb8eff18690a4e5a881e9184e064480941d796a2075c111cc2d04461f1c782422396a206641208c2b048e30c4013c0271849075e0cc8249187e09046158061048e30c41158c2d03ae0a4c61b876f18660c3c1114293987e30ac0308315044714041d58f4516a201340f48c27185e404c61983670d8e0d5461d86c3021e18ec0b18c208333015c6168f4516a2013472e8aaf033230e47558c3700c6088c61a83a3062a07a42b28c27185e30fc8178ea910620a441448293046614042898c31184216540b1863b0d860d54214836106da0d9c61e8c3b18663a142e78d708447066461c80571cba0ec4053801d0a3e088a0cccc2d16a22abc0cc8c35073a0b6c28085190a3a144c61f823303d2309c61780051d5220c4148855918620a2461085f10b2a058c61e861b08c630da16dcc2d1efa2d420ccc51f03310ace1d383110a720e546f286d085330e046198b511d3e3e320cdc19b03b508de119863a83330664797415f877a057c1af41659ed2091c1208249186230ac61f816300c232720afc15f18760dd47b48023061a0c8461b839b206a46846158def187d057e1c38f50804f30b411b8061053202cc13b8057009a013c72e81e9185e309c35581910732057c013805b02ca30cc02382b2804f0e6402b804f004e00bc61982b391f210bc61b83a31869057e17d815e82cb0d841b38f07186a30f428f8f5082bf013c72e86230c521a9c33482db019f396c0678c2282430c644e440e182ba40a206ecb51185a079c7bf8c28809f059461a81211846013c1d483a301ba30f2027c04f1f3503762338c36809f057c61e80e1048230ac1248c3f00c23c4c6168f4501ba308402782471862058c320866d0242308c0b28c3508ce1d4461b40e18242308c0708021001a004c00c801f155e07640ed851322f5057e0b28c3501ba10a46104121985a1ea478f81210566007c60d815e8567059461a83ab187e3dfc5a84121803e04841238e0d03b1048678f8c310a3204840b28c35187e0eac0afc0dd1842017c0af80c31e261852090c165186a30fc1d580dd1842057c02f804f1e26030c13b8c2d1e8a1bf431c8c2b0ca60acc09041659f36147c010835f076230e47b480dd1842013c1cc83bd187a059478983b7186e018c38086230042107c1ad8c3b06fe30cc6718b50983709dc0ee47a9983630a206ecc2d183630a400f80db01ba2abc617829103ba14743d44f1f9e3e30927cdcc291e7f306c6164f139f3608ac00f81d91f363c4c61f823f1e7d3c4e7cd822b003e3c4a7cdcc29046a30ac115801f03fd3e36026839f1ed218ec6f2c62719c50666011835f0d8a34dc1ad8399077a30dc61f8c3d1f1a30a40cc8c2b0a720e1c1c08c3b16a230cc25483111bca1d527c6c3bd187a0e647c64e2d82ba38b27c6c387070230ec5a88c3309520c443aa86d903ca1b3c6138395032614e46154f7f985a092428c8f7da05e3c1264ec3a1047e18ea363c02f061e0eac1b2850106aa1b1c3158c9d18593dbe059805a9d5f0d8c7574f6b8c561b7c3a94f4386323d0a7b4c0bb1849397672e8b509e0f0ea461a83ad074a30fc61b8321069139767838e5d18513d9e0d081fe9ebb0e0c3fa4f458172309279fce0d18613cbe28f81da9e3f02e46164f079e0e309220cc48508313c661c18e349e0f2d447838f11984e07a46164f0796a2))) (q (q (ReplayFast.packedGroup 6 0x1ffe61380588fdb015c3f687ff16e2078c5b947ff83ca07a464f47878f1a26443c347f180b20af400480151f2239f23f6c057192e2dbc0f38c988fd3327c5b981e519311f9622c817c8fbf096403f47bb80b200543bdc14d1e4e14122b0c56713710a3e2408fda83171534512409f829e2d540a540598f760a3c04f8059055a1dec0c584510ac2219c42787f109960f842d685d721aa097c77845618ef6062c228856110921fa41f0825f199621922b0c5a10ac11eee14785ad00b2027c3dd882b0ef60ab402a87df10ce1fa421f8e871bd91f7e02c809f055a20fc2b0c5610fbd1eee3cc818a851f1dec147809f00b20ab4431886f0b46171439e8ea70fd91e662258cf48ef714c40c5450b85820882147c52d0317061c3bd81af1036149402c809f055a33cc0c3877b0ffe015c40e85a1051e0a1c0c5861d03d2078c5e3418b813e061c02c828f0fb60a1c1568cf30ffe20746fa87430e2e16843bd81af103606ac3cc854d0346027402a80150596209484d854f174e33c40ff84d10442142c5bd81e303ca416c5cd818b17110a3e02c81870ffe015c02a828f058a0a9c2dd917710490a3e04f8059055a33cc0c387ff103a37d43a386b70e861c5c39e869d0b421dec0d7881b0b32015c02a861d05fe095c12881e91bb6078c5c38bc702b20a3c3dd859507be061c3ed825f1996207a3ddc277030e132428583ab1d5a1aa43ed477b813e01641568cf3030e1dec292881b117e360440f477b830e33cc40e8df50e7a3a0476087da80b31f940c3877b10421eec00480152146027c2e7818700b2015c02a852f0a56206c40e81af039a35046a28cd0986710fc6194dcf81f6045267ac45707aa26e6298915e8fcb3c7404f477b9372027e3bd809f19ea373c2d1818d00aa044c0718ded0fc9373e40880551a53114408c409f813e20fa67ac81108ae05f23bdc05521c61dea49cc5a31a511dee04f881102fa10d43bd8b9d08ee115c415477b88ae20ac13087f084cf11347fa409f99ea24e4717845b19ea015402b876d1272061c717809f002e1f6c69d84531056099c5d7826109161dec1cb917299eb1ffc04e809b0a66373c17a8ed90a563d141688cf49e8b061c02b900310393b662998ed89b9f38bc2d9809b08b2099c24586c2995b0f542b4444b890a112a64ac2431c2131566e782710aee15f4656441b8912106a098cc55026204b464a4c55800a04ac62a4f3f8a72370a756c05f1d593c362568f0c993b02ec64e4f2f8b2a2fe61f78bf89b47121c24c4bf987da009244fc3a1079d1cb63968da309fd13b62db82ad17f213b429588a289db16dc1568f23113a174422d88990b5a0d3c29788a1113e0ccc26586e70e161b2438b84ed06f207942864f23855a16dc839489f913a116422d889f1812226278fc03f03793c4e1ed85689e2311ec07588169e1f0eec1cb4aa580d22a92786c39b017603847874f0782da33da782c4cb035e13b277ad0570b853bae51d847b1175124e23f849308dd3b6e030822d0c7531ae030805d18d53b3e8a389330a8a2a0a763c2c111753abe0d18ec08ff33a5c81e87f89d53181c37f848b17912f3e5e790c685e317ac1d882f09d4f06bc82a4ea58042004407d49b98b820ac244bc89701d626e274fce471b4501ce05680729d2f0b1c15b4e8582f637f272bc591054134ce67b8e57024d341e12f8d03835e34ca666c25f1a65227e666847b08ee227a5cccd071a06079c5cc4e778a86296272ec5cd111d396e2f585e9065213fa722c9df0b9a226a67eccfd11d1224e44980eb136911ae848846a9c7304ac6fe497da09a09ca3adc2cb0eb525364a6897c9c2316342c385931ecd383606d8ee09c171ce42384e0988a238d471f83bd1bc90b5e16b85f69c0b0b5c3944dff81e203dc0124bb582ae2ed2216c15708591936017864c8d1302ec3444df788ee3fa26f8c5a91f7d084e2a282128133007c04c4def857e28c26f4c47b1f7530f623c8fa297b70e8c5ed41bf8b0630f20cbc197037d1dd6055877487af115c1eb435182560d422bfc2a90afd185e2f786169987152c6614de589023f1227bc05d09ed367605f8f969ae3019c7024d338a8644da68ec5491e45346e23d8de89a330e646994099801a026218ec487063933b62a2913899c7151c6764cc3857a08a238fc5430e3d30fe23d8f0c981f0df479e4c05808639da5dac0ad176901be102806e9803010418d834292ff05b480c476d8b161db231fc1670be218fa159c2b312fe0db41b4836518090ace1598c0106e60dbc6074c019c120dd460042b38566382a330c6611be130f62c485910d4d091e12381de98770c647534c39891e330a61bc69704fd30d62d8834f09960734286494f8b5e253a619cecf0b9130c615790da985f12746fb430385c60c0a616c077018130ae15f8ec6859316c41a782c8985316a41658ee3216a39b2613c2bf06150f1e22683c6984b038c8a04c238b3237fa610c2c51b992f7e16382b702562f7a60dc5cf21b517e624285f898230ba484d450989961422159c2b31c21301e8138ef4979b0af4181440581d610124ecc59304d2049c4ec4bb39f0a11ba26dc4db03fd2e9e122821e8547337419242a185420a8c123819a974b091c0f04ba38b4a3b525aec1af155d2d462eb82650e652abe39885df0e161a442bd84ea93930b2c5c98fc90eb6) (ReplayFast.packedGroup 6 0x15be5f0856e97c71a1c3498e4c97c315d41fe4baf88fe382a5d3c1ef18992e6e2a288b885330ba42dd84850936113414c48ef8bae1754477446b8b1e12542358054972334dc7a98602971b40d4110429f8b760aa414f4b89807e3e1a174c2e90abe426a515ca2b14812e1e0488f9696f70cec883487983e621e24f6c43f087627b25b9d11b088a44725abca410bba41c445b42259df20892552c48f1791299626b87c2893716ec175849a945711dc51b4a2981d63f2a512c54314a106265e481891cdd287e23f85ec8377008c00881ba90df175c4374a1d857e441216dc2db0335285e16983b9142b0f9c24080d39c16034c23849d9811e44b24eac2eb05d225fa02bc59b00ad26e608a828d023525fe1e883d9014d25f661680a689b7090c26d495585d2029a1a4c319069124e6250816f08e124361108f1f0449187e30f8a089087210c20a490b9eb21c92483c3e7120d242623d8be2920f166c603488d8ba61754542486f8baa270a433c3e101d625f41ff4865891e30ca431c26308f623220c6c18d1409217e21d8a14905710ec50e450f8a86143a00ac015173d1ffe3ff88a88ec706840fe409d90560274791809d105616cc617885509020f9c2cd84531a9626143b1839708e1215624f8bad02da0b4a427c4cb035e3d8a424c4950bf11ea612e87a8907f166c72a482b941e20a6504861f13222822412c1ef1ae51c6e17182a906111c16382871b1ae50fae1f584149043097c609481f911a11e44cd481d914e11e4503449b8936181a40dc32d10233384546431d887e241a04fc489063a0f1c07a844d0836131c260804108ca027a405c6990a691ffe21d88ae8fdb168c76a400980122a923f2c0091e5d1f6e0048bf88fa3002460247c3801237fa3ddc00913b11ebe004897e878b00241e2429980120a623d0c0091d55033e00480ce8c6f002431b463d801218f23ccc00922f51e360048fc68f0f00245fe477d8012307a384c0091ae11bae0048fc28c1f00245c845298012406224bc0091c65029e00480a6804b002401243eb80120faa0bec54703623c420b0c5290e1d02765028a09013a11d404dc61f0136265a04ec997013a05f4504849702c2187c04d44978b6630bc2cb84950c0e42341fd816d024e0fbc69943fb892a19248ae846e82fb02744cb817d142a120c7f389050a560fec50b417d813a05f415f82af061505f64cb809d092e120c3078a0708ee3f9c025852b02fa240c37a8709108e282a307cfe70096275450f890908ee28a42a285df0d06094c0d58212892f002424185b3092a41443038fc302da125c841846f07da374223ec0eb04c10276502809d08fa284c0c6860e813b002404e849520a22fec1ed83d317fa1594304447d813a11f41798a130c1f2824507861f0dd511f600482bf0906125482890830efa17b41ed83d317fa3fea04ec09d031a11f4307861f8a862832307c09d132e097c0258a65114d11f6515860f17c1063623d88a6813b265c04e8a090c3e0bcc509818d08f9187e4cb809d1412120c2a582c10bda0cfc509845d031a2cea04ec997092a41448468a090efa09643c08f590c3e283c50685a301391e0600485bb0c0e0bac7e1477d8012414424a85850b02125c7e1461f8c3e012c3a68eb7139e28340f78e1d12a9187e025890f12163e4c46d447d9206151c02583e1206d063650982f3009601648a1825f031a2e320b0c47b08ee22aa097c2651d2e0b1c30f816105fe0334097811f0ca211f2375c04b171d15be81b856f1f4d15860d18cc289bb06bc265825d1f52329a1fdd0d5208e211a136c459098d06de1718c2a831b139c65e418783fe0914121860482fb151c2a1890c813b097c41783fb1825026e02586f51cb2435202cca1b229a28aa02ac4950c05012e2eb89968013016400482af00b2002402a87e51056012c0c385d11d16116c5d787db21c60982046c56b0aea3f4203dc3e11f9500562458ff68013002440840138786394a004c7990012120442f847500260164154848300f61f4442780150f1901ee4148f010ef9005e1f08a8c8027004c004401587c203ac65f401382fa114424187fe801301540048d2900121e6400b80150a5a14c426e805900960aa42cd8013002a09b402bc3e70b29002604e879910be0634415836100b2026c04680570026002440587bb022206dc3c386eb057a385403d87ed0c2a15843c046eb8f3220ac0c6809d10161eec0888059036e1e1c154885f06c21e043d0884f0fa203ac37547a18b921cf474087af0f8643e46bd87a1035e308c42447af88f23c023c0c05905f21e343c085a30b920f8449c873d0e761b8c3768b63086200ac3d7478780b20d8417c809b00ae004c09387ed0c2a00ac256815d071e3f046a1812b03ca340204ec1b70f76063440581110f0e015c3f6809d0bda2a5454d877183c62a5a04ec059013a026c04680130012005415e8e150ee11e1e04e809b011a004c00480150fda049c3c3877180f607e45ab80970ee11e1e04d8013024e17a42a0808d0012308c80a8786901706343ffc055002600245f347f197522fd42568bf08f77063402a80130012373a2b0c1330256202c0f38c48831b20fc3cc81b70ffe06342b081110f76016415f885502a5158602c82bf103615842f641b7801200543f881b69037015c00480151f222aac58681e515f1)) (q (ReplayFast.packedGroup 6 0x22da080c5a50b8a1d0c38b8a37140a0b3c2688d2880f30b3401b80070b4a171439e8e810b82351c071814b00f216942e2873d1d02351c12e84870baa155c29282c102023e9c13183f519962e9a131c5a50b8a1cf474090f904c50f1e460834f11510b3e0e68a3684c7098c47342cd800e00dc2d285c50e7a3a042e08d470a62117407181378b820ac408d41018b4a171439d86ed0e861c5c2a2911d120609e452840378b4a171439e8e810b82351c071803700770ac407f40378076169400385d50a62149401b881d16ae16942e287430e2e350201bc5a500f2001c29285310076171439e8e811a8e038c240828f10b60cb4399811d0b4a171439e869d1d2e1cec349825d020217547d3854519163a046a380370c9e1d0c38b86c90cb2223c4cb89a9134a05ec09b84d1102219bc2068e16807700ec00342638b4a171439e8e810e761a4c211403b891217042d285c50e7a3a046a380e310b61ccc8048d98800f0f1c01d8007026b10ec51a412f8882217a01dc3c700f2098c16785c7094600ec2d285d514ba3e9a01dc5a50b8a1cf47408d47191600dc39d869304ba193c3a386b70e3a1a742ea8543099a3f7401d8a1503520fcc7d38a8d01ca04d41f1812f212a184416686730da23b9c6b9905319a90b3e2d280790b8a1cf464581a3025200ec34e841b0582152c2724263859e0f1c1f285d50b4a098c7d385c7a036173470c43e58b4a171439e803b1aa6054a167c2cf0b4a01e42e2873d0d3a322c0d183e50836150416084e59502269a1f2c2cf078e16942ea8c2d1f4d0b3e094803b8b4a3894654803b0b8a1cf438e8fdd099a1cec3498e810baa09746a381a9151a0fcc32783e307ca3ca2080c2cf02020a0220dc5a50b8a1cec349873d1d02322c20d8423858e187220dd0f910990f1e2e082b10b4a171439e8e81078e42f407f43c7878e01e420d85a50b8a1cec349873d1d02187416389a6883716942e2873d1d0217542a184e519510f1e003843f147d0cd63248594829f1c5c28640ff889a046a03cc07901fe053c19a89df087614c41e3433584ba16942e2873d1d02149419a83df10350cd685e8646829f053c03c85a50b8a1cf474083351142204c4f743358a86175444d8ba2829f03fc4df814e81ff03fc03c8334878f16942e1873b0dda1d0c38b873d1d0214941e3881313a235044f843c79132227413c88a2866b0cd42d289d30b861d0c38b8525139e35044f243358b4a274c19a43778e8a1bfc3a186c90962108c1bb43358b861cf481685d51c9e1c9207fc53101fd054e2ea8d9a81ff01e481685d50b4a278c2a18ed480f30cd403c80ff013e337c24385250aae0b044ce85a50b861cec37687430e2e273c13c8ba681ff169407f8487013e155c4ce82c1131623dc0d58ef481ff16942e080ff029501e603c83350d7e17040a585a507e226742e1873d0e0e278c5be89ce829f169460e4079866a1afc2e0814b00f2027c4ce40798b4a1afc2e0814b00f2170c39e87071d02171a03cc9df090e0b040a98079078e1134845841a8297121c22b8fd72012053c0a584c1098e05cc5aa800d02111afe2d280fe866b32ec35f85a5066a27b42e1873b0dda1d0c38b89df139e09e429289e4997714c435f481b9996279235fc9e1066a16944f185d50a86186c4ef43358b4a1afc4e9833519751afe35f80f50912216c399811d0b4a170c39e869d1312062c15d88f48e670f9c8e682d28d7f278c244881a866b441c1968707015e2dec4f14313917e25aa003c5a50b8a1cf47408d47191600dc39d869304ba193c38e85d50a8613347ee882f035235143eb873301ca0c4c00386bf08820cd26a2c0370b8a1cf438e85d5099a3f7441781a90e66032c1898f211e55350e0d78f7a8c3b16947bd861d03c644526a0c4d1039a34a61a7850c9a0336742b44cf58be615a2679c1df0be636d2678c1e71b79171e2e390f911f5171e0d790de87e7150c2e3873b0baa169412e83f31f4d09e61f085a504f1192e1f085a30b921cf44af85d5099a1ccc12f894084f31344665834f0a1a09e4325483987c2332a272cba308ea1392408c4d10aa620e2272cd7b065a1394408431781560c5a44fc0bd113d01be055806e8c931634324426d890e09b204cc021013121fe14a8e0c8f7717547db470982861c22135c26b0f7507c602981f08c3711dc30d4317806a0c5a3c5c87f0f1514762ea851c99db02e473840dd82ba03724c2c3e71309285e2eb9058942b0974676481b8b921cf474087070baa133440d80ae8d8728541cb80a31fe6285a324c5930d861922673c33313450fce266882f07e61862415c4411055126607a8489093132f608c8cbd1dc1005e21d801692d310fc21d896899c3339c45b4cd1917211ec51c4a2987c228a265fcc3f119d32f608d80d10231329e2d285a112f1251671d8a78844b0af42a582250299200e4a28802993f13448224c99893e379252eca5d146931366d28f9e989318041834c2da29628fa615c95d08ee256a60fc88708f22572603c8bd08f628f244dc9df08f6226a52ec47b116918fe1d6863e90ff21fc86b486392b611ec443426384c6218c52e4c0582f63b92528ca5112c22e9e48c89e5174e26a2235c47f08d52ff6112822088d716242354bf9942a3f7a506c9030a8a2832361c4951e0e181a091c123092a1b0a5f3c1ab1af5) (ReplayFast.packedGroup 6 0xb2418e84470a6211045024447800e112429282c9063a445c2e1873b0d2628dc0e6844722291126164831d17ce244a18ec43b05920c744318b9d01d6221a18ec2c9000e0c742d285c30e7a3a04409894717ce1dec43d4447858a141218ec5c1088e0c7429887fe863b16946e942c98a62001c11b87690a4a0b2418e88db089215ac2d085a5183e2562224c5c50e7a3a0487c90ff183e15dc76a431d800e1524164831d0b921cf4224887b08f240fc721886a88931da448a431d85921da42e48e8312e90b26292876905920c7429b8449141914de4ae8a41126e43e2164ca0d0b921cf4740897d0e861c5c292891911ba16840e682c9069e143429b891a92fb43e48d8894091b72454224804b103a2e8c46d4975835643e460f85708ed314c43b4482189a23bc23b4c485000e1da43e7c2bd18451da600382550ed2038c22680810b461f3c41089738882265a3e7cded0f9e23924b4cd5f17e607a46e34959974625d4224895892af39244d14955809620745c7492982de029a48fcbe10e4907fe5c381fe920714c40c748c793ea24a44638c0514c50ff62ee83fd223923de2a388dc83e707cc47248e993423552465c565056523061758954915339cc42848a7973621ea451c34517422f2a382c70521bd227623b891284f3152c13c48998ab614b48c9485f8342061a42dc54b0122090c5fe484d924e10dc496481b85ca0b9c4bf8ffe902310ec52f47d394fa10dc53847cf8ada1bf447947c1910a11e449647bd81a60e5c89380a31fe611b23ccca6f069e286a02cc66100b107862f48e5b09fe019c3c640058fa61f3c002416783c22e940b347618bae17544e547579ade130a0e0ce2903821812398c49b0ef91c7648f8a4e8e2343045fc46ed9ac63c4a370ce2114ad0bc6178835c8d9b24bc62946bfa3222732339cba3082d17d62d585f5186e1d82337c5d3225519863308a6906662932330c333147502be04680ae8cb3443c236464b8a9213fa324c333146500de01b90768c8f13f429a461d96de078c5b845c78a92135c27f45bd8f0e0c1a2bccbc51b120dac6c6456da196433c8728bbe8a370cfc159451385ca18f201bc51303ce00da289cdab1e7e372211ecdc11b7e0d9c5ee423b846a08f411d8db889cb146c36644e1805600a400244b79aea360c6be41838166060a211cbd7181614e460143f78cc20fdc6778bf088373d448108f94881b1c4437043fb88fe0fea1fbd0bb06c62faa1e2c3c5143210dc51143c5887210f452f43138e621c2c19984e90af240da15dccab176103e619e80f9051d01564e78c1713c9008624d85bb08fe125402a8bb307760e5c1fd8021024d09262dd805483b340341e2879881ff168c7dc40af8a263e9a019c8e91c7239d2003c00712c603fc1248475015e00cc2e081d919be063c24a8bfb07a6048e79283fb22e6162c0914249815e00cc003824901ff03fc00388871212256a124c5d503b2447c3f641d98a9a0b041f240ff8066001c42485c112ce0ac44a0856d01fd02be057800712bd059e1248604815f1034019800702021cf438380af065a059c18983f70c95059e2268d4a82771cf40804033800e106c01984751856307c5bd80f510b61ccc08e89570b46170c39e869d183e30ac4a082bb04822372019c0330276001c4b4413b800e106c019895b0b921cec2d183e10a4a25842688e01128100ce003841b0baa00cc88f8b8f0a62255a019c007006610fc4ae40338402001c20d84230b92221c39e87450e8e252c4ae87c10f7a196437f86b702f62f247378301096e122c1cf81670462095c0ec862d006603a43ab8c3d023a0b4a019c5c90e7a196465180330275108e2ea8b7b12ae2e3c2a2818b11b9106e003840d1856307c07a85a31fbe0a3c21a832d1952257a20bc97312d5103600380170baa1fb2080c5a30b89005e2a1895e800f001c2d280170b8a1cf474090f9123500ee51c84771485005e0038017007616942e2873d1d02108a01dc1010b4a171439e8e810075040620d80070b4a171439e8e811a8e1d1c35b8017020210344098a5f1cde0b1c449440d89ca001c00b85a50b8a1cf408085dd0bb213842a68c8b03461b8c46588c3088a1032080c4e10a9a169420d85c50e7a3a040038d4701c6322c0d18017082e16942e2873d1d02351c34e88b902022f7c4d544e5802e001c2d285c50e7a3a0421180071916068c2d285c50e7a3a046a380e309c2153420b80171172290c08084790b7a26aa20bc451067613fc2c7841689c3001c2d285c50e7a3a046a18a4a884722e44098a38880715e42014017800e005c20d85a50b8a1cf474090bd1b461a7408e8e971355005e0038423002e290c23b84e50a9a16942e2873d0dc6111464581a3081b0f842068e48802f108c2d285c50e7a1b8c0038a43149610ec23b8e490b8e176427080168b8f290c23b90f709cb175c4d54423800e090451c441b800e279a206ca8d065a132427f43f389a2154433742278a96089a1f2c59922cd0b3e66f818e859b25fc4be4279976e28c405342638b1a091464a8604839717ac2f481ca829711044cc403b9a8e038c2e0803a826f10fc5194101888210fc50340078b4a171439e8e811a8e038c0038435026d01e62988a12806f2fbc5fb853917a9001e03c8037000e149429881010b9a16942e2873b0dda1d0c38b88a704f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf434e80490bd214141628ebf04860bdc3a58f4b0932153c4dd89b10ad21114703852d01fd07860f082c99d9a1cf474081cb1522436c6a182a9128107860e581e1009240ec5ec823704a90a562a18d4312c509564a28255203630fc70c4255997e299a0f0c1cb1986152c28282c50e96153c789807d001e1dea00ac14d057a00540cc82c504860b845cf827909160f4c8414015890e0af40a6850521b60b1475f8fb30029072e02481cb03c21c744c841e1839621dc54888e4839701245278049122e0124766873d1d0246c44d341bf97720d9c6ac414b81ea0952082c8bf185903fe2e08199058a1cac29a854f0ad20e3c123856c81f3350c47b40f38c9228fa04cccdd064d020615f90b080ab10ec0a540498a4a14c416481cb00aa01241208947058215242dd81870441012616481cb0b76015402489c70132412c07c878d03c2015c19c860e8093152402a8599013242c404081e11cb603cc0a180488103020408280550b82072c16485bb185e3c9450985c9065a1cec22e85990a9242c417481fb01fe0bac14a8601037e00ec5158d6d0b4213440d588e5113a20f470083f5124106fe0e582c905d2251c2dd8c2f065a076c1ae81be852b120c198846f0aca1c2207fc94703960b2417481db0b7630bc1ae909b0a9e02040df803b145603fc17941bf8102170450985c90e861b2439e86e3037e175c5c78e49223906fe0f98295037d072e2fc80548103015404082c90b76126c82884950dd502061f280558592020402a85490b76412c08b886b088242bc0e54441867a0ce420385bb0b32183c279859486f316642ca8a65082906263a386b70e8a1bfc52189e7031222e202ac1050b8214c42648055214a0de202ac4c90a6201542208a1080ab020429890a5090a132421a81051d9a1d0c39d87171c3e15bc02a8bcf12e515be4f38bcf1355132604085310a920414264856f0b1e0cb427f85c709aa2114202458fa14a170c3a1871714b2291c52a89eb117a2844268834f190e14340f38b8a8adf132404085310ade42942e187430e2e1cf4740832d14b226bc52a8a111d8213441a7850d03ca2e2a2b7c54909fe163c13344c9a14a170c3a386b70e76387c3a187170e7a1a747408531020a13242b780550c96471401988b28c9726947848df08adf279c45c8a431d0a26aa264c2df010110163e1828e86f3192c3a485c50e7a1d1c740869d0d6e10fc220899b006622aa14ac6e3123d020604082c9052a10141bc44738bae17544da4405887e00845194379852a020416485bb020a39142e487450e8e1bfc35b8021116206245194081852a0b2404080211d61020621d80810a9a39742e4873d0e761b8c2d183e11c920cb427f84c91c010a5614a8379026f10ec09b4379a14a041414a85c50e8a1bfc1bc8e45147a28cc55288b086f3429414a85c50e761cf43718ed1010215341f08e49065a13fc2648e011cb90a568528105052a171439d8e1f06f210d423f840508e62f3c298814a88e714c44ce44058a6220aa1bcc43b052b020414a90a50a9a04141bc84ff1cb6132408e84051c8a268c67e8a3c880b170c39d8e5d07fb0f847004379852a17ac0828379080a226c60383fd1345101619682950bd642942e1873d0dc604147228957147a0ff6040875b0916130c6ce8cb7198d0de68528379113633446708c0708f615448db888e86f30cb42e1873d0dc6392214ac0810a9a2e3414a89470a9a13fc2c485910a9a0b241108f27132a15b214ac0810a9a08a43768f96837f26644d9834f068a0de2040c5310102170422e8a13037e3b445c785d515f606ac48d41bf9da22dcc20240818102008416440818a620ff433a82c90a9213fc2e08a13037e117426a858f052a0acc0408e071ba23e0423980671fe601248a2878c880b447478088a687fb19d419681050b82284c2e4873d0e8e3a0437186b70ade44741fe84050afa43fc43d46758a9204142cc82c3143d15be7688b930ade231a32cc0a51cd111261a288a317750c762c78e56820b14c4164871b0209045e5fc8fdf1a960c6c36141058b82063c1648449022e041421a831c8c9710fc2208a26820b0b2408285e9857e3a8a082c2c9022e10d41548ea30bd217ac08c8f8b020a0ca4396811a8bf317040c7449389122872226c0d70e59111e5e9867508d90a867d885c6822f149408b844705920a84224c2a921b50b7e22685f905be19d46a542a1822e0b24224830b0926196418486d50397166432581cb0b1e164408682a08dab16642078407022613cc7aa4659822e0b2422484930b12192c20791bb061114de2508f811e15124e08b831d9f122fe216fc44d17f10a565068954822f1704164811708920afc181818e822f0b2408b854d057a088415489471e4e2f3208bc5c10592112414a845d0e36045c2cc864b0b1e16442c482a1063a0c2208bc5c1059211244a381fd052a117483d88f311de15fc72381271d3e0cb476890a50b86045c39e86e305be0c765b4856c85bf1b5432c83df07fa3e9a14ac2df0a920a542cc82c909fe16442c4858f08fe0ca47c582a905410a5614a82df857e0c7214ac2c90e3615243768e9f0a920b242cc82a91c8e15fc1848113024e0b7c14a829b1ef2002c7b98c630925112615482c8888f0afc4e342c9859234e400343e58b82240a18ec54907c90b26164831d12b6) (q (ReplayFast.packedGroup 6 0xc5e0cb8d871af208cc5e2804d017e317c014805d1a3e02a41b98f6f0c460c5c6c883ad02ba1c0218bc0bf18be347c0cb8d87178a00a41b98f6f0376341409683168377189431786231af208cc5e2804d017e317c014805d1a3e02a40dd8ced0e0236140ac8cd701b201c4094902283770e9c2338d8a832f35e41198bc5009a02fc62f802900ba347c0548b0106ae36241d581971b1e0db47b7862319da1c046c2815d02ae05646c88d0519ae353406c808f01161d0443f829b0c6e119471b419786ae36241d58d7904662f1402680bf18be017468f80a90712065c31c862f1a9a011c27e8343037608045bb8ca108c3103c39341979a3e2c040ae815b02ae05646c88d851a0a335c804846108ca3d540868f8b131e065c6a647338b663e547b08604887f1b5c27c41619fc2211a082c1b102c2400201dc105087e1d2401d82130e6519c63388846887f11d476888fd185a04140d8803b199a1cca082c733087e1d6c082873c8eb7263409b85c8820b3a044c68ec103460124082474b8b6e45c23a4c9bd13c11cce4d28477134510fe21f8ed10e5b11d47f344038dd2100a395c22d06611ca60598e9c8a37146c04e45a18a6214942d08a0d1da51c9e27e833e8e3b14bc504470d911603ac4b8470983562472285c54b0a151bf60d781ab12651bb67da8de88dd7177c7e68ed484ff16ac13f91790e5107ae87c825303d503be07791c48dcf1b8c74087d709b711ec26d453b8a8a14ea081c1031799084e12981ab04263ba48d846d596b22d7c0f18b5a80671adc34886a5006516862e28ecd0b4228b2081c5050561031606281028d93123c61446aba24628ea34cc05300c60e8c31d460f8dbe183a33ac1af035623ea339c24105ef137c17b464f826a001a277c1b104be13ba325c611229e0d32324c091011e0bb2322c517204118fe41589f28c230e6c3aa460f86c60f2a2fcc02f00b62f440598d22864b0c945c845e98dfa087a2edc0911ec9167e6408d6b0412375a2c7c2470be639822bac5b70ba115be7a890210c0506fe0df8d568a473acc13a44d98cde1362284c439141d13a63fa90210ad104c600287bf06c604c467f8131189e323a26bc54d09ae06cc27f44e383560c9a26cca89200a2a1c26887ba899f0f9c2cd902721f50de61f38d4b10860ce430783788993234c0758a6a866b064419a448991ae03ac538446b924e03ac4424305813a2772181c2bd06050b6e24785a9060a188214ec5b70b2e0b6c14e43e386660f8a152c5d305490f8e1a785ad1c922034373848b0e2e0f8c301437789d215d41bb870c887f227448a43e38a9e14221bbc6e91bed0cd68d0856885cf122407a898e852b43b440842819c7e3d241de908281f303e45a041e1804631ca0e2ce75184a1aa209ac1350b82137c0e28015035241040cc82e505ce07242dc85fd103614d20e4c54b0c7a458c0c98186838b137c0e282370351071609a80150332068c162833503c2167c766874b173e1cf439d83ad0e0e3a0434990df12c60a5412e911519b63ebc71384f10c9e0a040e481c50072031426785550e4e20ec3084335826a00540d184df19be20a419a83770e7a3b2c4b343778e0e3a0486f8f7b13050cd6766873d1d023b042cf89ab19ce20ba0d4c1b9002904d607281a309b2150c645896281cb005402480e513c622d409a8a3f02f640ec2648335149e10fc61990950916308209ac0e5009204d452e84c9066a06a209ac4c90092039419a8a4f116a20cc14c8a35026a3c0219ac015009203944f188b51d9a0b6607489a683530cd452741898c8a0a02074c73d0e8e3a0434e86b7006503964c8856f099200542a180e514b216ec52188f9087e0622072c56f0a4600542358ecd0e7a3a0407287470d6e1cec70f869d0b3e17742c78033198a3b045b087fd13c2038c07484e309ce06a47ef8e01086a11444e790cd1be2123c1f1837705b230cc3088c9c8b1f17744c489a502f6219219ac5bb066915be16f85238a4615bc2a189908adf22e451c8c3f1485148e29184c90ade008445e456f9322150c4848a388a4722fc766873d0dc63a045ec8543147222e426dc0eb04ea139c5cb446b9522223a19ac59b07ce11ac19a44c9802a001a057c0eb015d131665c856b0aee304a24dc25f064d098e0cf826289331204399408d8bb60232222c47f098d0fd611f863e866302ec716420d8bba083214fc2e3053d0c9e23d8866848716a461c40f986ce2cea00ac049002a090c2e080f90a9640e46f7819905ce0b943be863d103616e429a42f79eb22642179c673171d0b867ab860285931cf434e86a9134d090e07c80150486095617185048487005407c814d03da090c0d782550a9e156c3828991144a1ea44b142558b82012416480148487170400a80f9029a012412182e10ab609146538535003e1414024886f2076171476a873d04aa3a042288d691dc23a1a170c5c100920b26121814d0dfa330c7ff80bf0d560b2481c85c10a6a206c28242c98d32136c2914243857a090c2ad8c49098a14d2121d0390a963ffc78983d307aa1e1c40540f9802a1c6c121899101f2452447b42438b4601244d385c504be1cf474090ff122d07860d78a47147a296422284cd0a86306200ac0150092072e5278e7713210056164801481ff2aac59081e915f100560e5814d03da078400a854b1d9a) (ReplayFast.packedGroup 6 0x50409f8f3a860b028c078845c832f09745f18d468147363c0788a13025a361c71780a3061a36345e28bd10c461ae41a68d8b077224bc25040a39b22363c20e852b1b120d742e880a30b6e314a096c1971b120c146c7812d060a03c46c78a130aea1b32186ce2f125e3e02182c0f108ba09ae297833e83b30db45e2419781e20114798419597a218ac36f8611033d03de1ba8bc481e3065c18280f11b1203dc71a8de481ef3d3c6a540f1832e363c0ca8d8d06d20c14580841d0842364466b80f701e203d40b98f5b1a3e12bc40c8d4b09020f9c13581d914420c342508a270782364c2a88a22861b120404e85bb06f10c160cb8d4b06c2065c6c781951b1a00b42058381178a36241828c5f0f963d7a182c7750c561b7c10cc6891a3d07e62578d1e833f38d46c5419788a2103c6c381951b1a0fc40cb8d891c6a2f146c58371005e2f4418886ba832f103c6c381951b1a0fc41b1830f178a00bc35d8bd0832b00b40ca8f3d234636246c881bb1b22362420e8d8e832b3a3c0ca84351a9506561c5802d181e36242078d8f234604b620e8d9081ab0d5c6c440cf840208141048d771bba34fa066c0b11a4a01c2016c0d518be2f146bc80cd1b22347c0cb8d8d062e033c6bb802d04323532067c04d00c21caa016c02d0122033a06ac0cd09223642067c19f03f103360168317032e347c06d80cf1b0e2f142fc802f0c4619441828d0501aa03347e040d5825a317c68f83051a0a04ac650802d01aa033c6c3830d062e065c5e285f90c461ae40ca8d8d069a362c1908df91c12352a182c0cf1b0e0c5c0cb8bc50bf2188c35c8d8d08ce0cc2096c0cf1b0e0c5c0cb8bc50bf2188c35c8d1f1b1a04b41984195832a341409480cf1b0e00b468f80db062e065c5e285f9005e188c7e08651019b35e417d8d8510fe047c0668cd6832b04a40678d87005a347c06d858d0b260c5c0cb8d8d015202445808bc5009a17e45b6862718be01dc6bc87b308ce35dc6c5839b1db5033e0678bc481b7056c0ac8d8510fe335a067c0cf0232347c4568d89060a01040168d4d032a4042067c04d1a3e00b418b81971b1a02a4047887f01b604246c28269066e328408d802b115a016c6c48623073a0c140678d791b16018c6764337805a023c06d810904d221fc6c28d1f032e363408686771b1e362c031839b032e363421f8d7886630d346c5402d88c6361c19b8d8f178a347c0cb8d8d095e35e40268331062e02a4047808b160212f46c4839d088a364c119889f0842323436b8cd7000200ac0168ced0e021d046508d3f1b0a055c068829b1a0a0c7c23287d0888b065c6c684bd1b120e7419b8d8f178a347c6bc8331062e024c27c8f6f000210fc6c28601088a088a21fc04d19da10fa27cc1971b1a12f46c4839d066e363c5e28d1f0c561b7c27c44bd88c6361c0498f4288c70cdc6c78bc51a3e065c6c684af1af20cc418b830d0bf218ac36f889f0c22364c6c583210a2e3d4a230c3c90736118a19bc17918be12f46c48bc5032e36341ce8317015240743ba430598be2f1401483370c621b44054807117b6118a0bcc4bd06620c5c0548bc5061a361c0bc8d4d00b600ac650838d08c105e60cb8d8d066212f46c4830d1b0e0e7418b80a90c4618ac36f83cf0946347c6bc81971b1a0e74029831701520e3431c8d850d7a364c63a81791b161b4c600417984661b04029878f1f3a14040bc89d7060a1b4e27e8d4c8d7b18044ec4639858a0bec67683090ff50c365e28d89062e02a4017805b0c4618ac31386df032e363468f8d79073a014c18b80a91602172c6c584671a0a017c0ab8ced03ae3b6c6c28d93061a35da307c60f0c5512f61988093160212f2272c5cb1b1512f61c384e51ea10cc61988d91032e36342568d1e86633644198849118bd0cde18b833689232f1468f8317032e36343a986db066f189c3ba4331892236240298d91062e065c6c68d791a3e18e46c58063066e364c1198330866f362c18a8d1f1af22f1402981971b1a364418b854f066e12f46c34337805e184436d86d91e1a07a435e86cf045a0cdc3828ec2897b362c0318d1f1af2014c0cb8d8d062e12f43958d76897b01046a68219097918e60cb8d8d073e0c5c05483cf1a3e2f140cb8d8d062e02a406e8d79012608cc1168d931aee0e5c01182448923364424886391b160c846bc82331e1e364a31cc1971b1a0e7c31c86db0db21af436786d31af118de31b8c5e8da708cc1168bc51b260c5c0cb8d8d0242361c01783111d860cdc0f487048c730c5c0cb8d8d01520f22248c1971b1a36441cf8d7909222f1468f81971b1a0c5c05480dd809a1b6c36b862701ba000402d4491862e065c2488d8c8a2301345e24317832e36340498361062e363c1b783691b0e3ccc6c44463825a362a18bc3170126118c7cc8d8688c7065c6c683a786e22f1218bc1970af10c3664a84630a223cd20cbc1970aca364a096c12d08ce34120ddc429021a335a0cbcbc5017e317c01480a9032e0c3483c805b061a36241d586391b2235e41198bc5009a02fc62f805d1a3e02a431181bb0e02055c682430d862e363c31c8d91097635e4119809307063d4471f8e3513b214041868d8b0bde0e9c1c98f030da518e668f815d017e317c5e283ad1af208cc0cb8d87009a2e04313863720f235347338f8f04023a4231bc7751789))) (q (q (ReplayFast.packedGroup 6 0x28c36c8d8d0176172a058cd87006a362c25184bb1b1a02ae3258bc4814700d46c5802d0146468c6c640a38d9e0d32043c38d071e361c0148d891b1a02ec5e2806f8c1e2f42014c0351b1600b44568d8700de363405d802906c22f145e8862b0dbe172a014c02d000601bc45683bd1c7e0c8c04384190051021e7a8852b000622b4147845c80df0ef425d8efc807b10b45e24035978a00d46c6803d1b0e01bc68f800319422f44311865108ce0d44682406f9a3e00d46c6803d1b0e36442568bc506e2037201acd1f00e63c6401a403d800632840438c5f007a00c40998d1e807b01cc037803c810f01cc1c68041005a01f47c1831b0682062c60040738006046a022c3dd090a0cfa018c0451b1e36340018ca1006201cc6c5839b01ee0332039c07302ca363468f8305178901ce0228d8f1b1a000c65080311b120da41ce80cc808b000c6508031178a0114051406f86fe38d2022cd8d178a2db46c380b106c215e40b283191a32407c31a86df079a128c749852b0632382422e403d9a3e00d65e280351b1202cc01e86290cd2011409484671b2210a47c58cd6808b0ebc0168045071e0f72022c4a3097606040ae8d90807b02cc0018ca10056016c83c831b08d22e146a640358006328468280c70256055c01a86650ca6047a01acbc50166000c6508d0502ae04ac1d7802d0302128c1ee8361085900a66c6802906320e0471a8d8b1d262f1405b84a31c621b64317803518be01046bf4035800632843b58d1e8053361c6c684a3178a2f440ca862b0dbe18446c5852d0d89000e00180350052021c66b80d1008a36341db8bc5007a01ca022c06f1b120ec40558e3f00de36240228029006a000c1918ff51d4902ae1ea8002810f03f4014811880e737e462f402f805e3dba037c0291b1e01146c38365006a00b47af8c5f00de362c5e287750c461ae45ed406f805a00d47af8c5f0052363c0228d87178a10746c8846701e101160148d8f006a000c25180451b1201bc6c68d9d18be01cc5e287750c52107421086691b22335c0b98d1f176a3fcc6824073808a362401481d91b1d01be0228d890052363c01a802d06d201bc36d86271ebe18da037c0451b1200a410c8d8e808b2f1402283571b1901160678c5f007b00a46c783750eea18ac36f86290cd202ac00184a307920e7c1cd8d911b16119c0438d04805301bc02280291de6361a014c003178a033c62f802901560174026803d1b1a12ec68f8d9102ba04b46c583a5062204fc336863500e6190209fc3931b1501ce039824f1af104b603780451c6900f6022806f178a00f41cd819e819f00b401a8f5e80df2f146c4806f1b1a15e41ce803d1b0e02dc01a8003094600b47cb8c5f1eda1dd2037c003097636440dd8d88808b115c001403d8006128c0a440359602000c01a8c5f005a00f43ef4035800604a401a8d87178a347c0228d8d025a0c12022c0451a0a04fc68f8bc5006a361c001848700de363c2078389019d01be0558129094600b41ab8d8906da1dd431286290c5e19a40c082dd02b636446c283b30f5e35dc0378d78808b347c5e280351b0e011400184a3176a199c313877506c204b40a38d8f06da362471585251875051e001840f0976316c6c8810d0632335c2148d88825b121c2639083115a15e2067c557067d01c66c982331af100d601a80ad1a3d00d6001807119ae00d409484a31a3e05645c180cf1af101c60eb8071178a03c6682800309460dcc3ba86290cd2021e5da8d1e80e304a40388d8906ca00d40518bc480e3347c03380350252000c251802d00e218b431986b90cd20604043815d02b636446c283bd08ce1ebc24b8d8b20ee3ae2051c77501563d32001c0f10252028c1b0800318be2f146bc80cf0e9d000e078812d000503c60168f5f178a317c02e800301e2028c1b0802d009a1dd40558627071e0e146c78d89083a36442b385651af2364c11983ab0c7605543d0853705d2314a078c14701e2075e0868d8e825b00f45bc879d16023ce2078cbc5025a361c6c583110006028c1b083851b120e8c0788c5f0eea188c35c839281e3362c0518003070a36241d1812d1b0e00b40a38bc5005e0134031836100ca03c4094813d1a3e34140598f6f0c9a055c3118d910e020ecc0b9822b014d03c601e80f11df6051e00180a319ae0e3c1c28d8f08423622096c0030716028a001cd8d025a363c0fc8d8d1a3e02ec0eb8d9101460d845e28003028e317c3ba83050c561b7c2304003978a363468f80a306c204a4182800318bd0c1605d87750c4a18bc80f400382522f140968d8f1b1a028c1b0813d1a0a055c3ac86670cca189c3298f6f0006047a0ebcd1f1b1a04b46c784a901460d845e280dd8ea6057405d86dd01ba19a40c1815184a235e20a4cbd10c561b7c3aa4147805a3d7a096c0a3025a0e1c6c4412d81460e340964141805a075c1188d93092e3612096cd1f1b1a2f1405d80a306c2361c5e8862b0dbe0f2a051cd1f028200b405180f11d4a043466b812d1e92362421491a31b2104b65e2812d1b0e36341d38d871b1a2f4431586df01660f2c6c48e3509c905065e28305025a361c09481411b1a051c5b68c5e828f00b40a3813d02910506182802d178a02cc0a0830d028e05260a481511e590c360968d87178a00bc094802d18be01c431886270eea3cf483c41419602) (ReplayFast.packedGroup 6 0x3d407085a30a45033e4d280e50346033c76041bb886a3f7a097c1d70376076421a84751d8a22fc09741d98376027c21a8117037607640108a5c83b306ec02a85dd01ca334460381a3099a2ef20ebc021037706ec21a8117007506ee47f803a835b39d44d2419f8efa15a20cac7e90c3a07a40f38c96831b09745b282d12172078c13f418b8bbe3af4348857a830b152c0dc41819d8226920bfd111072d05ae2658d43035e41720b2c253035a19c20b0c161222505660758157835e09d434284030d1d055650b85df03461a9438a822082a310e41f141498b12160c18e414788fe111a0a0c2c104f104fe22c8d3b0d9a1302096c4790412082c86c412b8042282208fc5510339046e08d852f0a4a0ac408f84d703ba000c0038122823f1494297854d09fa047c0018049024725dc0e68a52823f386c2f985e90a16340208dc11b0a5e291208dc0150346322c4ae41199dea269207ec2ab060503de4129067056903c66a590eb051d03860d180e481b7173c5ee40ab9e4628ca02ac47f17f612542608495211a0f5422c80338a6a00862cc8549143e02ac297803317f61254828802107a60f6c2b283fb0c1240240b6878721263662019c0db0a5e149402a8a530b5a038405588bb01e2295c52d89e9135a305c019871881e314bc02a8599015614c445d847f03a228ec2848709093626b2070c52f00aa14c450740dd8066177a06dc2df015702ac063c52f120502ae2a48599143e0afc8e1847f17f6125482883d30f02048a02ac5990a92287c02a82bf000e02ac5fd905104920f6c39840ab80aa170416740558092068c2cc8549143e0384292853101560af40038021214a171439e8e811d82268c02a8e5c8157149407080dd0baa170423f80db000e008405584c1086a031c07890a50a4a17542e1873d0e861c5c07b8c070e4903de2ea8ed5182e3382078c47f0156130421a80e101ba151488e85cd10f502ae06d80070042149407080dd0baa122c85285c50e7a1cec70f80f10e4a151488580ab0e7d03c660385bf19c1036e298852501c2037402481a30b82365474880f1175e0f7c06d848b092a429407b805522de18fa07bc5c301fa1cec6038ce11c3e16fa06dc47f0092365474880f1175e162c1ef80e10a4a03740d184c117661d5c21a90a50afe170c3a18717023203dc5c9854501b621ea08ccc0710c60fcc67040fd81ee2e4c0d38545015503de2e1873d0dc63a048c283ff1dea225a078c47f224e374426140e187ce099c27e804881bb037442480dd07ce01240d1852509fa42947fa8419086a038c6a840dd88fe454c8ac80490346172439e8e8119463b0444940db9a36455206cc34f145d03560758c5481a3181c43f8594804f294c0138002819f168c75940cd92da43e449140cb933e28bc48780c989a214ea063c9030a6206342d08a0e816f135427f40b19b9235840f48bf6806b00d422440ad99e22fa2055c91b0aa22462051c1af035624d2043c8d711a2333c44540738dfa2bb2038c5a9091e0f8421b85d31b3e01ec15287370cde18840ad80bb0de60e8411f8e030861016e0bd90950b920b147548744807b07340014039808e0d0c2278da6806b0d3c457403181d62322017c2950fa500b65fb81e71b9100ae6fd8bf680530e047494027839a2592001c0031a3d00961e080268007144401280291b1a12b405d80351b160e940ae80631c1e00ac6c3802d005e000c1a48070800700a42bc86270052363405d8003194235245e2402f805200946c684ad017600d46c586db1c6100b601280291b1a12b401a8d8b005a02ac6c3402d86c200a40188c5f004a3634256815d000632840168bc5005e021a015c0351b1600940148d8d095a02aa014c02502ba00d46c58003194200ac6c38039007a00a4039836107062f146c480b300b6189c34c4073807a009401a8d8b000632840398c5f015a1dac316851101c101ce01580731b1241e401e8003194200ac6c38039004a057401a8d8b01621a64313805b178901ce0168b011e9200445bc8f3d00fa2d548b34029806a362c031802b1b0e00941d2815d007a00a46c7403d8aca01c2015c003022600ac5e2803d1a0a02cc0268073006a362c01283a502ba018c1ab8d89069e028c3948ec9091e1bdc2b285591b25028e0b58067005a08ac05383b500e100f65e280b3000632840268073006a362c01283a502ba018c1a886550ca20224331815102fd00ae01e8d0500ce028c0b58bc5006a362c01283a500063284016804d005602cc02d86230d821ae4070822b014e0ed41d88d931b120c543c785530729028e0128cd70852035201ec003007a3282043c02b1ede3aec5bf40738006328409481331b3a317a017c1291f2d00a65e2804d06e602cc74d802e804b01cc6c88029004a15e46c88087005a0b52012cd91010e00b416a8003194236445e2802b0166016c3118627005236240188c5f004a335c0ac80b6804b3644051803118be010403280291b1200d46c583a3062a000c6508bc5005602cc02d86230d820d542d6862700a610d4031802d16022c0c05b815701b6056c6828d8501b2402424b829b1b260c7c2818025030a182c06480cb1d2a190a05bc065006a362c1d1805300c61c040a08d788063000c6508133006102c60598bc4814700b405183b3010e02c41ee40a3806a362c0438d870162)) (q (ReplayFast.packedGroup 6 0x1ed208bc11b000203f43ec87e71f4a03ac32d86e516c5000605580010bae04943c880550f0a2d8435281170f0600ec2ef8b610d3e1b94420800100be018462084371c92139c2978788822f045c07190e110810496420812521d2045a092c13900be017409e8055024a28ca09ec0ab00be01740928852827302ac09c8fa50cae3adc5b041399082000407e805f00ba08fc3bc847916c21a8c32e8de9027243a440241258dda2d82055c0850156017c030811b1f4a195c75b8294823700043bf40ab81fa20043f0805f00c23f64351865d0d3e3964000877f1082017c02e8de9024a0084055811a824b210400090d510ae212c29984590e21021607e88008003210407e824f03760004092816d04920214156805f00c601740308c771a2636c40a28ce51bc60b2c10e4085800204940b6824900c61e5404282ad1a5e0bec6e1408580be018c04282ad1a2502160318061010a33941298dac810b018c1568de280031f840b6812502be0bbc02f806300ba00043ea82c7056e345463d86a102860514390855710da3f7443a400182da04940af82ef00be018c02e80611fb20b2c3528d1518f61d940a18145027a32d46988001059e39b2000c05f00c23f643528765000247143e4400180be01847ec86a50d3e1a5c16581290b560994042800103ee00ec25383f1031107de2eb85df0a823cb20afc05f0fb2203c40387b90e5e1a943b282d6824b017c092848b03f6057c0fb87d90f721cbc76f8e0483ef0924092848b03f6057c0fb816d04f2017c03091991882169c2d581b1106e149c3e641f780be018413f879482bf05b4092848b049206ec0af82a4837709243cb82670fb1057e0fd824902be07dc0b68125077206ec358829b222506ee02f805d00c219ec34e8fd920fe06ea0fdc24902be07dc0b681250772203c3d887f703f609b414dc2c5106233a2136c05f00c20ae20fdc7f70f62203c02f87d5058e0adc34e86b12225057e0b6824904da092402f806102be1e5c34d87d882bf05b4092846700be01840af81fb05de1ed41688d0a83f7017c03082d482bf122c02f806105350496030812503f6057c02e8c71028a05b4124821d00c204940fd816d05561f6415a82ef0f6a0b446db42b5855a36ca155c24902da07ec03082a500be1a6a152c05f00c21e5c3ca87b1053716a48cc41fb83f60ad210ec143043909b63d882670fed07ee280812502be05b4124805d00c21b140fd82d9091e09b4635841d069e31bc22d882684db050c0a2821d80be01843d887f7188206c4880886c83f704940af816d0a021b14155805d00c231ac2838c5d03f63b7463441fb85360b72092c15f02da09242cb805d03ee38a467281fb0142049423487630b6e16d408486c5106e087413682a505ba31842838c7885bb17c440787f7058e1f52152cc850852310a10ec483043a050c796415f8492057c0fd81fd014a2d4a0afc05f00c23444030805f02da092402e815f100e21844d287a510ba3f642a286a10cfe14bc628821482bf017c03084f70492057c1528d0e85b3017c030880710c226945d582cf8b4e0ad62958836854b12b467c416d8492165c2d982a5222205b415a8bad03820b3c04c8396859f017c0308d0905162e6215ac16d054a09242d9859700be018415a82cf05ab0ab468442cf8132449a15ac5b3038105b62d9824903820a941558467175a33040b6829b05d90a9612485b300be018c03082a503823432152c249054a0aae2cb8143028a19e42f642a58b66018c02e8061038231b214dc05d00c20ab4633429996c21f8214acfd90fc1093e2438fe7049d09b66328c890a0e320a127c0fd04da0f5422c824f0cf245d2127c05d00c234ec04f8ff909160a5413387e70fba10e412785270fd60ccc671429580be01843cb87950f2616c48cc80550f6109fe3c985ab233109e63ec87b5225e1fda127c7dd00be017441b82f1069e32040a18d1681fb03f4127827188b2075a127c0fd049e21cc7ee87230d4a2d843f9424f804221a208bcfd516c103f607e8841049e018c030811710c2269442e8b610d421c8429f8fdd106e149c42b411780c6018408b87770fde11e429e81bb8a5e1faa08bc1170a5e09c423a847903761e2a138c05f00c22e5208bc52f03ae306c7ac40fd905a210407e824f04e211e413882670b663a2c02f805d0fce03ac6f48e63022d09c63bb826796c2097c34f8e5921fd093e2cb82bf0cf242c207ec6790b2e020407e8c310ee503f6746847900be0174127813901fa196a127c0eb18621e8a07ec6e51cb2075c21a8d4704e215f41ff87c501fa1e8a08bc1d708b61f7408b87e68493120c7f3423f901e0154403422b939212948634229917627a40bd8a4484333bbc114420b8562009a0ffc5e70442179c0ff822883f337046f082fb1a59032e0658a5283b3165c2d98324830b13ec0c241d7855e39e465e830883770af466c411788722f0a07ac0e9037603d421a8116829700840dc41178296045a074c00701d206ec07a809f01ca0084097d041053103a60dd812f086a03a42d187ed0aee40cc60940e98b4606ec07a85c501d2150c010809f116a278c16c8a4e81d3279c07a81bb013e22e452c80e9135506ee21d8a39037603d421d81d7025e150c3f641bb81ea10ec0eb81bb025e299c80d87ec83af015453941bb804203d609b81bb01c6) (ReplayFast.packedGroup 6 0x1962d683fc804f007404b800702021cf4740802703463b0403285bb09ea06cc0da85990fc6440c3f24097a386009c00e85250a5e02a44d680210a5e00744f48a45004214bc00e82290a5e009c0d18ec10d1e1bfc12f80650042421c298868b058a373424584b3087a283a032c021003a14bc063802709fa068c292809714a6467c74086b1135a296c52280ab00ca27a2055c8d71d0a280204bc1a321321cf47408ec101e203a413c40698c8a15a2032c5a7023d009e298852f0a4a008401380650582271c0c789471426117417480aa80cb14bc0248021148a14bc0248531141e14bc024802700ca01a46e6848b2136153c01090870a4a294c00e834f087a1dbc37c8229096501a6297804914b600842978049148a14bc024801d004208a44f480ef13590196010801d0a5e01244f48229004214bc02482c500ca0bfc52286af1c3e17dc52d40658a5e01242988a0f00d2009c2dd854d012e021405b86c30a4a14bc0248a531d8e0d3c2f580690a62153404b808506b6009c06180cb00ce0192065c33d08820faa032c0650f7d030e03484f3004e16ec04b826900ad02de2a685990aae07fc1108409034101a62a68097010a135c03440978a4a251c3358531004214bc04b40278a5e0074158854d004214942988cf3009214bc292802680fb2ff4122805d801e01f410c401d8a62470c2a68599057a17b400e80b7044a032c02e40b7857a08dc8e1850510b602da00ec01d018614bc08140c385ca14c42cc81d1046e470c06180b7019722a40a640c38b32470c11b82e5207214c429280210a9a15a429785fd004a117405b814d036a06cc27a87db04ca034408a40b79e4e3a84150409183620ab47918aef0076006a00ec2550015006e0d8815e801714bc06182e9004216ec00c85490a62284c29280d90016006c06f801d205e0a7c0498090803b036401082e9003214c450985250036152400e401b80364124055c1db0ad9002e29885bb004214942b7800b09fa16642c981a30032284c174819b12220a1c84d80b70195002e2a480d90b22002c00ec0ab01bd002e00c800b003a412468e40df85d216ec31e40d985d6034e24f8dcc8187008400c82828123149400c8549004214c4297856f08ba284c04883dd033e127c30382eb02e20ac44fe8cea8123006429880210a5e1174292856f0b32024405581a309fa02dc065860501861922065c54f1196032a061c76122123eac509845d0ade26e4071829507be030c0f78dba8187284c01d8fcb0f3102de00c8531004214bc509803b0b4607cc2ec85708157024400c8531004214bc292894703b6025e509845d0ad9021619c80b6803314c404284cf0a9214942748f8900320a4c2e38069a096101200cc0351f12152429284e90a5e0cf419c8647009200640558069233a41ea034c5250a9213a432380490042283c529891d00d227dc0d5814480d30d3c21e859e8033294c323801b00d2006403288230f5a074c1a78345012d02ae0428599080e14bc2928647006a1104158848d1a99021601a85b90b7616cc2a4853109d20ac4003808501531f1c105408594a6283c1a78d5917da020e0f48dc0806b0f9c14780d309e60cec292852f0c8e01247498549107e0cf404183390042126406f80350a92376201ad04b0e3612045298e0b1bca326400f80c30bf612742ff80ab03fa021405380350152294c0ca84490c2a036409986d509c2048c62b81e9096d048e5298123047631fc0e3817703e1037e19c84990902015c61780df221a1ce2147c549107e034c208833908161ef2069c549107e12041f3828f01a63cdc3614295808643ea149c3e9065507ce77a81f3171d0a0e298845c84ff220c2e6892484f339744d1426d8372039209cc44302720c4a10bc5dd06020bf410b815b0855099e375856b0aee3ad2132c599089901c60c684d3084a1372000c00100e1093e0008728847f000474e421d80020fd2108c0011c1d08260009096840f000430642058002184a0fdc0010c810226000808883ef0f04300822283df295c48e81ef1359074e4ed81da837706ac6d44189986a1034604416d88a6075a0afc547155d0516129834f1a9d050e0eb85cf061104f62e783f682770f748d18c9a82730ccc2b985d906ed04963a38df48237163c01e40db81b62f9208bc117040e0824589411795d2081457540fd835e2a0a055c5bb0b720774183801f1c29021639c801f03ba07f4126406383a609d2030c5bb12c9017e1d989288003000409d869d0531017629291aa8003021408d800100ba017c3d28fa50cb61b9442080610f263c8c60687a280c3000402e811b00be1e947d2865b1cb221046a1852f0f55017e02e8001108200843d58d3b0f2614ac12e88371a8607342d784cb0d1a1a1c38587170d26375428682830bb2109c26e405d8356094c031811b00be017403082110cfa1a0472c865d1f4a37a405582750f9226fc3e240638356000407e81b91082046c031805d1e460ab4295853315de356c62c8fed180206fc40a817d141103f629788408157097402e806104a606ac1494001800203f43ec811b022e210409280ab00023e940bd865b0cbe197472c87030d6a351c40982ff01c60b145d6848b179210d47ef87e6822f049402a882c815702ac08b80010fed049600080ab0fed045e0008055134a210400081171e46)))) (q (q (q (ReplayFast.packedGroup 6 0x2ab408a8b2281fb10a407e4103877e3d0207ecb1d1546079c58440ef81d217842b4854f0b3217942cb859b01c2146481a8521044203bc37e80a90146069c2148b1d03d22a8a077cafd08522bd2074c5e3086a12fc0748c4b01de107c57e40ef886a03a42cd85e3097e165c509852d0b3217842b481e11a6e2b1a074c0ef01d202f664980bd153503be2f18435097e17842b485990b2e166c5a5841d14262cfc29683bf06be312c0f08af681d3178c21a84bf01fa2ab407486dd0cd203ba07ec0fd06ea040c25480e90db61b74313866917a21edc6a4811702322ae40858ac0823305740c141178b32166c5948c4715d9040e1ba804b0a5a178c21a84bf02062cc459185e1055233d408ac1e7161d040e2cb859b03a903f62cb82f901fa2c8c5698b3105620a3457282fb166903f62f18435097e12a407486db0dba189c33480ef06ea012c29683750b3628cc01d85990b2e1edc5e88d4904ea055c3488a7b024a1bc2077c59b095228cc5478a9d02162a4c545815d01d61d62074c4a9073e16642cd83cf06c20dd41b78ae281c303840748a9503ce2b9a074c1e90ee1038654d8aeb03ca2bfa068c5990bca17840c880d081b3045c55a8ab104062aca06aca9b06e62c6a068c90d0371032e0f08e3e808f011c2cc859b1889026e2cc859701222c9a039c5990b2e06e4039409192a6193c4a6404b812214ac02540919416012c38e8091013501c60d780708123177402580910a5e05ac50440918122012c06580d1127e035469d881e81ab1cb402540d1809614bc504825f0bba213a065c04b0a5e28242ee88e304be213a048c0cb009614bc50488470e1e1a4410091b1037224fc2db80d1130e3a2404840d1908e1c3c34890ff04b6012c0b08165058a070c3a540cb80961c742ee816a8097283c06580d10256012c26f81010e7a187c39240d1941e034445f8a088197032c50480d1941e040439e8e8100923abc4cb40cb941e040439e84df0096187c392803b0ce62072055c15b040d027616581c480c711ec06a402f805e137c031809d015600ec199806502b214ac0a888d48157137c04e8333015229f446b8bc101fa1b1a031c0a90a6629f401780a9091206bc031402f805e02a453882af015625bc295811b14d902ae0548a71055e21c2017ca39015617640548065019629f450088d702f61b9c35886fb05fe0b14303848b005e2f22065c4df0076019406580eb0a5614cc46a83c507c60272065c4df007614cc04e833302ad02ae01d80ab018706bc88c8b5c81571a34348870b0bbe15cc0d784ea8153015401d81010e7a3a0437180c3019602a407584db098902a602a80c3007602a40d780aa8153015405480c302021cf401d87250a8622e2065c0c302021cf405480550076032c0a988c28187030c066c007004e002a061c1010e7a02a402a803b01862424065c01300aa019451989df01ea016a061c8cf0baa386439240b79122038476040af82021cf401d87250157176413340a9800e02ac01380a88157036405482c1044e152c174806501560504049863c815702a4160822705d201940e440a980aa00ec080873d0016242c47789ff10dd023622b839080cb0154030c0610b76001e009800680c3018403285b30b72294c2dd8971039a16740138a71124e134487c85310d1a1e640a7406580c216cc2dc8a53011a16ec2ce80270a62019412e876107c202a447889cb104243e2054c3e1039a02a4487893b069e13445a887130a1902a61f081cd04ba06ac8d881eb064e1a1c3498e011cca134416288d703322802032c9491302009c26888e100ca1a1c8d8406180c216cc526406180c216cc2dc8a53012e0f8451d409789ba17640b540618b660182046c5b3010304dc35540778b2633dc66e91cc806b39442e4401798a20602009c035002e004c03b8237010217ec48380e4810303d403b80350b4608dc02a808118a20462040c03510b204d400980552076005c01a8859026a168c2e187450dfe122c25883c30ad221bc2a08fa680ef004c00b848b006a015401d80e50346020412a81350b46313408c85c30e8a141437f86010f35004e00b80f5006a06dc2d185c30e7a3a04241849d091601540cc879f0f0e06a44c7807705ce038c01d81ad00260302040c0350351005e8408135006a0154040811d05a602a401d80e50346322c4bd8889082e25ac00b80ae8103020401a9081026a21bc02a808d0b02167407a80ab01ca40ec0d180971f4d02ae24181d0811b02048408135006a01543038603058a02342ae906f09060b1409a80350f0e01dc4c780e30a2a250c2d2825d0b8a1cf4740856104e50236072903b011a068c04bcc8b002e25ea046c86f0bbe1a945d186a91285020604b8055006a420409a886f1eb202048b980a9023a423465380ab0a9e42441dd8199011a0e5c2fe861b19ba015c4b5803b174502ae01a9081012e02a408e81350c1203d416282c90b8502a6241846d05c211bc1f68f0e812f00d4136408d94ee24ac53c89a504be327a040c3e700760bca01ac5310b32025c04080f500aa00d401d808d003a149400585a3171e170c39e87431d021c5c05485cd019a02ac2a290f912dd02ae13f89051a82237a054c0f50b46170c39e8e8110f2097c87f80f504fe21f441c8880811b175c2ea84731126023204bc4fb009100d624087cf0069) (ReplayFast.packedGroup 6 0x2412c409180121f42046c0091a65022600480d680e7002479d407180123902037c0091c6d01ae12f89cc80d33b8c101918080cf0fdc025405f8ba601c2029c25d05a21a2a026c2cb02a9011e199804a806b293c86f8a5880671ab437b81fb0412014413e402586de012a004c581004a002401985650c0900ce2c385e5001200d401283d5006601bc2c08f8102e60c1c153809101662a7a004c033006a00941ea8a0307b20ecc00485e30b3216042f285970b3617842c28175044627542898529015211c46e880230562243403940258012178c2c28471006a00942f085690066180403583c1093e157c053806f00d216042c385e50b2e03041838d970722265469382b1162e079c0bc402580d617842b48035006600940fb83d7092d009601280330bc201bc2c085870bca165c29b830702e60a9c158809a804b00d403480090b0a051c04640098066119c03780e1006a0094019816f0b0200241d983d907aa15943d786051f01002677680330bc215a40608008804b00cc01a806900de14b41b0805f004a011c54d8aa3152e2a9c54f8053045e0e8c2b28aa9017a02ac5494047809a011c03780e0809b013401a806900de14b4019805f004a0d840338c93072202240f38b0916162c141ce8231040e000c0b1810f1589022601a8069072201bc296803300be00941b08b1f163a2c645898aff073a08d41038b1702c6043c5644067806605bc01a805f00ce0f641ea877d1f01017e019816f00ce00d403785970bc215a41ec805f049a022460882e51a4e0ac40858b16811300d42f0856907aa3e04019406f806a01bc05a8dd1004614b404481dc816b02d401a806f07aa00cc1d985e30b0a24e205ac03500de0f541ec80330766178444c80890b3602a405a8a9b0b0217942cb85e102ce386c0c88a9904422a54101891c816b166c01a806f07aa0f6401983b30b0217942cb85e1011202d4054889902ce386c00781910442388c06c891c816b022403780b3806a0f5401983b306c217947c0822302de0c1c0488add15aa045c2168b331576044404d40918b32165c0484089806a01bc1ea83d9006616042f080890a5a280c05a80a102ea181405940b581be3e02059c03500de0f5401983b30bc616140ed80231ba224e2044c56500df01a401a83610066122c2cc85e50b3617842b4852d1e36153c8d08cf5206a0884007802300de2a5457b8aeb15ea40945748aed009a0e74148828b15862bc40b18edb0c4e0d1c67d406f8b32165c2cd86fd015201ba034c035070a01a2037c73f014501a62f085690b32040c29081e101c100d6019804b006a01a41b9808900de0d4c77f80d503ce2c1a044c035009601a41b980b480df17842b48121182901a601a804b0b32165c2cd8d21154203d43304035806a2aac019859b0b2e01a4551804b1a422a841b1806f155100d60198035011201a47a78b3a80d300cc2f08401097601a2044c0350066165c2cd80b3011201bc5904089806a0224059c5e100d102262cd85990b2e012c33080a9006600d405983bd0bc6161471a84bb127100d60258033091616642cb859b067e022405a837106ce198459f84bb007600d407940b5809616642cd833f011200cc2cb80fd00df12ec22e40338b32166c07480b5009600cc037833f011303e41b9836d166d01be01985e3098201bc0448033016a03a464880b39dfe079c5864089806602d402585990b362c8419f80d4806702d42cc859b067e01bc08a80b501a203a407780ff0066012c56c836715be16642cb85350a3e2b5a019c56500960d9c2cc85970b361984019815d07a60f6c251804d01122d1411983ad022207a41278abd15ea04a40998ef9156d02262cc85970096166c3308089075a0e945a383a903ce2c42044c1e7011208cc1168b1102362c52044c15d094601342cc824f0252032c072403382ba02cc2518435009a165c58e8565164a0eb408f80890cd2046401981cf0a02087208fcb2517fe08e457f8b130237147c81a40ff816a1002077c5970b36117407783d3163616640f480cb15e503be59b810f08522b2a068c0b501d22c8c2cc859703ce14d4587851f01de2d0a05ac06f071e01bc1ea85970b3602040378565169a046c5a0811f16662c8407480b5009a2d3c296821d0a0e2c3481a80d101fd047e08d806f07aa045408b8b4d1682047c2148ad0823f178c2c2828d201211b208bc59b022d046e1c2806e822b01bc08a83d5071e166c59781178b2e020208acb1701d201bc2cc859b00960cfc594836716563bfc085c1e7000503be2cc859b00960d9c19f8b3c81d301bc2f185970b3603a455580ef0982284a077c5970b360f5404040e9955a03a4547806f01de0e0c08540ef951e03bc085c429154503be2cd85970b320cfc5508059009610d41e1834b02021b2c1bd40e9953a2ab403785e30b2e166c087810b15562a4c2608a8b095628cc20e83f914262a8c1be8aa080df03bc0748115022e324c08d8acf15a20e1c1c68acd00de2b2a08dc117022a0d8408d838d021e2ca45988b2d15b63dac5e8411b822e324c08a836101d22d245978b4d073e042c5708abf079e3bdc6a4411781de03a45478e131555045607485e10ad2178c2cb859b0c8a04546e58aaa822b012c2f185970b36372c65240fd966e2ce41b58aa081df17842b4859901de07840818f1b01fa)) (q (ReplayFast.packedGroup 6 0x3c8c156833f1aba15bc0098d5680c3314433a875d0509017601b800b010e0154299812f002a0544096805d213621646c082c5024a0584090405d806e0064060871b0585006601b800b08ea017429980150032054202ec03700160ba42dd808700ba06e429a85cf00c2180c22f80bd1a9901862b280370b760174043800b0a6a15bc0258f2300c101760438037001616ec73d8534806f00dc2dd8008806f002401b8071004e01740a840378a663c8c013833f055a38bc043856f00960154617803701160f7409e40378a663c8c013833f055a38bc043856f0096019401b80bf027900de29980711e46009c19f82ad010e15bc02582e900fa15940468dd1011e40bc7508036811f08f410f81bf1dae462a046c02303c2061c10f407d8a663c8c013833f055a38bc09e804a80e3009c02a8015005f01c4791802e80ef34b42e78d3480e300544e18a79119e3c8c23e8a66807b00540a880fd007a02ba032c5bb185e0ba40534057934a314450b4019825a3602004c0190a660064297808700aa106c02b800910aa381c28d40098032015c043841b0a5e0024730856500ca146c6d7871080cb006402b80091cc215942978087083601c2004c01900ae075c29780870012106c02a80950c9204ec0cf85e700ca01c61f3851a80cb11c44c2851a80af015c00c852f0372021c2c785cf1a99018619f813c801316cc004817e80af015c299801880af015c02a854b00c2006409d85db017e214403885650e65015e02b80190b66021c7ff853300fa019202bc0190b6614bc043824107ce120442a808d065211b403b805680fb032c84f4065803214bc19f804b027a0262030c0190b6630bc297808700aa02d40e08263030e0fbc1f683e70a960764007819303ea00ec0308e61175a127c22f846502823cb407d821b068e1594299804b026222c445a8887031222da030c0190b6602d402a81c1030e07d4618873303ee401c324854b07da05fc23785eb090601f201ec1b11d821a3434387211d6e097c07b4019810e04bc05780ff00c200f4158801d01fa43e434686870e161a4c423894f02a20b1400c801500ca417c064406181fe02bc043812f00aa17cc0ee8247003e008c3028609002a018424c811d0ece06ec3fc8241033223d2043c5250a5602060a8801500bb341c057401d8a0a0074043854b00ba15a41258081011e436c29a855b16cd02062a5805d0ad2153c00e8087046e0164040809b02a20af45fe81ed0e3e005202ec08101360af42a583db17fa0174793408181aa0202043c0870029024e07580f2810f021c7ff83d107b202a406a809281530af481c85bc81270af42a580871ffe0f645fe81ed195a043c296801d02a21474683811e810f436c282824b057a00740a8854f0a96143c34690390552042c0478093059a021c0818c7d102602a2085c54f01aa00740a882bd0a962ff40f681af0e09040e08082410896020607980f5002a128c00e81030baa08dc0858101010228a206bc17b01ad001e0038a6082a3001c52640d5800e0352035c00700d5053e003884c829b001c0f74147800e45fa0a2c0070e1904de0038228826b001c26c4133800e11aa043c007010d04be0038a52825b001c37e412b800e1c22092c0070f81016600380588247001c3b04121800e42b208fc0070d7d046e00391288233001c7754117800e3b3a08ac0071d8d04460039108821f001c843410b800e4182081c0071c4104060038a3a81ff001c4b240fd800e247207cc00713d103d60038a4481e7001c45d40f1800e2332077c007110903a6003892681cb001c49640e1800e240206fc0071279034e0038a5a819f001c4e640cd800e29fa05bc00714e902be00389ac8157001c47840a9800e252204fc007136d027600388a480b7001c44a4049800e236201ac0071189005e00386e0802b001c52b401386c63562003c007002a00d40098027002e446c0b480eb114d005e0098027002a005c88e4007800e0f940094015806a004c02481a3002a02ba01ac0210025005e00980490346005627e80f08027001c0e5801301ca068c0038ecd002a1cf2009c0ab000e004c04d8017057e016c09489a702021d1c35b873b1c3e1cf474084a3015600d477191691bfa431c39a825104ae0eb40ae87a7047d016e5428935138a084c4fd4035815646c447d40178026040439e869d1d02121c00380ab01be269c527809d13c5004e080873d000e004c0d180158e0e005a009c013000e02ac00a89a70156278c0558a4f02021cf434e8e810582120c04e4017815600d48b789a6802706a4080873d1d02005c39d8e1f000e02ac4468f590e4a293c4d3822b13c5001e05481010e7a3a0400980cd000e090400b80a9013e001e06680070152016c09780e480b7033c009c0cd0152038407a8007002602ac120805b13c5029e46080d3014d016e05581010e7a3a042dd805b016d038607081010e7a3a0405589a72362245a070c0190151037e04d81a8815702ac080873d0e0e068c86f8e811d8226aa055c2f701ca0b0405540d988aa075a06bc0d7041e4362037c06f0379035609480d481af17741068cb30cb6197472c86b504ea04b418040d59d8e02ae2a580aa81a3176c0ed409985660e44025400980120262065c009054503060048562817b00240cd40b58012217a059c0090d4d02ae00490b08137) (ReplayFast.packedGroup 6 0xde22d8000806b00040c880430f8e074c2db8088806300c40018bf103ce3712018c001006214ac0c28334806335746e281e917e1009e00084350b9e01dc15d80991a55007e000852f0026007c388802188a6000200fc00107ce36ba00ec4590001003600082af001900666ab832d177200740468f5d1ab900460188a32801b00040048c270a5e14ac86d81b9061235343358b690032044a002c00d0022049c7bb80050f7e02645b54019803202d200ecd591aae02645dc401b86b2019a00cc16d0001005e0ef81dd0142007c084401584d60002009c5330001002e29780018002009c0404001800203e404080210012034c07e800b0026000407a813701e6006403040138a620202005c0bd010100060048000800f2fcc6f580991be500060038001046e004c096801502a2005c00590df0e1e1a0c0a6821500da124a009c013000208dc003801b02a1001e2928006802f000411b80070a4a045a005c001046e03f2003c01d0002001c2a48021025e14c4005808506b6005c1548cf300ca112200bc12f00ca04ac6ac400b800e068c02a80130222285c01b4007800208dc097811702a2000411b803c80030024003811b000200ec005801d002e0aa407e828901fd002e02080350016068c03c40418016000400e8055037100d60058001003a052c01d400b800e00ec000801d0012005c01a81ab00e6037c07285d3001604cc89280c88017000400e800a806b010457780070076005c01a88168083001c01d80010012005c15f8a17019e0b6c4d240358076005c50b80c0800f040400a80090042029c000804104ea1a1c0a884cd01a6001c12f80ae800f174c1f085a90c31000607c80350002012400380170076175c3a68eb7207e1ac412f8009142e013405b806901d1013601d8017142e175c39b86e90e9a3adc81f86b104be00247248437029e01a4066400181f200d401d8009002e046c000809e809303e401a803b002e0404024800902360006392875f019e00044d24049802e00d401d80090236097c83a8027014d00d60808007002e00d434880af004205442eb85df0026026c07e84ef002900d6010815121aa03e40108151000e002400b80cf006a026c05581b1009209bc3878fea80931a0c35b80210252174c0a884a303623dc40c580ed04a6085a01ac007002e018c02d400781f204040048007002e00d42a582c1009200ec08d80d3009a02ba024c02102a2337c0234035800e005c01a805502a2011c66f80170076015a01ac009023611dc392875f001641d4000806a8017015409640078012005c0098035020201ec003800b00b201240d588168093174c2bb8049086e138a02cc0130012005c02c85d30e4a1d7c03f400b8012037c099800b1b4101fe00980c500920006868800080f700d4010812d002601e604980170246205a003c009019a174c07880e50026005c003817d00f601e40a840358026002400b811b00fe02dc04f80dd006901fe004811b0026005c03f86f50dca032c0608b628197005c0098cc90012046c2a58013002e035203fc0090236152c0098017019601fc06ac05901d60b2c08a81548197002408d8013002e03044d286f5004239640a881af04e90326004800101bd031e0e685f4802f005c08b8055002e045c01080f50202024c13080ae802f009c00b40c581d6035a025c04b17d602546f3404b809602345f6407580ea32ba049c0930201016602c80b6818701c45f640c180b603ac04f40bd8012240a05ac00f003e03ea03fc013199101d65ba80991961016607580488083016406c89bf020203ac020805901b203ca02cc9bf008209c4010801d02a204b409981b90a8e0cfc02c84f11aae1c3c15486911ef60512039c1ab01d1010624382bf00e6121c010809b057e038c47680b50616066469e89bf00fe003c0088041171201d47939127092e397c00a8f1500b20a040968d67084602546b2407f857e038c476809b0616066403f800905523a6205ac48709860afc03940a99122232446986c91141029e0d78150803703f406985d30035018624780611791012e1b1804a813b0da4025409986ce012a04ac36b0095023e1b6804a811b0dc4025408b86e6012a03ec365009501c61ba804a80cb0d3c0254061887a012a02ec4ed0139015600480c6800311dc0004037804200240678525028e047c30b813480331c0c35b8ee48027046416f810e801703bc0bd80e08013004c004800b0a5e3d62009c0090a82002c02e80128013002401b800b0a5e00647918a348033002c00c85d700aa2d74791803a803300dc005852f010e01540308f23007626c44d988e70032211a030c0130482268a01bc00b0026092401b405d858209ea01bc05507e200ec0058533009614bc04380570272110c01b805d035623aa02ec2770bae40fc66486f50dde03b407386e5035624c43d381a50b5a0f841a78e7f0866392c062832f1c7a081201bc00b0a66012c02a852f07e200ec02b81390372021c0258a1713820ab420d91308017002401b800b02a2021c0978117007b02bc08280fc806f0354009402f81f214bc4f140198e1e1a440614013801200dc043800b00ba004c17181430a69004e00c8013018200dc1614013806e002c2dd8055007a00bc02a80870b7600dc005805d2136006442c82c3007a3d6403982c50baa01840dc804b0b76))) (q (q (ReplayFast.packedGroup 5 0x1a1c0298f47075a1a4c0ae8233017200cc6818554801f021c4bc40058002021c4b040018aa2000400189628003000402f8001012e0014000825d07be0f8402a8481082a104c071832d21123c12003c42f1ef5000612e82770aa214042f781cd000e0b448b681970d2a1a5c0718e810d663dec17e81e90092000400b8bc6800f002c02c4001809e0002002c0410001000e03080018012001c00e80870016001c01b8021002a00140018007006e00640078d4d206a3d74008800107ba02fc4ec821f17ea028c2478c508003001c01b80030aca3d740028021086a0ebc00a80191a9a02c481a8951001e00445f68bef000214e43a884b52015004604c8082801f2fac0f48dbe8007006c0038037000a016c018800f00220d74014864501663d440528399003221fc14b800300a2384411d88e903ca2ea43f880bb02b60842008c007006e019c0108014801f001c01b8021001e0d7400a8066801f006c052806d00d10016005800f0036001c0f0803700423f941ad80670096008c0868075004e00ac01f8107007610d401280050992004402e807305f6090a015c007003600dc02d802b00dd003e0038021006e006c26f8fe503c20d6c033802d001e00ae78b802f1011003e01f800709be006c0f0803700423f941ad8067004604340838565034600ec0078025000a360401588d4801f003c003803701a2019a016c01b09be0784003805b006e00847f2835b00ce01bc01f8023021a041c012800500ba00b4017c06300da0f72016c1f900e2011c1e34025807e06e416090a08047078482088350226006c0a4805b012200d43b6401b810e001c01b80250016006c0038023037207842a58039005a019c84f8568805b002401285db1c0e3ddc2b280430059008e012800b1a9a006e0ef81dd014a176c01189930035009600e8007802600f40178025010e1fd400583d307b6001c02284c0805f009425c806a804b021c0188013004900b600180ad00560192003c02f000d00ae001802d0056141c855403d80ee002c043803d004a162c02d80310ace1fd40178cf3002a264c2408843037a353203bc087007a016c48887c712d101c66ef8dbf05f634aa012c02500ee00a40618df2804b01e4012807117d501e66f5808d17e501de04e809517e500be0178bed0116379a017c07d011e2faa006c00d005d01ce00680a88003036c000406d801a1962035c13f0001013e006804e807300e40004069853a000202ec00d00b90196006880280c700348d64061855a000202dc5b70001016600689f880af00344a54055801a277a026c00d13c9012600682ee8087003417a40418b9e000201ec5d10001) (ReplayFast.packedGroup 2 0x4009895e802b001c0048a4e8027097416880c6800f007c0038055002600042d381af033a268a009c007003e002451e40078006002400389670002169c0d7800700ae06744a040078026011c26581af000d00460d780111cd50016043800500022922002c001009a0014008c2d1000209746a181af031a)) (q (ReplayFast.packedGroup 1 0xc0038005001e003412e90b71cd6078c669400f8006001c008800112c10036000800e800f0004043804c80030004003800c8003002c0018007002a) (ReplayFast.packedGroup 0 0x16021c004800114aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26387 : (runProg 6 (evenMask 217) (s26387,get4 s26387 0) p26387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h43 h64 h68 h76 h80 h84 h88 h90 h93 h102 h107 h109 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26387 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4427 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,(R Z5648 u117 117),Z1076,Z1076⟩,⟨(R Z2160 u58 58),(R Z6856 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3257,Z7778,Z3257,Z3257⟩⟩,⟨⟨(R Z297 u102 102),Z4932,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1364 u28 28),Z5855,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7018,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3533⟩,⟨⟨(R u43 Z512 43),Z5245,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6410 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7315,Z2613,Z2613⟩,Z3763⟩,⟨⟨(R Z780 u12 12),(R Z5504 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u116 Z1847 116),(R Z6745 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2949 121),(R Z7584 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u88 88),Z5688,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u43 Z2198 43),Z6884,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3341⟩,⟨⟨(R u71 Z330 71),Z4985,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,(R Z5998 u68 68),Z1390,Z1390⟩,⟨(R Z2452 u107 107),(R Z7097 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3594⟩,⟨⟨(R Z625 u45 45),Z5270,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1698 65),(R Z6518 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z7416 u80 80),Z2658,Z2658⟩,Z3806⟩,⟨⟨(R u65 Z856 65),(R Z5531 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z6775 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7613,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4547 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R (R Z5733 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2250 43),Z6909,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3390⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),Z5016,(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R u126 Z1546 126),(R Z6174 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7153,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3642⟩,⟨⟨Z685,(R (R (R Z5420 u38 38) u93 93) u102 102),Z685,Z685⟩,⟨(R Z1760 u102 102),Z6638,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2772,Z7494,Z2772,Z2772⟩,Z3861⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5572 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z6803 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R (R Z7690 u28 28) u88 88),Z3071,Z3071⟩,(R (R Z4327 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4671,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5772,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u109 Z2325 109),Z6962,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3465⟩,⟨⟨(R u65 Z431 65),Z5220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1585,(R Z6334 u80 80),Z1585,Z1585⟩,⟨Z2566,(R Z7240 u88 88),Z2566,Z2566⟩,Z3707⟩,⟨⟨(R u7 Z719 7),(R (R Z5459 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R Z6723 u68 68),Z1818,Z1818⟩,⟨(R Z2877 u117 117),(R Z7530 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3883⟩,⟨⟨Z969,(R (R Z5601 u38 38) u102 102),Z969,Z969⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z6832 u68 68) u88 88),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z3204 126),(R Z7734 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,(R (R Z5657 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2167,(R Z6860 u68 68),Z2167,Z2167⟩,⟨(R (R Z3261 u125 125) u128 128),Z7798,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4960,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,(R Z5871 u117 117),Z1369,Z1369⟩,⟨(R u126 Z2393 126),Z7035,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3564⟩,⟨⟨(R Z545 u107 107),Z5252,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6422,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2634 u52 52),(R Z7333 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1855,(R (R Z6753 u68 68) u88 88),Z1855,Z1855⟩,⟨(R u121 Z2955 121),(R Z7590 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4514 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u88 88),(R Z5694 u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u43 Z2207 43),Z6888,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3355⟩,⟨⟨Z334,Z4992,Z334,Z334⟩,⟨(R u76 Z1426 76),(R Z6010 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2459,Z7104,Z2459,Z2459⟩,Z3610⟩,⟨⟨Z652,Z5276,Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z6538 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2695 116),(R (R Z7437 u80 80) u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3823⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1995 7),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7629,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,Z4230⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4566,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1174 71),(R (R Z5738 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R Z6921 u88 88),Z2259,Z2259⟩,Z3417⟩,⟨⟨(R u1 Z395 1),Z5036,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1555,(R Z6190 u88 88),Z1555,Z1555⟩,⟨Z2507,(R Z7189 u80 80),Z2507,Z2507⟩,Z3656⟩,⟨⟨Z696,(R Z5429 u93 93),Z696,Z696⟩,⟨(R Z1764 u102 102),Z6674,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7502 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3866⟩,⟨⟨(R u20 Z922 20),(R Z5580 u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2052 u38 38),(R Z6810 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7696 u28 28) u88 88),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4343⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4687,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),Z5777,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2339 109),Z6973,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3472⟩,⟨⟨(R u26 Z457 26),(R Z5228 u93 93),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1597,Z6354,Z1597,Z1597⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7250 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3713⟩,⟨⟨Z728,Z5466,Z728,Z728⟩,⟨Z1823,(R Z6731 u68 68),Z1823,Z1823⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),Z7547,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,Z3927⟩,⟨⟨(R u20 Z982 20),(R (R Z5606 u38 38) u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2117 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3208 126),(R Z7743 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4398 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4470 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1097 u30 30),(R (R Z5662 u38 38) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2180,(R Z6865 u68 68),Z2180,Z2180⟩,⟨Z3321,Z7823,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z321 71),(R Z4973 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,(R Z5963 u68 68),Z1375,Z1375⟩,⟨(R u43 Z2408 43),(R Z7074 u80 80),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3570⟩,⟨⟨(R u76 Z588 76),Z5257,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1666 1),Z6446,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),Z7340,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3784⟩,⟨⟨(R u65 Z840 65),(R Z5516 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u68 68),(R Z6759 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u121 Z2962 121),(R Z7594 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4531 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z5707,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2212 43),Z6892,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3375⟩,⟨⟨(R u7 Z338 7),(R (R Z5002 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6046,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2475 u64 64),(R Z7130 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3615⟩,⟨⟨Z657,Z5298,Z657,Z657⟩,⟨Z1715,(R Z6558 u28 28),Z1715,Z1715⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7455 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3833⟩,⟨⟨(R u26 Z882 26),(R Z5545 u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2010 71),(R (R Z6789 u68 68) u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7646 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,Z4251⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4586,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u76 Z2283 76),(R Z6938 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3441⟩,⟨⟨(R u65 Z415 65),Z5045,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,Z6218,Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z7202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨(R Z702 u80 80),(R Z5439 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u43 Z1779 43),(R Z6713 u68 68),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2836,(R Z7517 u88 88),Z2836,Z2836⟩,Z3875⟩,⟨⟨Z932,Z5588,Z932,Z932⟩,⟨(R u120 Z2062 120),(R Z6815 u68 68),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3120 u128 128),(R Z7708 u88 88),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4362⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4706,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5784 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6979,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3515⟩,⟨⟨(R u76 Z470 76),(R Z5233 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1602 u93 93),Z6366,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7267,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3719⟩,⟨⟨(R u71 Z748 71),Z5471,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R Z6735 u68 68),Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z7561,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4054⟩,⟨⟨Z1044,Z5612,Z1044,Z1044⟩,⟨Z2136,(R (R Z6843 u28 28) u68 68),Z2136,Z2136⟩,⟨Z3231,(R Z7749 u28 28),Z3231,Z3231⟩,(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R Z5668 u117 117),Z1108,Z1108⟩,⟨Z2187,(R Z6870 u68 68),Z2187,Z2187⟩,Z3327⟩,⟨⟨(R u71 Z326 71),Z4979,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R Z5982 u68 68),Z1384,Z1384⟩,⟨Z2435,(R Z7084 u88 88),Z2435,Z2435⟩,Z3579⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R Z5263 u38 38) u102 102),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R u65 Z1689 65),(R Z6498 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2646 116),(R Z7398 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3792⟩,⟨⟨(R u65 Z849 65),(R Z5522 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z6767 u68 68),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7605,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4538 u38 38) u102 102) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2244 43),Z6896,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3384⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5008 u38 38) u102 102) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1471 u30 30),(R Z6110 u80 80),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2482,Z7145,Z2482,Z2482⟩,Z3620⟩,⟨⟨(R Z677 u30 30),Z5306,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1746,Z6610,Z1746,Z1746⟩,⟨Z2735,(R Z7483 u80 80),Z2735,Z2735⟩,Z3854⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5550 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R (R Z6796 u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),Z7659,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5749 u38 38) u102 102) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2287 76),(R Z6949 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3452⟩,⟨⟨(R u65 Z424 65),Z5056,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1569,(R (R Z6306 u80 80) u88 88),Z1569,Z1569⟩,⟨(R u121 Z2547 121),Z7220,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R u7 Z710 7),Z5449,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1814,(R Z6717 u68 68),Z1814,Z1814⟩,⟨(R Z2850 u56 56),(R Z7524 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3879⟩,⟨⟨(R Z964 u84 84),(R Z5594 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 Z2075 120),(R Z6824 u68 68),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z3181 62),(R Z7723 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨Z290,(R Z4923 u93 93),Z290,Z290⟩,⟨Z1355,(R Z5839 u117 117),Z1355,Z1355⟩,⟨(R u62 Z2364 62),Z7002,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3527⟩,⟨⟨Z484,Z5240,Z484,Z484⟩,⟨Z1606,Z6386,Z1606,Z1606⟩,⟨(R u116 Z2598 116),(R Z7295 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3758⟩,⟨⟨Z768,Z5494,Z768,Z768⟩,⟨(R Z1842 u52 52),(R Z6740 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2945 57),(R (R Z7578 u28 28) u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4071⟩,⟨⟨(R Z1072 u117 117),(R Z5639 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2151,(R Z6848 u68 68),Z2151,Z2151⟩,⟨(R Z3235 u64 64),(R Z7760 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4430,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,Z5652,Z1077,Z1077⟩,⟨(R Z2161 u58 58),(R Z6857 u68 68),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7783,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4933 u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1365 u28 28),(R Z5858 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7019,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3534⟩,⟨⟨(R Z514 u12 12),(R (R Z5247 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6411 u28 28),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2625,Z7320,Z2625,Z2625⟩,Z3764⟩,⟨⟨(R Z783 u12 12),(R Z5505 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1849,(R (R Z6749 u68 68) u80 80),Z1849,Z1849⟩,⟨(R u121 Z2951 121),(R Z7587 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4508,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1125 u88 88),(R Z5689 u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u43 Z2200 43),Z6885,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3351⟩,⟨⟨(R u71 Z331 71),Z4986,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R Z6002 u68 68),Z1391,Z1391⟩,⟨Z2454,Z7099,Z2454,Z2454⟩,Z3595⟩,⟨⟨(R u109 Z629 109),Z5272,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1700 65),(R Z6522 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z7418 u80 80),Z2665,Z2665⟩,Z3809⟩,⟨⟨Z864,(R (R (R Z5532 u38 38) u93 93) u102 102),Z864,Z864⟩,⟨(R u7 Z1990 7),(R (R Z6779 u68 68) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7614,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4550 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z6916,Z2253,Z2253⟩,Z3412⟩,⟨⟨Z387,(R Z5017 u117 117),Z387,Z387⟩,⟨(R (R Z1547 u90 90) u93 93),Z6178,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7154,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3645⟩,⟨⟨Z686,(R Z5425 u93 93),Z686,Z686⟩,⟨(R Z1761 u102 102),Z6642,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2777 62),Z7496,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩,⟨⟨Z917,(R (R Z5573 u93 93) u117 117),Z917,Z917⟩,⟨Z2030,(R Z6806 u68 68),Z2030,Z2030⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7691 u28 28) u88 88),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4674,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5773,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u109 Z2332 109),Z6964,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3469⟩,⟨⟨Z440,(R Z5223 u93 93),Z440,Z440⟩,⟨Z1586,(R Z6335 u80 80),Z1586,Z1586⟩,⟨Z2567,(R Z7241 u88 88),Z2567,Z2567⟩,Z3708⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5460 u38 38) u102 102) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z6724 u68 68),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7535,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3885⟩,⟨⟨(R u20 Z971 20),(R (R Z5602 u38 38) u102 102),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z6834 u68 68) u88 88),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u126 Z3205 126),(R Z7735 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R (R Z4380 u38 38) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1089,(R (R Z5658 u38 38) u102 102),Z1089,Z1089⟩,⟨Z2171,(R Z6862 u68 68),Z2171,Z2171⟩,⟨Z3317,Z7799,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z318 71),Z4964,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,(R Z5958 u68 68),Z1372,Z1372⟩,⟨Z2401,Z7060,Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u76 Z575 76),Z5253,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6430,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2635 u52 52),Z7334,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩,⟨⟨(R u1 Z823 1),(R Z5511 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1856 116),(R (R Z6754 u28 28) u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2956 121),(R Z7591 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4526 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z5696,Z1129,Z1129⟩,⟨(R u43 Z2208 43),Z6889,(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3359⟩,⟨⟨(R u7 Z335 7),Z4995,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1427,(R Z6014 u68 68),Z1427,Z1427⟩,⟨Z2461,(R Z7120 u88 88),Z2461,Z2461⟩,Z3611⟩,⟨⟨Z653,Z5292,Z653,Z653⟩,⟨Z1706,(R Z6542 u28 28),Z1706,Z1706⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7445 u28 28) u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3824⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1996 7),(R (R Z6785 u68 68) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R (R Z7633 u28 28) u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4231⟩⟩,⟨⟨⟨Z88,Z4567,Z88,Z88⟩,⟨(R u71 Z1175 71),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2279,Z6924,Z2279,Z2279⟩,Z3422⟩,⟨⟨(R u1 Z396 1),(R Z5038 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1557,Z6202,Z1557,Z1557⟩,⟨(R u57 Z2509 57),(R (R Z7191 u80 80) u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨(R Z699 u80 80),(R (R Z5432 u38 38) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1765,Z6678,Z1765,Z1765⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7508,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3868⟩,⟨⟨(R u20 Z924 20),(R (R Z5582 u93 93) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6811 u68 68),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u116 Z3105 116),(R Z7701 u88 88),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4690,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z5778,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6975,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3473⟩,⟨⟨(R u26 Z459 26),(R Z5229 u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1598,(R Z6358 u88 88),Z1598,Z1598⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7253 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3715⟩,⟨⟨(R u71 Z742 71),Z5467,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R Z6732 u68 68),Z1825,Z1825⟩,⟨(R u57 Z2938 57),Z7548,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z3931 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5607 u38 38) u102 102),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u121 Z2119 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),(R Z7744 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4474,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1098 u30 30),Z5665,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2183,(R Z6866 u68 68),Z2183,Z2183⟩,⟨Z3323,Z7827,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4975 u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,(R (R Z5970 u68 68) u80 80),Z1376,Z1376⟩,⟨(R u109 Z2429 109),(R Z7075 u80 80),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3572⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R Z5258 u38 38) u102 102),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R u1 Z1668 1),(R Z6450 u88 88),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2643 116),(R Z7356 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3786⟩,⟨⟨(R u65 Z843 65),(R (R Z5517 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6760 u68 68),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2963 121),(R Z7596 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4532 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R (R Z5710 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2213 43),Z6893,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3376⟩,⟨⟨(R u7 Z339 7),(R (R Z5005 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,Z6054,Z1461,Z1461⟩,⟨(R Z2477 u64 64),(R Z7132 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3616⟩,⟨⟨Z663,Z5301,Z663,Z663⟩,⟨Z1726,Z6586,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7457 u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3835⟩,⟨⟨Z897,(R Z5546 u93 93),Z897,Z897⟩,⟨(R u71 Z2012 71),(R (R Z6790 u68 68) u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3045 121),(R Z7649 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4587,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1193 20),(R (R Z5745 u38 38) u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u76 Z2284 76),(R Z6939 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3443⟩,⟨⟨(R u65 Z418 65),Z5046,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1562,Z6222,Z1562,Z1562⟩,⟨(R u57 Z2521 57),Z7208,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3668⟩,⟨⟨(R Z704 u80 80),Z5441,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u43 Z1782 43),(R Z6714 u68 68),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2838,(R Z7518 u88 88),Z2838,Z2838⟩,Z3876⟩,⟨⟨Z935,Z5591,Z935,Z935⟩,⟨(R u120 Z2064 120),(R (R Z6818 u68 68) u88 88),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7709 u88 88),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4366⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4715 u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5785 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6985 u88 88),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3521⟩,⟨⟨(R u76 Z477 76),(R Z5234 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1603 u93 93),Z6370,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2589 116),Z7273,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3722⟩,⟨⟨(R u71 Z749 71),Z5488,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,(R (R Z6737 u68 68) u88 88),Z1833,Z1833⟩,⟨(R u57 Z2942 57),Z7563,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4055⟩,⟨⟨Z1046,Z5615,Z1046,Z1046⟩,⟨Z2141,(R (R Z6844 u28 28) u68 68),Z2141,Z2141⟩,⟨(R Z3232 u64 64),(R Z7750 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,Z5670,Z1110,Z1110⟩,⟨Z2188,(R Z6874 u68 68),Z2188,Z2188⟩,Z3328⟩,⟨⟨(R u71 Z327 71),(R (R Z4980 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1386,(R (R Z5986 u68 68) u88 88),Z1386,Z1386⟩,⟨Z2437,Z7088,Z2437,Z2437⟩,Z3589⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R (R Z5264 u38 38) u102 102) u117 117),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R u65 Z1692 65),(R Z6502 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2647 116),(R (R Z7400 u80 80) u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3801⟩,⟨⟨(R u65 Z851 65),(R Z5525 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R (R Z6768 u68 68) u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7607,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4210 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),(R (R Z5715 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2245 43),Z6897,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3385⟩,⟨⟨(R u7 Z343 7),(R (R Z5010 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1472 u30 30),Z6134,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2485,Z7147,Z2485,Z2485⟩,Z3633⟩,⟨⟨(R Z678 u30 30),(R Z5308 u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1752,Z6614,Z1752,Z1752⟩,⟨Z2741,(R Z7485 u80 80),Z2741,Z2741⟩,Z3858⟩,⟨⟨(R Z913 u84 84),(R Z5566 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6799 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),Z7669,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4322⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4658 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1235,(R (R Z5752 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u76 Z2288 76),Z6955,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3454⟩,⟨⟨(R u65 Z427 65),Z5210,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1574,(R (R Z6310 u28 28) u80 80),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z7222,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R u7 Z713 7),(R (R Z5454 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1815 u107 107),(R Z6718 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2856 120),(R Z7525 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3880⟩,⟨⟨(R Z966 u84 84),Z5596,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 Z2076 120),(R Z6825 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 Z3182 62),(R Z7727 u88 88),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨Z294,(R (R Z4926 u38 38) u102 102),Z294,Z294⟩,⟨Z1358,Z5841,Z1358,Z1358⟩,⟨(R u62 Z2367 62),Z7003,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3528⟩,⟨⟨(R Z491 u90 90),Z5241,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1614,Z6387,Z1614,Z1614⟩,⟨(R u116 Z2599 116),(R Z7299 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3759⟩,⟨⟨Z774,(R Z5495 u117 117),Z774,Z774⟩,⟨(R Z1843 u52 52),(R Z6741 u68 68),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2946 57),(R Z7581 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4074⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5642,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2154,(R Z6849 u68 68),Z2154,Z2154⟩,⟨Z3254,(R Z7763 u28 28),Z3254,Z3254⟩,Z4423⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4431,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R (R Z5653 u38 38) u102 102),Z1079,Z1079⟩,⟨(R Z2162 u58 58),(R Z6858 u68 68),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7791,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z4935,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1366 u28 28),(R Z5859 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2386 126),Z7021,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨(R u76 Z522 76),Z5248,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6414,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2629,(R Z7322 u28 28),Z2629,Z2629⟩,Z3775⟩,⟨⟨Z811,Z5508,Z811,Z811⟩,⟨(R u116 Z1850 116),(R Z6750 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2952 121),(R Z7588 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u88 88),Z5691,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u43 Z2202 43),(R Z6886 u80 80),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3352⟩,⟨⟨(R u71 Z332 71),Z4989,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R Z6003 u68 68),Z1392,Z1392⟩,⟨Z2455,Z7100,Z2455,Z2455⟩,Z3596⟩,⟨⟨(R u109 Z632 109),(R Z5273 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1701 65),(R Z6530 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7419 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3818⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u7 Z1992 7),(R (R Z6780 u68 68) u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7623,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4552 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R (R Z5736 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z6919,Z2254,Z2254⟩,Z3413⟩,⟨⟨(R u1 Z389 1),Z5019,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z6182,Z1553,Z1553⟩,⟨(R (R Z2505 u80 80) u128 128),Z7163,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3647⟩,⟨⟨Z687,(R Z5426 u93 93),Z687,Z687⟩,⟨Z1762,Z6650,Z1762,Z1762⟩,⟨(R u62 Z2781 62),Z7497,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3863⟩,⟨⟨(R u20 Z919 20),(R Z5576 u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2035,(R (R Z6808 u28 28) u68 68),Z2035,Z2035⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7692 u28 28) u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4331⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4678 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),Z5774,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u109 Z2334 109),Z6968,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3470⟩,⟨⟨(R u26 Z446 26),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1588,(R Z6338 u80 80),Z1588,Z1588⟩,⟨Z2570,(R Z7245 u88 88),Z2570,Z2570⟩,Z3710⟩,⟨⟨(R u7 Z723 7),(R (R Z5462 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z6726 u68 68),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7539,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3886⟩,⟨⟨(R u20 Z973 20),(R (R Z5603 u38 38) u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z6835 u68 68) u88 88),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u126 Z3206 126),(R Z7737 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4466,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1092,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1092,Z1092⟩,⟨Z2173,(R Z6863 u68 68),Z2173,Z2173⟩,⟨Z3318,Z7808,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R Z4967 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,(R Z5959 u68 68),Z1373,Z1373⟩,⟨(R u43 Z2406 43),Z7061,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3568⟩,⟨⟨(R u76 Z576 76),(R Z5254 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1659,Z6434,Z1659,Z1659⟩,⟨(R Z2637 u52 52),Z7337,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3782⟩,⟨⟨(R u1 Z825 1),(R Z5514 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1858 116),(R Z6756 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2957 121),(R Z7592 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4527 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z5701,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2209 43),(R Z6890 u88 88),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3372⟩,⟨⟨(R u7 Z336 7),Z4996,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1430 76),(R Z6018 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2463,(R Z7121 u88 88),Z2463,Z2463⟩,Z3613⟩,⟨⟨Z654,Z5296,Z654,Z654⟩,⟨Z1712,(R Z6550 u28 28),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7446 u28 28) u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3825⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1997 7),(R (R Z6786 u68 68) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7637 u88 88),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1177 u88 88),(R (R Z5741 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u76 Z2281 76),Z6925,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),Z5040,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1558,Z6206,Z1558,Z1558⟩,⟨(R u57 Z2512 57),(R Z7198 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R Z700 u80 80),Z5437,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u43 Z1770 43),Z6690,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u126 Z2816 126),(R (R Z7512 u28 28) u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩,⟨⟨(R u20 Z926 20),(R Z5586 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6813 u68 68),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u116 Z3106 116),(R Z7705 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4347⟩⟩,⟨⟨⟨Z247,Z4691,Z247,Z247⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5779 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6976,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3505⟩,⟨⟨(R u26 Z460 26),(R Z5230 u93 93),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1600 u93 93),(R Z6362 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7254 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3716⟩,⟨⟨(R u71 Z745 71),Z5468,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,(R (R Z6733 u68 68) u80 80),Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z7553,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3947⟩,⟨⟨Z1023,Z5610,Z1023,Z1023⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6841 u28 28) u68 68),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7745 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4475,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1101 u30 30),Z5666,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2185,(R Z6868 u68 68),Z2185,Z2185⟩,⟨Z3324,Z7839,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z324 71),(R Z4977 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,(R Z5974 u68 68),Z1379,Z1379⟩,⟨(R u109 Z2430 109),(R Z7077 u80 80),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3574⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R Z5261 u38 38) u102 102),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R u1 Z1672 1),Z6490,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2644 116),Z7364,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3787⟩,⟨⟨(R u65 Z845 65),(R Z5519 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u45 45),(R Z6761 u68 68),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7601,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4534 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R Z5711 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z6894,Z2242,Z2242⟩,Z3380⟩,⟨⟨(R u7 Z340 7),(R (R Z5006 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),(R Z6058 u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2479 u64 64),Z7139,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3618⟩,⟨⟨Z665,Z5302,Z665,Z665⟩,⟨(R Z1734 u38 38),Z6590,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7470 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3840⟩,⟨⟨Z909,(R (R Z5547 u93 93) u117 117),Z909,Z909⟩,⟨(R u71 Z2013 71),(R Z6794 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z7656,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4650,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1194 20),(R (R Z5746 u38 38) u102 102),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2285,(R Z6941 u80 80),Z2285,Z2285⟩,Z3446⟩,⟨⟨(R u65 Z421 65),(R Z5047 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1563,Z6258,Z1563,Z1563⟩,⟨(R u121 Z2541 121),Z7210,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩,⟨⟨Z705,(R (R Z5443 u38 38) u102 102),Z705,Z705⟩,⟨Z1788,(R Z6715 u68 68),Z1788,Z1788⟩,⟨(R Z2848 u56 56),(R Z7522 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3877⟩,⟨⟨Z943,Z5592,Z943,Z943⟩,⟨(R u120 Z2073 120),(R (R Z6819 u28 28) u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7713 u88 88),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4367⟩⟩,⟨⟨⟨Z284,(R Z4719 u117 117),Z284,Z284⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5788,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2348,(R Z6988 u88 88),Z2348,Z2348⟩,Z3524⟩,⟨⟨(R u76 Z479 76),(R (R Z5236 u38 38) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1604,Z6374,Z1604,Z1604⟩,⟨(R u116 Z2590 116),Z7275,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3742⟩,⟨⟨(R u71 Z751 71),Z5489,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,(R (R Z6738 u28 28) u68 68),Z1836,Z1836⟩,⟨(R u57 Z2943 57),(R Z7567 u88 88),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4062⟩,⟨⟨Z1050,Z5616,Z1050,Z1050⟩,⟨Z2143,(R (R Z6845 u28 28) u68 68),Z2143,Z2143⟩,⟨(R Z3233 u64 64),(R Z7751 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4494,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,Z5671,Z1112,Z1112⟩,⟨(R u43 Z2194 43),(R Z6878 u68 68),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3333⟩,⟨⟨(R u71 Z328 71),Z4981,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,(R (R Z5990 u28 28) u68 68),Z1388,Z1388⟩,⟨(R u109 Z2441 109),Z7090,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3591⟩,⟨⟨Z599,(R (R Z5266 u38 38) u102 102),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z6506 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2648 116),(R (R Z7412 u80 80) u88 88),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3803⟩,⟨⟨(R u65 Z853 65),(R (R Z5528 u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R Z6771 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7608,Z3018,Z3018⟩,(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5716 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2247 43),Z6898,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3386⟩,⟨⟨(R u7 Z344 7),(R (R Z5011 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1541 126),Z6142,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2491,Z7148,Z2491,Z2491⟩,Z3635⟩,⟨⟨Z683,Z5312,Z683,Z683⟩,⟨Z1758,Z6618,Z1758,Z1758⟩,⟨Z2744,Z7489,Z2744,Z2744⟩,Z3859⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5568 u93 93) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6801 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),(R (R Z7688 u28 28) u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4325 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5768,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2289 u107 107),Z6959,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3456⟩,⟨⟨(R u65 Z428 65),(R (R Z5211 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1577,(R Z6314 u80 80),Z1577,Z1577⟩,⟨(R Z2556 u117 117),Z7223,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3692⟩,⟨⟨(R u7 Z714 7),(R (R Z5457 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1816 u107 107),(R Z6719 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2859 120),(R Z7526 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3881⟩,⟨⟨(R Z967 u84 84),Z5597,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2078 u102 102),(R (R (R Z6829 u28 28) u68 68) u88 88),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 Z3191 62),(R Z7729 u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4927,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1362 u28 28),(R Z5848 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2370 u38 38) u45 45),Z7005,(R (R Z2370 u38 38) u45 45),(R (R Z2370 u38 38) u45 45)⟩,Z3530⟩,⟨⟨Z493,Z5242,Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6390,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z7300 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3760⟩,⟨⟨Z778,Z5498,Z778,Z778⟩,⟨Z1845,(R Z6743 u68 68),Z1845,Z1845⟩,⟨(R u57 Z2947 57),(R Z7582 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4078 u38 38) u102 102)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5645,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2157 u58 58),(R Z6852 u68 68),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3255,(R Z7765 u28 28),Z3255,Z3255⟩,(R (R Z4425 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R (R Z5656 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2164,(R Z6859 u68 68),Z2164,Z2164⟩,⟨(R (R Z3260 u125 125) u128 128),Z7793,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4955 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1368,Z5868,Z1368,Z1368⟩,⟨(R u126 Z2390 126),Z7026,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3563⟩,⟨⟨(R u76 Z525 76),Z5251,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6418,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2632,(R Z7332 u88 88),Z2632,Z2632⟩,Z3776⟩,⟨⟨(R u1 Z814 1),(R Z5509 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1852 116),(R Z6751 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2953 121),(R Z7589 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4098⟩⟩,⟨⟨⟨Z35,Z4511,Z35,Z35⟩,⟨Z1127,Z5692,Z1127,Z1127⟩,⟨(R u43 Z2204 43),Z6887,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3353⟩,⟨⟨(R u71 Z333 71),(R (R Z4991 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,(R Z6006 u68 68),Z1393,Z1393⟩,⟨Z2458,Z7102,Z2458,Z2458⟩,Z3606⟩,⟨⟨(R Z646 u93 93),Z5275,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),(R Z6534 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2694 116),(R Z7420 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3821⟩,⟨⟨(R u26 Z869 26),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u7 Z1993 7),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z7627,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4229⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4562,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R (R Z5737 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z6920,Z2256,Z2256⟩,Z3415⟩,⟨⟨(R u1 Z392 1),Z5020,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,Z6183,Z1554,Z1554⟩,⟨(R (R Z2506 u80 80) u128 128),Z7167,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3651⟩,⟨⟨Z695,(R (R Z5427 u93 93) u117 117),Z695,Z695⟩,⟨(R Z1763 u102 102),Z6670,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2790 62),(R Z7501 u88 88),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3864⟩,⟨⟨(R u20 Z921 20),(R Z5579 u93 93),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2048,(R Z6809 u68 68),Z2048,Z2048⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7693 u28 28) u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4686,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1250 57),(R Z5775 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u109 Z2336 109),(R Z6972 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3471⟩,⟨⟨(R u26 Z450 26),(R Z5225 u93 93),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1589,Z6350,Z1589,Z1589⟩,⟨Z2579,(R Z7248 u28 28),Z2579,Z2579⟩,Z3712⟩,⟨⟨(R u7 Z725 7),(R (R Z5463 u38 38) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z6727 u68 68),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7541,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z3919 u93 93)⟩,⟨⟨(R u20 Z976 20),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z6836 u68 68) u88 88),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z3207 126),(R Z7741 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z5661 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2177,(R Z6864 u68 68),Z2177,Z2177⟩,⟨Z3319,Z7814,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1374,(R Z5962 u68 68),Z1374,Z1374⟩,⟨(R u43 Z2407 43),Z7063,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3569⟩,⟨⟨(R u76 Z582 76),Z5256,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1663 1),Z6438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2638 u52 52),Z7338,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3783⟩,⟨⟨(R u1 Z827 1),(R Z5515 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1861 116),(R Z6757 u68 68),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2961 121),(R Z7593 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4530 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z5703 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2210 43),(R Z6891 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3373⟩,⟨⟨(R u7 Z337 7),Z5000,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1439 76),Z6030,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2472,(R Z7129 u28 28),Z2472,Z2472⟩,Z3614⟩,⟨⟨Z656,Z5297,Z656,Z656⟩,⟨Z1714,(R Z6554 u28 28),Z1714,Z1714⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7447 u28 28) u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3830⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u71 Z2007 71),(R (R Z6788 u68 68) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R Z7639 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4250⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4582,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1183 20),(R (R Z5742 u38 38) u102 102),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2282,Z6927,Z2282,Z2282⟩,Z3427⟩,⟨⟨(R u1 Z402 1),(R Z5043 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1559,Z6214,Z1559,Z1559⟩,⟨(R u57 Z2515 57),(R Z7199 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩,⟨⟨(R Z701 u80 80),Z5438,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u43 Z1773 43),Z6698,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2825,(R Z7515 u88 88),Z2825,Z2825⟩,Z3874⟩,⟨⟨Z928,(R (R Z5587 u38 38) u102 102),Z928,Z928⟩,⟨(R Z2055 u56 56),(R Z6814 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3117 116),(R Z7707 u88 88),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4350⟩⟩,⟨⟨⟨Z268,Z4702,Z268,Z268⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5781,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6978,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3512⟩,⟨⟨(R Z462 u12 12),(R (R Z5231 u93 93) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1601 u93 93),(R Z6363 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2585 u58 58),Z7265,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3718⟩,⟨⟨(R u71 Z746 71),(R Z5469 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,(R Z6734 u68 68),Z1829,Z1829⟩,⟨(R u57 Z2940 57),Z7557,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3967⟩,⟨⟨Z1032,Z5611,Z1032,Z1032⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6842 u28 28) u68 68),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3211,(R Z7748 u28 28),Z3211,Z3211⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4486,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1102 u30 30),Z5667,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2186,(R Z6869 u68 68),Z2186,Z2186⟩,Z3326⟩,⟨⟨(R u71 Z325 71),(R Z4978 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1381,(R Z5978 u68 68),Z1381,Z1381⟩,⟨(R u109 Z2431 109),Z7082,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3575⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z5262 u38 38) u102 102),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u1 Z1675 1),(R (R Z6494 u28 28) u88 88),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2645 116),Z7379,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3789⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z6764 u68 68) u80 80),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7602,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4535 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R (R Z5712 u38 38) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2243 43),Z6895,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3382⟩,⟨⟨(R u7 Z341 7),(R (R Z5007 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u30 30),Z6074,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2480 u64 64),Z7141,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3619⟩,⟨⟨(R Z676 u30 30),Z5305,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1735 u38 38),Z6602,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2720,(R Z7471 u80 80),Z2720,Z2720⟩,Z3841⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5549 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R (R Z6795 u68 68) u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z7657,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1199 20),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u76 Z2286 76),Z6946,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3451⟩,⟨⟨(R u65 Z422 65),(R Z5052 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R Z6298 u80 80),Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R Z7217 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨(R u7 Z707 7),Z5447,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1813 u107 107),(R (R Z6716 u68 68) u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2849 u56 56),(R Z7523 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3878⟩,⟨⟨Z956,Z5593,Z956,Z956⟩,⟨Z2074,(R Z6821 u68 68),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7714 u88 88),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4370 u93 93)⟩⟩,⟨⟨⟨Z287,Z4730,Z287,Z287⟩,⟨Z1341,Z5838,Z1341,Z1341⟩,⟨(R u62 Z2360 62),(R Z6995 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3525⟩,⟨⟨(R u76 Z481 76),Z5237,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1605 u93 93),Z6382,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2596,Z7287,Z2596,Z2596⟩,Z3756⟩,⟨⟨Z762,Z5492,Z762,Z762⟩,⟨(R Z1839 u52 52),(R Z6739 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2944 57),(R Z7568 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4067 u93 93)⟩,⟨⟨(R Z1070 u93 93),Z5636,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2147,(R (R Z6847 u28 28) u68 68),Z2147,Z2147⟩,⟨(R Z3234 u64 64),(R Z7758 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4498 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u88 88),Z5687,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u43 Z2196 43),(R Z6880 u68 68),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3339⟩,⟨⟨(R u71 Z329 71),Z4984,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,(R Z5994 u68 68),Z1389,Z1389⟩,⟨(R u109 Z2443 109),(R Z7096 u88 88),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3593⟩,⟨⟨(R Z621 u45 45),(R (R Z5267 u38 38) u102 102),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1695 65),(R Z6514 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2649 116),(R (R Z7413 u28 28) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3805⟩,⟨⟨(R u65 Z854 65),(R Z5530 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z6772 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z7609,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4212 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4546 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R (R Z5732 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2248 43),Z6900,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3388⟩,⟨⟨(R u71 Z364 71),Z5015,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1542 126),Z6154,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2501 u128 128),Z7149,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3641⟩,⟨⟨Z684,(R Z5419 u93 93),Z684,Z684⟩,⟨(R Z1759 u102 102),Z6634,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2745,(R Z7491 u28 28),Z2745,Z2745⟩,Z3860⟩,⟨⟨(R Z915 u90 90),(R Z5570 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2022 71),(R Z6802 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3069 u107 107),(R (R Z7689 u28 28) u88 88),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R Z4326 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5770 u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u109 Z2322 109),(R Z6961 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3458⟩,⟨⟨(R u65 Z430 65),Z5212,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1584,(R Z6322 u80 80),Z1584,Z1584⟩,⟨Z2560,Z7224,Z2560,Z2560⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R (R Z5458 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),(R (R Z6720 u68 68) u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2860 120),(R Z7527 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3882⟩,⟨⟨(R Z968 u84 84),(R (R Z5598 u38 38) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2083,(R (R Z6831 u68 68) u88 88),Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7733 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R (R (R Z4378 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4931,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1363 u28 28),Z5852,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7016,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3531⟩,⟨⟨(R u43 Z509 43),(R Z5243 u117 117),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6406 u88 88),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R Z7302 u80 80),Z2611,Z2611⟩,Z3762⟩,⟨⟨(R Z779 u12 12),Z5502,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1846,(R Z6744 u68 68),Z1846,Z1846⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7583 u88 88),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5646,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2159 u58 58),(R Z6853 u68 68),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3256,(R Z7767 u28 28),Z3256,Z3256⟩,(R (R Z4426 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26387 ok26387)
