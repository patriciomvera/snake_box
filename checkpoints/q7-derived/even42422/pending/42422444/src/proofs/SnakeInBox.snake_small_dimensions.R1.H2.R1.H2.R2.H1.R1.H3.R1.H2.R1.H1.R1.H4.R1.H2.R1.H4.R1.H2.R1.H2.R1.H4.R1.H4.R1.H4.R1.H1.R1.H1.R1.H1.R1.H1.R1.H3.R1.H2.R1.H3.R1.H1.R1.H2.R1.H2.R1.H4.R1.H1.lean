import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s37817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 999903581216161818) (lf 90117)) (node (lf 53330676293661) (lf 819749694476828716) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 1103469878763061256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 134703731245130) (lf 15906676909) (lf 15906676909))) (node (node (lf 1138699) (lf 1035927978913873974) (lf 101166210678822) (lf 1138699)) (node (lf 7046832165) (lf 1035927976698970166) (lf 7046832165) (lf 7046832165)) (node (lf 14966972615) (lf 1130493676355878932) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437720) (lf 738665112659066888) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 130856783380590) (lf 1812111379)) (node (lf 11745452199) (lf 1026943867054456890) (lf 11745452199) (lf 11745452199)) (node (lf 15101272265) (lf 134700510019610) (lf 15101272265) (lf 15101272265)) (node (lf 3440925) (lf 666609717644263436) (lf 3440925) (lf 3440925))) (node (node (lf 50029725442067) (lf 774704901707366428) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 8486529204579442917448) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13134568226422340206660) (lf 1130500274902138922) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375437) (lf 6125039689778361270292) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1138823) (lf 85766202163211) (lf 909828290536620064) (lf 1138823)) (node (lf 2885984291) (lf 94565114052652) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 1103490769484300296) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 6051162634893771505672) (lf 974947) (lf 974947))) (node (node (lf 702640716170477700) (lf 119855827861562) (lf 122056931606566) (lf 702640716170477700)) (node (lf 783720904639398026) (lf 9150539923744552026166) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 134705073782804) (lf 14698586323) (lf 14698586323)) (node (lf 1126034063100707004) (lf 828759097586614280) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 5704425477) (lf 1117009265149542484) (lf 1071978769856446526) (lf 5704425477)) (node (lf 483379) (lf 109958276907072) (lf 483379) (lf 483379)) (node (lf 122610245001371) (lf 1103492970118201376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 828750301761896460) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 954848888547131420) (lf 1286173) (lf 1286173)) (node (lf 12819218590) (lf 8412724220483030745172) (lf 12819218590) (lf 12819218590)) (node (lf 56631493189671) (lf 134705074012208) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 7969885233938512265236) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 1116978478823964700) (lf 7453250307880231714852) (lf 1409392645)) (node (lf 1351717) (lf 1035922479141011500) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1130488178260787212) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 7969660047360073564168) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 109960223064128) (lf 855785096081817648) (lf 1302673)) (node (lf 97318390292645) (lf 1035927976967716918) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 134702523662358) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 855758702970912776) (lf 3547567) (lf 3547567))) (node (node (lf 10671546515) (lf 1035947770123173978) (lf 122059079090246) (lf 10671546515)) (node (lf 11437512784544503578662) (lf 1026940568519524416) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 1103486373316771876) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 7453250294686092181516) (lf 3359031) (lf 3359031))) (node (node (lf 103914654638229) (lf 7822320292945868685340) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 1035953265466703958) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 134706147819630) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 7010555464011580047382) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7231862348606289805445) (lf 94567328989228) (lf 972867686445547556) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 100059853570102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315431437) (lf 1103492968776024076) (lf 7315431437) (lf 7315431437)) (node (lf 974935) (lf 6051252706886319079432) (lf 974935) (lf 974935))) (node (node (lf 3288473613) (lf 136347495432203) (lf 909831590682116158) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 109958276907066) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769431) (lf 1130493676758532122) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 122054918340616) (lf 3293455) (lf 3293455))) (node (node (lf 14563942549) (lf 1117015862219309152) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322647) (lf 8412670170690432434248) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272225) (lf 1130500274633703462) (lf 15101272225) (lf 15101272225)) (node (lf 3440961) (lf 999917873928011788) (lf 3440961) (lf 3440961))) (node (node (lf 2080595991) (lf 1035913683047989276) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 1026943867457142880) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 134705074176068) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 7231844337501482516506) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 972862188887408666) (lf 155659)) (node (lf 87046201075363972919820304) (lf 94562295431212) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927851487757353094) (lf 1103473177297993736) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449960527) (lf 138003609223256) (lf 7449960527) (lf 7449960527))) (node (node (lf 614411) (lf 1116992772206690358) (lf 999903582021468198) (lf 614411)) (node (lf 1333122667527847972) (lf 900819986804178998) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1695945) (lf 1130496974890811412) (lf 1695945) (lf 1695945)) (node (lf 136905573990584) (lf 7010510420318724866056) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10403094675) (lf 981901276328181844) (lf 999906882167013438) (lf 10403094675)) (node (lf 16040452263) (lf 1035953265466703930) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1130493677161185312) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 6125012663782550487052) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 9150620998433449492552) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134568226422339960868) (lf 1103492970789290026) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3391829) (lf 7231844334202947633172) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 85770967367708) (lf 882793494874718240) (lf 1204363)) (node (lf 3422904355) (lf 8412616112101741101100) (lf 3422904355) (lf 3422904355)) (node (lf 12101532535098123534404) (lf 1103500665089097736) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 811059) (lf 7231754255613330292744) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 125351036928011) (lf 891813892698193962) (lf 139275)) (node (lf 1417261) (lf 100062672371766) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 1103512760522489876) (lf 14698569875) (lf 14698569875)) (node (lf 25636552766) (lf 7969786148149640167432) (lf 25636552766) (lf 25636552766))) (node (node (lf 117108525670547) (lf 125353386082390) (lf 891820485338775620) (lf 117108525670547)) (node (lf 12282388643) (lf 1008922871206674496) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 138003608764448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440941) (lf 7453205258689818394636) (lf 3440941) (lf 3440941))) (node (node (lf 18143888187405) (lf 1026906483658801180) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 8486529211176512684116) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214755541699262988326) (lf 1130534360165761072) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539291) (lf 972858890352525332) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630683653) (lf 94567328645164) (lf 7453277329477995986980) (lf 4630683653)) (node (lf 827429) (lf 981879283881033772) (lf 827429) (lf 827429)) (node (lf 7181393995) (lf 1130493675819008012) (lf 7181393995) (lf 7181393995)) (node (lf 1859763) (lf 7305586267904576503816) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 119852807749643) (lf 7969849220534656024624) (lf 1433739)) (node (lf 130303739125901) (lf 5771886650) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 1103490770423824406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 999906878543134728) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 119856096428122) (lf 122059347525706) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1026943867054456896) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610177917086) (lf 1130512369127571492) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359035) (lf 855785093665898508) (lf 3359035) (lf 3359035))) (node (node (lf 103914386137229) (lf 900805694495195164) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 1117019159478976598) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032807) (lf 1103490773108179006) (lf 8121032807) (lf 8121032807)) (node (lf 3309929) (lf 101165136936982) (lf 3309929) (lf 3309929)))) (node (node (node (lf 319495) (lf 100064886734902) (lf 828759099599880230) (lf 319495)) (node (lf 819750800901554310) (lf 981884780365168694) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 182526178525196) (lf 138003608600588) (lf 182526178525196) (lf 182526178525196)) (node (lf 7986667575) (lf 7305631303900850290696) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 954873081494143048) (lf 1071961177267748926) (lf 9731940489)) (node (lf 4228259887) (lf 1026937269984591930) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 1130500273828397082) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 5903624713299868942348) (lf 3227925) (lf 3227925))) (node (node (lf 12416458889) (lf 125353654567012) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925142) (lf 1008916274136924232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 999881590580625428) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 981870487788011548) (lf 10805829783) (lf 10805829783)) (node (lf 1026930679425286276) (lf 1117015860944126048) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164705535279146) (lf 1130514570432561222) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408249) (lf 7453223280784909303834) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 828753601639006240) (lf 548883)) (node (lf 15100813471) (lf 1035922479140782124) (lf 15100813471) (lf 15100813471)) (node (lf 1035941177349128326) (lf 1103478674856214536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 16443490408) (lf 16040911055) (lf 16040911055))) (node (node (lf 1663115) (lf 109960223064122) (lf 7453376409769309945894) (lf 1663115)) (node (lf 58827831877675) (lf 900819988146356278) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646737) (lf 1103486372243030036) (lf 1646737) (lf 1646737)) (node (lf 2056413) (lf 999890385868472328) (lf 2056413) (lf 2056413))) (node (node (lf 12013723795) (lf 1026937269984591883) (lf 891817186803892286) (lf 12013723795)) (node (lf 4362477615) (lf 1117019159478976570) (lf 4362477615) (lf 4362477615)) (node (lf 190221619118106) (lf 1130500274231050272) (lf 190221619118106) (lf 190221619118106)) (node (lf 3227943) (lf 7231817308207136849932) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 7822239228152575868956) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592311) (lf 1026937269984608340) (lf 4362592311) (lf 4362592311)) (node (lf 1099008066820260004) (lf 134701583761450) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539285) (lf 8781370836397368541204) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 1026906486276390940) (lf 972865487422292000) (lf 1597587)) (node (lf 12013838499) (lf 954857684774584364) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 134699302060040) (lf 14564270279) (lf 14564270279)) (node (lf 2056437) (lf 630578721601978376) (lf 2056437) (lf 2056437))) (node (node (lf 253963) (lf 126453166161978) (lf 7969849217236121141290) (lf 253963)) (node (lf 26941055082509) (lf 8486484158687564480566) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 1103469879702585366) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 972878683709308936) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 126453166162006) (lf 122058944872516) (lf 117108525670533)) (node (lf 20669939732) (lf 1117009263874179136) (lf 20669939732) (lf 20669939732)) (node (lf 14832853205) (lf 1103473179177041956) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 7453223273088327909388) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397525) (lf 900805692213428252) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 9150621005030519259220) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 134703463465030) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 999883789738131478) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 94563771711499) (lf 891813892295540772) (lf 11074084997)) (node (lf 94569074278532) (lf 1008900881645305900) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 1130496974353940492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 675614717875765256) (lf 2007269) (lf 2007269))) (node (node (lf 1695879) (lf 125353654517824) (lf 7453376415266868084784) (lf 1695879)) (node (lf 130304007577741) (lf 126450682822714) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 134705073799190) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 999907978054778888) (lf 3195149) (lf 3195149))) (node (node (lf 14563860629) (lf 1026943867054456843) (lf 14563860629) (lf 14563860629)) (node (lf 135802505339063) (lf 1035953265466703936) (lf 135802505339063) (lf 135802505339063)) (node (lf 23623114784) (lf 134705073913892) (lf 23623114784) (lf 23623114784)) (node (lf 3506491) (lf 7453340366678639755276) (lf 3506491) (lf 3506491))) (node (node (lf 8117414157133615939732) (lf 8265096193911231774748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042054213) (lf 9150593986731289870426) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258185) (lf 1130522266477199422) (lf 7047258185) (lf 7047258185)) (node (lf 3539307) (lf 999917874599100438) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1368199) (lf 900819990092513334) (lf 999895885439959078) (lf 1368199)) (node (lf 8486322024707295297670) (lf 100062672142390) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1130534357749841932) (lf 7449731143) (lf 7449731143)) (node (lf 136356019617974) (lf 6125057697579801018376) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10805715081) (lf 1026930675263766600) (lf 122059079745606) (lf 10805715081)) (node (lf 7449468971) (lf 125351037157434) (lf 7449468971) (lf 7449468971)) (node (lf 12691900403601495457864) (lf 1130507970409906202) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079))) (node (node (lf 828750302433935496) (lf 126452897759334) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711622839) (lf 1117002666804428872) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 828747003763834900) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1117019159479009382) (lf 1630279) (lf 1630279)) (node (lf 7315742821) (lf 134703462809670) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 828755800259641370) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 774704900767711243) (lf 747685506053357600) (lf 1138821)) (node (lf 15100813457) (lf 94563771875372) (lf 15100813457) (lf 15100813457)) (node (lf 40136939708425) (lf 1103486371437723656) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960177) (lf 138004682096744) (lf 16040960177) (lf 16040960177))) (node (node (lf 80999653353768227677749252) (lf 116557561364538) (lf 909818391173873702) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 8265096208204882935862) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1130512368053829652) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 7305676339897124077576) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 1035944471856726100) (lf 999917877283455038) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 981894675969933376) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350219) (lf 1130507970812559392) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457321) (lf 999883789067042828) (lf 3457321) (lf 3457321))) (node (node (lf 8043492070650799079562) (lf 8486322014807327686684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 8265123246295321624660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 747678908983590932) (lf 3178841) (lf 3178841)))) (node (node (node (lf 872488965) (lf 85769020735499) (lf 7453232293481722200100) (lf 872488965)) (node (lf 15235080355) (lf 954857686116761644) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1103463281961631756) (lf 13490495625) (lf 13490495625)) (node (lf 2056439) (lf 6124985639985762959368) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 9329000506) (lf 999910179359768618) (lf 647215)) (node (lf 11068262641749675245580) (lf 1008906379203444790) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531272257522401300) (lf 1103473178237517846) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 7305766411889671651336) (lf 3293443) (lf 3293443))) (node (node (lf 10256777031044682629126) (lf 136348770959446) (lf 8781560015069509140550) (lf 10256777031044682629126)) (node (lf 34638307680279) (lf 126450683002944) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832803997) (lf 1103478676735262756) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 7305658327697637818380) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186389) (lf 1026906483658850332) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 1026943867054456918) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 16443490488) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375461) (lf 7010510428015306260502) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 1026915282369413164) (lf 8781505953182282924068) (lf 13221601413)) (node (lf 125355869642884) (lf 9150611975841031946284) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 1130507969470382092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 7305604282303086018568) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 7114063879) (lf 999917876343930928) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 109956934729786) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348821) (lf 1130534358420930582) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 999910177078067208) (lf 3162383) (lf 3162383))) (node (node (lf 14563860617) (lf 123152416636939) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841255) (lf 1117019159478976576) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025179297) (lf 1103512761596231716) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 891789699013197836) (lf 3309887) (lf 3309887))) (node (node (lf 1302559) (lf 9150539909450900865052) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 1035947768177016922) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030211084331) (lf 1130534361105285182) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342703) (lf 6125039693076896153626) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205138888510980100) (lf 1008906381149601846) (lf 891813892429758502) (lf 9740205138888510980100)) (node (lf 3288653833) (lf 100061330014262) (lf 3288653833) (lf 3288653833)) (node (lf 1958095) (lf 1130488178797658132) (lf 1958095) (lf 1958095)) (node (lf 206716307161192) (lf 7010501413119470108680) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1319057) (lf 1035937872303685643) (lf 111063023288394) (lf 1319057)) (node (lf 11879702699) (lf 1026940568519524410) (lf 11879702699) (lf 11879702699)) (node (lf 136903762026697) (lf 1130514567479771162) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163))) (node (node (lf 972878685320429704) (lf 1117019159478976523) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34638576050203) (lf 8412724213885960978504) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139264549) (lf 134701315325990) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342663) (lf 7453178241490100633620) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 1035913683316555804) (lf 14966841503) (lf 14966841503)) (node (lf 56630687948871) (lf 1103464381204840456) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 1103500669518282826) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 891813891624452122) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 7969885237237047148570) (lf 155653)) (node (lf 53330676293649) (lf 7379517379178834346028) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821735768159698950) (lf 1130491476527284232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 138002266128458) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 1035927976698888203) (lf 1071957877524906022) (lf 106507)) (node (lf 7046733833) (lf 100062672191542) (lf 7046733833) (lf 7046733833)) (node (lf 16040714439) (lf 1103473178103300116) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437688) (lf 6272640657369000624136) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 130854232637544) (lf 1812127763)) (node (lf 12819226795) (lf 1035951066443415610) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 137999044902938) (lf 16711950553) (lf 16711950553)) (node (lf 3490077) (lf 8781316788803793485836) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 7379472334386467536924) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 1026930673317609544) (lf 12684992669) (lf 12684992669)) (node (lf 13134568226422340206628) (lf 134702523826218) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3457357) (lf 6272613642368306118676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204359) (lf 900805696441352220) (lf 101165808025632) (lf 1204359)) (node (lf 2886000675) (lf 1116987273641459756) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 1130512367248523272) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 6124949611188743929864) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 119852807700491) (lf 1071978768245833766) (lf 774698310208405636)) (node (lf 95669055742090) (lf 1008906378532274230) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916739) (lf 138003608666132) (lf 14295916739) (lf 14295916739)) (node (lf 7986864191) (lf 7010555456314998652936) (lf 7986864191) (lf 7986864191))) (node (node (lf 10182981046450943836164) (lf 119856096297046) (lf 1071961172301643838) (lf 10182981046450943836164)) (node (lf 417827) (lf 1117002666804314176) (lf 417827) (lf 417827)) (node (lf 120410684874907) (lf 1130514567882424352) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 7010483400919983849484) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 85767678803996) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015575691422) (lf 8486511196778003169364) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808136231) (lf 138003608895536) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 999907978860085268) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 819749693805658123) (lf 999892586770808868) (lf 2483134469)) (node (lf 303139) (lf 1116987273641639980) (lf 303139) (lf 303139)) (node (lf 6107553867) (lf 1103469879031496716) (lf 6107553867) (lf 6107553867)) (node (lf 2056403) (lf 999880490263674888) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 109960491499584) (lf 909828291610361904) (lf 1433745)) (node (lf 97318390292621) (lf 9150620988537844842550) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 138001058545686) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 8781505937789120135176) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 1035947767908483083) (lf 1071978770393317446) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 1035947767908483136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269373598) (lf 1130507971080994852) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408183) (lf 999892585160196108) (lf 3408183) (lf 3408183))) (node (node (lf 121506840682645) (lf 900805693153017884) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 125351439925334) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 138004682702958) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424615) (lf 999895884366217238) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1105927) (lf 1116987274916986924) (lf 122056797388836) (lf 1105927)) (node (lf 100617059360931) (lf 900819985864540214) (lf 100617059360931) (lf 100617059360931)) (node (lf 182526178574404) (lf 1130514566540247052) (lf 182526178574404) (lf 182526178574404)) (node (lf 974903) (lf 6125039683181291503624) (lf 974903) (lf 974903))) (node (node (lf 2214731785) (lf 136348770959424) (lf 972881985465417790) (lf 2214731785)) (node (lf 1433647) (lf 1117002666804314170) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 1103473178505953306) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 1071931485487693832) (lf 3326223) (lf 3326223))) (node (node (lf 12416360585) (lf 1035953265466703883) (lf 12416360585) (lf 12416360585)) (node (lf 135801968320663) (lf 8486457146985404858440) (lf 135801968320663) (lf 135801968320663)) (node (lf 1013431976714764448) (lf 134702523793446) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473729) (lf 972854492306014220) (lf 3473729) (lf 3473729))) (node (node (lf 4228112411) (lf 85769021210652) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 9150612004428334268512) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830516477995) (lf 138003609059396) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506547) (lf 7305631313796454940698) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 3408255) (lf 6125057710773940551712) (lf 286731)) (node (lf 10625756967207516225552) (lf 900814488306401324) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486430125394151096454) (lf 1130494775062216712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927759) (lf 134704670769240) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155211) (lf 1116992772475125814) (lf 855775195645329446) (lf 1155211)) (node (lf 1333122666856742920) (lf 8265042165009354391606) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1843407) (lf 1103478675661520916) (lf 1843407) (lf 1843407)) (node (lf 2056411) (lf 7305658325498614562824) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 882809987549134910) (lf 12013707411)) (node (lf 16040583343) (lf 125351439925306) (lf 16040583343) (lf 16040583343)) (node (lf 50033349713947) (lf 1103473178908606496) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897477251082) (lf 819740897981153308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 1117002666804592712) (lf 35738356244527) (lf 35738356244527)) (node (lf 125909316706469) (lf 1130514568553513002) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424597) (lf 7305631310497920057364) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 85771235803164) (lf 999907979665391648) (lf 1335435)) (node (lf 6644129827) (lf 8486403088396713525292) (lf 6644129827) (lf 6644129827)) (node (lf 13490512069) (lf 1130522262853320712) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 7305541231908302716936) (lf 679987) (lf 679987))) (node (node (lf 139271) (lf 125353654517818) (lf 909828291207708714) (lf 139271)) (node (lf 26941055131685) (lf 1116992771199778870) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 1130534358286712852) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 25636487230) (lf 999895883426693128) (lf 25636487230) (lf 25636487230))) (node (node (lf 10537312389) (lf 125353654517846) (lf 909834883848290372) (lf 10537312389)) (node (lf 12282388627) (lf 1026937269984591936) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 134700912672800) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457325) (lf 7969714092754625363980) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305635340) (lf 1035913683047759900) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 1026937270387376212) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526567) (lf 134702926594110) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 122055723646996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 900814492534374444) (lf 792723701350400036) (lf 4630814725)) (node (lf 6778363941) (lf 9150566939844758159404) (lf 6778363941) (lf 6778363941)) (node (lf 58829979639883) (lf 1103473177566429196) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 7453160220494521352200) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 123154362794048) (lf 855780693203468336) (lf 1695883)) (node (lf 103915728511141) (lf 119852807749690) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002017000365523092) (lf 1130512368188047382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 882780300735184904) (lf 3260681) (lf 3260681))) (node (node (lf 10805764245) (lf 1117012563415990362) (lf 1071967769371410506) (lf 10805764245)) (node (lf 101717107957911) (lf 1035951066443415616) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1103492970386636836) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 909828289194442764) (lf 3391803) (lf 3391803))) (node (node (lf 121506572181645) (lf 9150485866255372320796) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 136347495776342) (lf 1613893) (lf 1613893)) (node (lf 7047274569) (lf 1130512370872401982) (lf 7047274569) (lf 7047274569)) (node (lf 3359083) (lf 999903580947726358) (lf 3359083) (lf 3359083)))) (node (node (node (lf 581639) (lf 100064618348598) (lf 7010555472807673069606) (lf 581639)) (node (lf 1035923583015338118) (lf 1008906378532044854) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 134699570495500) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 7969714090555602108424) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 109960223178824) (lf 122058945527876) (lf 10805715085)) (node (lf 7449485359) (lf 116555346772026) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769417) (lf 134702523695130) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391))) (node (node (lf 14563942537) (lf 1117018060974129252) (lf 14563942537) (lf 14563942537)) (node (lf 9076626847213796245654) (lf 1026930672914841672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 1103490771497566246) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 6051225691885624573972) (lf 3178821) (lf 3178821))) (node (node (lf 12819112095) (lf 9150566931048665137180) (lf 12819112095) (lf 12819112095)) (node (lf 8412670170696942895236) (lf 1035953265735155812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355929156955920744490) (lf 1103500669249847366) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424633) (lf 6272640667264605274138) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 9060401163) (lf 7010510433512864399392) (lf 548899)) (node (lf 10805813393) (lf 94565114003500) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 1130500272620437512) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 16846143592) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 109955995090955) (lf 7969885243834116915238) (lf 1155085)) (node (lf 58827831894059) (lf 9150485880549023481910) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843345) (lf 1130507970007253012) (lf 1843345) (lf 1843345)) (node (lf 2056381) (lf 747672311913824264) (lf 2056381) (lf 2056381))) (node (node (lf 14161207443) (lf 1026937272601968724) (lf 8781541996272953114686) (lf 14161207443)) (node (lf 4362477613) (lf 136347495776314) (lf 4362477613) (lf 4362477613)) (node (lf 1558295504352788506) (lf 134702523744288) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 7305604284502109274124) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603027) (lf 819740899860201500) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592303) (lf 1035944469373567060) (lf 4362592303) (lf 4362592303)) (node (lf 1099004218327990436) (lf 138000118644778) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 6494001592850987663380) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 1035913685262712860) (lf 6494001601647080685604) (lf 1597603)) (node (lf 15235063971) (lf 8265096202707324796972) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 137997836943368) (lf 13490512009) (lf 13490512009)) (node (lf 2007267) (lf 5534689829625983565832) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 7114014727) (lf 999903582289903658) (lf 385035)) (node (lf 59926672416805) (lf 9150566945342316298294) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531272257522515988) (lf 1130491477466808342) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3252619) (lf 122058139828232) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 7114244107) (lf 1071964470836527172) (lf 954848892909928580)) (node (lf 169328146415636) (lf 119852807929920) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832853149) (lf 1130494776941264932) (lf 14832853149) (lf 14832853149)) (node (lf 3309873) (lf 738667311682322444) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397517) (lf 85767678853148) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1117009263874359380) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 138001998348358) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 999887088273063958) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 981879282806915083) (lf 122058140057636) (lf 13221568645)) (node (lf 125355869642914) (lf 9150593961442522431532) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263322349706) (lf 1130500272888872972) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007253) (lf 5903651732698609958920) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 126452897726528) (lf 7969885249331675054128) (lf 1433759)) (node (lf 103915460010125) (lf 7114063930) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104419557713788998) (lf 138003608682518) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3244301) (lf 891787499989942280) (lf 3244301) (lf 3244301))) (node (node (lf 10805764233) (lf 1035951068658057312) (lf 10805764233) (lf 10805764233)) (node (lf 101717107859607) (lf 125351439925312) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556769312) (lf 138003608797220) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522875) (lf 855760901994168332) (lf 3522875) (lf 3522875))) (node (node (lf 8117414157133615939724) (lf 8412670146501176623132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6778691653) (lf 8486529214475047567450) (lf 6778691653) (lf 6778691653)) (node (lf 8121032777) (lf 138003609010238) (lf 8121032777) (lf 8121032777)) (node (lf 3211631) (lf 972859989864153110) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1630343) (lf 954863185621057590) (lf 792724800862027814) (lf 1630343)) (node (lf 3288653861) (lf 1116992771199549494) (lf 3288653861) (lf 3288653861)) (node (lf 1695947) (lf 1103464382010146836) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 6272631650169745866760) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 1026930672914726923) (lf 108864000032838) (lf 11879456905)) (node (lf 4228243495) (lf 126450683002938) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 1103489671180615706) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293463) (lf 828743704692031500) (lf 3293463) (lf 3293463))) (node (node (lf 972865490509791368) (lf 126450951569419) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16644513974) (lf 8412697192288196706376) (lf 16644513974) (lf 16644513974)) (node (lf 15504007363) (lf 1103500667102363686) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7010456383720266088468) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 8486529180390187106332) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 1103458883646619656) (lf 56630151028807) (lf 56630151028807)) (node (lf 893035) (lf 138001997692998) (lf 893035) (lf 893035)) (node (lf 3539321) (lf 7010528444612839030810) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 819740897712504843) (lf 7010555469509138186272) (lf 1204357)) (node (lf 1008894837821505680) (lf 1008900880973955116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745223) (lf 1130507969201946632) (lf 57730333745223) (lf 57730333745223)) (node (lf 1958065) (lf 5460866824533992112136) (lf 1958065) (lf 1958065))) (node (node (lf 95118293082253) (lf 9060401210) (lf 8781559997477323096102) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 8412670160794827784246) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 1103492969312894996) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 7453250292487068925960) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 116555346771979) (lf 972881980096708670) (lf 1220629)) (node (lf 97318457409680) (lf 1008916274136809536) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610379350171) (lf 1103489671583268896) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 6051252709085342334988) (lf 3162411) (lf 3162411))) (node (node (lf 981871590655615114) (lf 819740901202378780) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015575691422) (lf 8412697198885266473044) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029942616135) (lf 1130512369932877872) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277145) (lf 792714905257377812) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409359877) (lf 85771235967004) (lf 999890387747520548) (lf 1409359877)) (node (lf 12013887651) (lf 9150539918246993887276) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 1130484879725854732) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023651) (lf 6493920521460625080328) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 136348502523962) (lf 909820590197129258) (lf 81605370723245044590002182)) (node (lf 11068532859376786292772) (lf 9150593966940080570422) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307530437) (lf 1130494776001740822) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 7453340364479616499720) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 1008926169741606923) (lf 999917877820325958) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 7114244160) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008927827197329564) (lf 1130500274499485732) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473717) (lf 7453232280287582666764) (lf 3473717) (lf 3473717))) (node (node (lf 103914386186381) (lf 1035913683047809052) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 1035951066443415638) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 16846143672) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391845) (lf 7305658333195195957270) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 1035922481355735084) (lf 882795693897973796) (lf 11074183301)) (node (lf 1368103) (lf 1035922479409578028) (lf 1368103) (lf 1368103)) (node (lf 7315480645) (lf 1103489670241091596) (lf 7315480645) (lf 7315480645)) (node (lf 8121147479) (lf 7969687068957837836296) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 7114063883) (lf 972874283515314224) (lf 1187857)) (node (lf 8707655931444491223180) (lf 1008916274136809530) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106603593) (lf 1103469879971020826) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 909801898499457032) (lf 3211535) (lf 3211535))) (node (node (lf 14564139159) (lf 123154631311456) (lf 14564139159) (lf 14564139159)) (node (lf 105015642841239) (lf 136347495776320) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321377) (lf 1130534359360454692) (lf 15101321377) (lf 15101321377)) (node (lf 3350935) (lf 999910177346502668) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 981870486714236956) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 9150621008329054142554) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930564976683) (lf 1103490773510832196) (lf 59930564976683) (lf 59930564976683)) (node (lf 3482023) (lf 6272613645666841002010) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490004101) (lf 1008906378532012043) (lf 909828290939273254) (lf 13490004101)) (node (lf 7046832167) (lf 981884780365217846) (lf 7046832167) (lf 7046832167)) (node (lf 13893198023) (lf 1103469879568367636) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 7305649318299359805448) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1450129) (lf 109960223342664) (lf 122060287705176) (lf 1450129)) (node (lf 11879702695) (lf 1035947767908483130) (lf 11879702695) (lf 11879702695)) (node (lf 14564368585) (lf 1103500666297057306) (lf 14564368585) (lf 14564368585)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315))) (node (node (lf 972878685320413320) (lf 1117019160754192486) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1414164371814629418) (lf 8486511190180933402696) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 59930162520101) (lf 137999850209318) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424585) (lf 7969687075554907602964) (lf 3424585) (lf 3424585))) (node (node (lf 8191210140627843104918) (lf 9150620974244193681436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98530627489893313900199942) (lf 1130485978969063432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892973) (lf 1130522267282505802) (lf 892973) (lf 892973)) (node (lf 3391869) (lf 909828290133966874) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 999907979262738458) (lf 286725)) (node (lf 10625612834976808796176) (lf 8412535047308448284716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127007083520195) (lf 1103472077786349576) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960551) (lf 1103512764146368586) (lf 7449960551) (lf 7449960551))) (node (node (lf 221195) (lf 1035927979182309430) (lf 7305766428382346068006) (lf 221195)) (node (lf 7046832137) (lf 1116992771199598646) (lf 7046832137) (lf 7046832137)) (node (lf 16040845519) (lf 1130494775867523092) (lf 16040845519) (lf 16040845519)) (node (lf 1121531563521802424) (lf 6494001586253917896712) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570224147) (lf 116557292945492) (lf 7305793463174249873470) (lf 5570224147)) (node (lf 16040452267) (lf 123152416636986) (lf 16040452267) (lf 16040452267)) (node (lf 16711885001) (lf 1130534358689366042) (lf 16711885001) (lf 16711885001)) (node (lf 3522845) (lf 5682272791614206427148) (lf 3522845) (lf 3522845))) (node (node (lf 50031738740763) (lf 774704903586414620) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684984476) (lf 9150611991234194735176) (lf 12684984476) (lf 12684984476)) (node (lf 13134550210374361710628) (lf 1130507971483648042) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490125) (lf 828750302298767380) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 954848891969896476) (lf 855771897110446112) (lf 1335431)) (node (lf 3422871587) (lf 7822320301741961707564) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 1103492968507588616) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 6493884492663606050824) (lf 974899) (lf 974899))) (node (node (lf 774704907479523466) (lf 119856096297018) (lf 7453277332776530870314) (lf 774704907479523466)) (node (lf 94569476931722) (lf 1026920777310191670) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 134700107366420) (lf 14295916691) (lf 14295916691)) (node (lf 25636552814) (lf 7305703361494888349704) (lf 25636552814) (lf 25636552814))) (node (node (lf 10537312403) (lf 123154362794070) (lf 7969885260326791331908) (lf 10537312403)) (node (lf 3959873587) (lf 116554004594752) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675210) (lf 1103500666699710496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326251) (lf 7231844329804901122060) (lf 3326251) (lf 3326251))) (node (node (lf 18143888236557) (lf 981870486714007580) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 1008922871877861460) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214782563847118798918) (lf 134701986414640) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 891794097059708948) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 94561892663307) (lf 828759099465662500) (lf 4630618117)) (node (lf 368677) (lf 8265123224305089069100) (lf 368677) (lf 368677)) (node (lf 7181295691) (lf 1130491476795719692) (lf 7181295691) (lf 7181295691)) (node (lf 2056371) (lf 666607518621007880) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 116557561364544) (lf 101166881767472) (lf 1695889)) (node (lf 103915460059301) (lf 109955995140154) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406084) (lf 1103486372377247766) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 7305793433487435923464) (lf 3178761) (lf 3178761))) (node (node (lf 12282224791) (lf 1035947770391609434) (lf 1071965570348154950) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 119853881704512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 1103489671851704356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 7453277316283856453644) (lf 3424567) (lf 3424567))) (node (node (lf 103914654638221) (lf 8412616103305648078876) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161633475) (lf 1117018059967332438) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 1103489673596534846) (lf 7047274597) (lf 7047274597)) (node (lf 3457383) (lf 909828289865531414) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 100064618299446) (lf 828755801064947750) (lf 73735)) (node (lf 127005875298467) (lf 954863182198292534) (lf 127005875298467) (lf 127005875298467)) (node (lf 182526178574348) (lf 1103500665357533196) (lf 182526178574348) (lf 182526178574348)) (node (lf 7986798679) (lf 6493974564656153624584) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 954873077803057159) (lf 122058542874686) (lf 3288473609)) (node (lf 3288719403) (lf 116554004594746) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 1130494776270176282) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 5534689831825006821388) (lf 3178773) (lf 3178773))) (node (node (lf 14563844233) (lf 1035953267949748324) (lf 14563844233) (lf 14563844233)) (node (lf 7010591510958326464662) (lf 954873079279550536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 138001058676774) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 1071978766501003276) (lf 3506497) (lf 3506497))) (node (node (lf 4228112407) (lf 1116978477548617756) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276696404162) (lf 1035951066711900256) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13355938164705535475786) (lf 134703328591940) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3252619) (lf 7453205266386399789082) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 738678306798600224) (lf 548875)) (node (lf 10805829789) (lf 981879282807029804) (lf 10805829789) (lf 10805829789)) (node (lf 1035937878814244998) (lf 1103475376321282056) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927727) (lf 138003205652568) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269899) (lf 4295442443) (lf 8781505954281794551846) (lf 1269899)) (node (lf 1333122667527831560) (lf 8412616117599299239990) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1843401) (lf 1130500273425743892) (lf 1843401) (lf 1843401)) (node (lf 3113068) (lf 7453232278088559411208) (lf 3113068) (lf 3113068))) (node (node (lf 14161191059) (lf 1008922874092453972) (lf 7969885257028256448574) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 1117018059967332410) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 190221619183690) (lf 1130494776672829472) (lf 190221619183690) (lf 190221619183690)) (node (lf 3277089) (lf 828747003226963980) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897410068490) (lf 819740898383806492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 981901273039814740) (lf 4362592315) (lf 4362592315)) (node (lf 130307497435301) (lf 1103500667370799146) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 7453205263087864905748) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 981870490002604060) (lf 891800694129475616) (lf 1597579)) (node (lf 11208532131) (lf 900814490588217388) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 134705073684488) (lf 119310502125765) (lf 119310502125765)) (node (lf 1666396739890462770) (lf 7969624018563054534664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 126452897726522) (lf 122058140106794) (lf 253969)) (node (lf 26941055131661) (lf 8265123229802647207990) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1103466581167652886) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 792708308187611144) (lf 3195139) (lf 3195139))) (node (node (lf 14295474325) (lf 126452897726550) (lf 999917877686108228) (lf 14295474325)) (node (lf 100067571941522) (lf 1035944469373550656) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956382669815962) (lf 137999447556128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506477) (lf 6125057699778824273932) (lf 3506477) (lf 3506477))) (node (node (lf 1279038238836817932) (lf 85769020981276) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 9150611997831264501844) (lf 175926222913568) (lf 175926222913568)) (node (lf 127008828350631) (lf 138001461477438) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 5903651740395191353366) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 954857684640038923) (lf 855785095276511268) (lf 9463472261)) (node (lf 125905692565667) (lf 8412724198492798189612) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 1130494775330652172) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 7969669054559328321544) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 123151745286155) (lf 8781505959779352690736) (lf 1302663)) (node (lf 97318390243469) (lf 123151745286202) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 1130514567211335702) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 7453376393276635529224) (lf 3326217) (lf 3326217))) (node (node (lf 10134659209) (lf 1117012563684425818) (lf 122060287049816) (lf 10134659209)) (node (lf 105015777091751) (lf 123152416636992) (lf 105015777091751) (lf 105015777091751)) (node (lf 23623114840) (lf 1130514568150859812) (lf 23623114840) (lf 23623114840)) (node (lf 3440955) (lf 972878683977744396) (lf 3440955) (lf 3440955))) (node (node (lf 6936696433977169445004) (lf 954848888681562140) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5704851525) (lf 8412724223781565628506) (lf 5704851525) (lf 5704851525)) (node (lf 66527500738633) (lf 1130514569895690302) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 855766399552307222) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122439) (lf 100059853537291) (lf 7305703377987562766374) (lf 1122439)) (node (lf 1035927981061849222) (lf 1026920777309962294) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 137998105378828) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 999887087333539848) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 981894679258415176) (lf 107764488405060) (lf 11879456909)) (node (lf 3154468903) (lf 1117009263874179130) (lf 3154468903) (lf 3154468903)) (node (lf 103972048137830297584173128) (lf 138001058578458) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543))) (node (node (lf 14564139169) (lf 1117018059967332363) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651826838) (lf 1035937872303800392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 1130512369261789222) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 6125012668180596998164) (lf 3195205) (lf 3195205))) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276495052932) (lf 9150621013826612281444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355938164155175485482) (lf 134705074192454) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959367) (lf 7305658338692754096160) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 1116987273641410604) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 134702523547656) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407076245678) (lf 138004683014254) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1946263557) (lf 109960491499578) (lf 999907980068044838) (lf 1946263557)) (node (lf 58827831861283) (lf 954863182332723254) (lf 58827831861283) (lf 58827831861283)) (node (lf 123159128375440) (lf 1103489670777962516) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007277) (lf 8781397851398063046664) (lf 2007277) (lf 2007277))) (node (node (lf 12013756563) (lf 1035944471588290644) (lf 7969903271426765963326) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 954873077803057216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558295504352788506) (lf 138001058627616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863))) (node (node (lf 120407194820755) (lf 8043600157037493141532) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592287) (lf 116555346788436) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 1130534359763107882) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424599) (lf 828753600833699860) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047514123) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8412670155297269645356) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125705) (lf 1103512759717183496) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007251) (lf 5682263782215928414216) (lf 2007251) (lf 2007251))) (node (node (lf 647179) (lf 9060565050) (lf 882798992432857130) (lf 647179)) (node (lf 59926672416781) (lf 8412724203990356328502) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544182333624451366932) (lf 1103472078725873686) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260675) (lf 101164197412872) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 9329000534) (lf 999910181238816838) (lf 1237015)) (node (lf 20669825044) (lf 123151745466432) (lf 20669825044) (lf 20669825044)) (node (lf 15101305045) (lf 1103475378200330276) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 6494001588452941152268) (lf 3375413) (lf 3375413))) (node (node (lf 103914654638235) (lf 981870486714056732) (lf 103914654638235) (lf 103914654638235)) (node (lf 5033746499) (lf 1026940568519524438) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 138002266783818) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3514795) (lf 738672809240461334) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 1008900880973791243) (lf 101166076461092) (lf 10000375941)) (node (lf 125355399856260) (lf 8486529189186280128556) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860593516682) (lf 134702523580428) (lf 119860593516682) (lf 119860593516682)) (node (lf 2023543) (lf 6051225685288554807304) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 126450682822667) (lf 999907980739133488) (lf 1695903)) (node (lf 130303739076749) (lf 136347495432250) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104419557713788950) (lf 134700241584150) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260685) (lf 8781541966586139164680) (lf 3260685) (lf 3260685))) (node (node (lf 12416458903) (lf 1035951066443415563) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669479) (lf 1117018059967332416) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321437) (lf 134701181108260) (lf 15101321437) (lf 15101321437)) (node (lf 3244351) (lf 7969885229540465754124) (lf 3244351) (lf 3244351))) (node (node (lf 8117414155484147122316) (lf 8486457122796149047324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 1026940568922259546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 134702925938750) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3285391) (lf 122055857864726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 954863182198259723) (lf 855785095410728998) (lf 1122313)) (node (lf 2617548809) (lf 900819985864589366) (lf 2617548809) (lf 2617548809)) (node (lf 1695943) (lf 1130485979774369812) (lf 1695943) (lf 1695943)) (node (lf 66528440295513) (lf 6493992579054663139336) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187977) (lf 1026930675532202056) (lf 1071965575314260038) (lf 1187977)) (node (lf 7449468967) (lf 7114244154) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 1130511268944838682) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231))) (node (node (lf 972878685320429716) (lf 126453166194790) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576115755) (lf 8486484168583169130568) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007331) (lf 1130522264866586662) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7231817312605183361044) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 1026906484061798428) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 1130480481410842632) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742765) (lf 1103512763877933126) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 7453250302382673575962) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 85765799510027) (lf 792721502327144480) (lf 1335429)) (node (lf 1335331) (lf 1026915279751872556) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 1103489669972656136) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941681) (lf 5682227753418909384712) (lf 1941681) (lf 1941681))) (node (node (lf 95118293049477) (lf 5771837451) (lf 999917875672842278) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 8486457137089800208438) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 1130514567077117972) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 999892584891760648) (lf 1941693) (lf 1941693))) (node (node (lf 5704425491) (lf 116557561544788) (lf 8781623061066245931070) (lf 5704425491)) (node (lf 1466419) (lf 1026930672914726976) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 1103490771094913056) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 6125039685380314759180) (lf 3195179) (lf 3195179))) (node (node (lf 981870491076804746) (lf 9150404801462079504412) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12819284142) (lf 981901274113589332) (lf 12819284142) (lf 12819284142)) (node (lf 61029942616103) (lf 1130514568956166192) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342681) (lf 101165002719252) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 1116978478555529244) (lf 747687705076613156) (lf 2483101701)) (node (lf 15235113123) (lf 1008900880974135340) (lf 15235113123) (lf 15235113123)) (node (lf 14564270217) (lf 1103464381473275916) (lf 14564270217) (lf 14564270217)) (node (lf 2023635) (lf 828743704423596040) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 136347495383051) (lf 972870984980430890) (lf 1187979)) (node (lf 11068532857727317475340) (lf 8486529194683838267446) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 117112149942421) (lf 1130496975025029142) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 7969849198544423469064) (lf 3449251) (lf 3449251))) (node (node (lf 10256777044239291965446) (lf 1008926172627337306) (lf 972886378143219782) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 136347495612480) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 134702523777060) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 999890386136907788) (lf 3506485) (lf 3506485))) (node (node (lf 121506572230797) (lf 85769021030428) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 123152416637014) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 16443179112) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424613) (lf 999890386807996438) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 1035922479140667403) (lf 891802893152731172) (lf 13221666949)) (node (lf 6912532515) (lf 9150620983040286703660) (lf 6912532515) (lf 6912532515)) (node (lf 5033730061) (lf 1103490769752735756) (lf 5033730061) (lf 5033730061)) (node (lf 8121147447) (lf 999883788798607368) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 9329000512) (lf 882809992917844030) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 1026930672914726970) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882133) (lf 1130491477735243802) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 999917873659576328) (lf 3244303) (lf 3244303))) (node (node (lf 10805747849) (lf 1117015861950873696) (lf 10805747849) (lf 10805747849)) (node (lf 100617327796375) (lf 954873077937373256) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305049) (lf 1130496976098770982) (lf 15101305049) (lf 15101305049)) (node (lf 3375425) (lf 909804097522712588) (lf 3375425) (lf 3375425))) (node (node (lf 2214846487) (lf 1008892084881113116) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 1117012562409242714) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076801099) (lf 1130514570298343492) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359091) (lf 828750302701420570) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13490069641) (lf 1026920777309929483) (lf 972878685722574886) (lf 13490069641)) (node (lf 7046750217) (lf 1008906378532094006) (lf 7046750217) (lf 7046750217)) (node (lf 14966972619) (lf 1130491477332590612) (lf 14966972619) (lf 14966972619)) (node (lf 206716307046488) (lf 7453223270889304653832) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1204243) (lf 109958276907019) (lf 118759604682840) (lf 1204243)) (node (lf 12819243183) (lf 119853881704506) (lf 12819243183) (lf 12819243183)) (node (lf 16711885013) (lf 1130522264061280282) (lf 16711885013) (lf 16711885013)) (node (lf 3277083) (lf 7969660049559096819724) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 136347495776267) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 1008916274808094792) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139018789) (lf 1103512761730449446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 8781343814799604269076) (lf 3457353) (lf 3457353))) (node (node (lf 1318945) (lf 1116978477548781596) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1103466580228128776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 134705074225226) (lf 1941733) (lf 1941733)) (node (lf 3416479) (lf 101165405372442) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 891797395594592282) (lf 548869)) (node (lf 10625756950164884652048) (lf 8486322023603420708908) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007486189767) (lf 1130493675550572552) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076833871) (lf 1130534361910591562) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 352267) (lf 100064887128118) (lf 7969849215037097885734) (lf 352267)) (node (lf 1333091880531165192) (lf 7822320307239519846454) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 15101190345) (lf 1103475377126588436) (lf 15101190345) (lf 15101190345)) (node (lf 1121531563521802424) (lf 828753600028393480) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 116557561380948) (lf 7969876249829001691198) (lf 10134659219)) (node (lf 12819226791) (lf 1117015860944044090) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554312) (lf 1103472079396962336) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178785) (lf 6051225687487578062860) (lf 3178785) (lf 3178785))) (node (node (lf 85231410240267290920763402) (lf 8412490002516081475612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1035937872572366920) (lf 1564735) (lf 1564735)) (node (lf 13134568224772871192612) (lf 1130512369530224682) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375445) (lf 7010483405318030360596) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 954848892238331932) (lf 7305793446681575456800) (lf 1597575)) (node (lf 6644097059) (lf 900814489246040108) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745161) (lf 1130514566271811592) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 7010393326728413020168) (lf 811091) (lf 811091))) (node (node (lf 774704907278172292) (lf 123154631229498) (lf 855785095679164458) (lf 774704907278172292)) (node (lf 95668988559498) (lf 1035927976699150390) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 137998642249748) (lf 14698569923) (lf 14698569923)) (node (lf 210014640652350) (lf 7453277314084833198088) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14295408787) (lf 123154631229526) (lf 999907982081310788) (lf 14295408787)) (node (lf 3959840787) (lf 981901273039798336) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029675162) (lf 134705073881120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375405) (lf 7305631306099873546252) (lf 3375405) (lf 3375405))) (node (node (lf 15944730714125) (lf 1008892084880883740) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 9150593983432754987092) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798886) (lf 138000521297968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 999917874464882708) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 94562295316491) (lf 7305703376888051138596) (lf 2483200005)) (node (lf 6778363941) (lf 8486484153190006341676) (lf 6778363941) (lf 6778363941)) (node (lf 6107521091) (lf 1103472078054785036) (lf 6107521091) (lf 6107521091)) (node (lf 1859795) (lf 7010438362724686807048) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 9060401216) (lf 7305766433879904206896) (lf 1302667)) (node (lf 95119232770189) (lf 116553870213178) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 1130507970141470742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 7969876220142187741192) (lf 3211529) (lf 3211529))) (node (node (lf 100615985488019) (lf 119853881704459) (lf 999917878088761418) (lf 100615985488019)) (node (lf 105015777091763) (lf 1117012562409111616) (lf 105015777091763) (lf 105015777091763)) (node (lf 123160269275294) (lf 1103490771363348516) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522871) (lf 792710507210866700) (lf 3522871) (lf 3522871))) (node (node (lf 121506840682637) (lf 8486403079600620503068) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 126450951569494) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 1130511271360757822) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539303) (lf 122058139942934) (lf 3539303) (lf 3539303)))) (node (node (node (lf 188423) (lf 100059450884107) (lf 999892586905026598) (lf 188423)) (node (lf 127005875364007) (lf 100061329965110) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495254454881517580) (lf 134705073717260) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7986798647) (lf 7231844327605877866504) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 954873081225707592) (lf 104465953521726) (lf 3288604689)) (node (lf 3288719399) (lf 1008922871206674490) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 1130496975293464602) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 5682263784414951669772) (lf 3195157) (lf 3195157))) (node (node (lf 14564139157) (lf 125351439925259) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925158) (lf 9150539933640156676168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 1130507971215212582) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 5682272796012252938260) (lf 3522881) (lf 3522881))) (node (node (lf 10805829787) (lf 8412697168098940895260) (lf 10805829787) (lf 10805829787)) (node (lf 954873085387358340) (lf 9150621011627589025888) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13355938164705535475754) (lf 1103512763743715396) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375481) (lf 7969714100451206758426) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 6494001599448057430048) (lf 286739)) (node (lf 123705863954589) (lf 1008900880973905964) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177416278150) (lf 1130496974085505032) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503516619794991923246) (lf 1103512765085892696) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1400971) (lf 9328656442) (lf 7305793449980110340134) (lf 1400971)) (node (lf 1400875) (lf 8486403093894271664182) (lf 1400875) (lf 1400875)) (node (lf 15101141137) (lf 134702523645972) (lf 15101141137) (lf 15101141137)) (node (lf 2056429) (lf 7969741112153366380552) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 1026937272333533268) (lf 999907981678657598) (lf 10403111059)) (node (lf 1450033) (lf 126450951569466) (lf 1450033) (lf 1450033)) (node (lf 190221619183642) (lf 1130496975696117792) (lf 190221619183642) (lf 190221619183642)) (node (lf 3211559) (lf 7010456379322219577356) (lf 3211559) (lf 3211559))) (node (node (lf 87421711769747) (lf 7379517370382741323804) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211759) (lf 1008922871206690900) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099008066820260036) (lf 138003608846378) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490133) (lf 7969714097152671875092) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 1026906483658555403) (lf 999917875270189088) (lf 1335443)) (node (lf 11476967587) (lf 9150485875051465343020) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 138003608567816) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 999876092217098248) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 126450682773515) (lf 101166479114282) (lf 385041)) (node (lf 24741897609229) (lf 8412697182392592056374) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1130488178931875862) (lf 48933972254741) (lf 48933972254741)) (node (lf 3219847) (lf 855785093397463048) (lf 3219847) (lf 3219847))) (node (node (lf 14295408773) (lf 126450683002891) (lf 972885278631592004) (lf 14295408773)) (node (lf 20669939748) (lf 116555346772032) (lf 20669939748) (lf 20669939748)) (node (lf 15101305051) (lf 1130534359092019232) (lf 15101305051) (lf 15101305051)) (node (lf 3522861) (lf 6272631652368769122316) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305586188) (lf 1116978477548388380) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 1035944469642133588) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 134703329247300) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 6272586621870053474326) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 94567060389932) (lf 882806693040783396) (lf 10000343173)) (node (lf 125905692565637) (lf 8486511174787770613804) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1103475376589717516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 999881589775319048) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 125351036977163) (lf 7305793455477668479024) (lf 1433735)) (node (lf 103915728511117) (lf 125351036977210) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106488855) (lf 1103500666028621846) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 7969885227341442498568) (lf 3178765) (lf 3178765))) (node (node (lf 12416376981) (lf 1026943869403299936) (lf 130856782774376) (lf 12416376981)) (node (lf 105015777091735) (lf 1117015860944044096) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556769312) (lf 1103500666968145956) (lf 193520556769312) (lf 193520556769312)) (node (lf 3473723) (lf 101164465848332) (lf 3473723) (lf 3473723))) (node (node (lf 8117288054694580748428) (lf 8043735265026314502172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6778593349) (lf 1008926170412744794) (lf 6778593349) (lf 6778593349)) (node (lf 8121032805) (lf 1103500668712976446) (lf 8121032805) (lf 8121032805)) (node (lf 3506539) (lf 999907978994302998) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1237127) (lf 100064886784054) (lf 7453277330577507614758) (lf 1237127)) (node (lf 1035927981531652230) (lf 1035927976698921014) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 1103512759985618956) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 720650714149552136) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 1008916276754251848) (lf 909835988728627270) (lf 1187981)) (node (lf 4228243499) (lf 123151745466426) (lf 4228243499) (lf 4228243499)) (node (lf 12691792317210438565960) (lf 1103486372645683226) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927))) (node (node (lf 14564139145) (lf 1117018061242564708) (lf 14564139145) (lf 14564139145)) (node (lf 9076653868811560468630) (lf 109958277021768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 1103492970520854566) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 6272586620770541846548) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 1008892085552283676) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276696404100) (lf 1117018059967381604) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941613) (lf 138003609075782) (lf 1941613) (lf 1941613)) (node (lf 3473785) (lf 999890387076431898) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 136348502523915) (lf 999890387479085088) (lf 1106053)) (node (lf 123705863938193) (lf 900814488306450476) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259987013) (lf 138001058430984) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958125) (lf 134706147213416) (lf 1958125) (lf 1958125))) (node (node (lf 3020136461) (lf 116553870163979) (lf 891803992664358950) (lf 3020136461)) (node (lf 90067113590792198824411146) (lf 8043735279319965663286) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 1103490770289606676) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 7010528434717234380808) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 1035944469373550603) (lf 909831585313407038) (lf 14161240211)) (node (lf 11879702701) (lf 109956934729792) (lf 11879702701) (lf 11879702701)) (node (lf 122610379350227) (lf 1103486373048336416) (lf 122610379350227) (lf 122610379350227)) (node (lf 3408169) (lf 7969687071156861091852) (lf 3408169) (lf 3408169))) (node (node (lf 711654513434574986) (lf 8412535038512355262492) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228341815) (lf 1117009263874195540) (lf 4228341815) (lf 4228341815)) (node (lf 1099008066820014244) (lf 134702523875376) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490135) (lf 999890386673778708) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 1035913685531148316) (lf 7305658340891777351716) (lf 1089541)) (node (lf 12013854883) (lf 8486457131592242069548) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1130534357481406472) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 5903624711100845686792) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 7114014731) (lf 891806191687614506) (lf 647199)) (node (lf 59926403915789) (lf 8486511180285328752694) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531270608053633044) (lf 1130493676490096662) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3285391) (lf 7231979435594699227144) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856606773254) (lf 136348502523990) (lf 909835983359918150) (lf 10256632915856606773254)) (node (lf 1499191) (lf 125351037157440) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 1130496975964553252) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 828753600296828940) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 1008892084880932892) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1117012562409111638) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 134704671424600) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539297) (lf 828753600967917590) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 1026915279751708683) (lf 855774096133701668) (lf 11074117765)) (node (lf 1026915284114751620) (lf 1026915280154820652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860392116362) (lf 1103486371706159116) (lf 119860392116362) (lf 119860392116362)) (node (lf 991351) (lf 7010456377123196321800) (lf 991351) (lf 991351))) (node (node (lf 1695919) (lf 126453166161984) (lf 891809490222497840) (lf 1695919)) (node (lf 6936768500368374268044) (lf 954873077803057210) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777753) (lf 137998776467478) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7969903241739952013320) (lf 3293453) (lf 3293453))) (node (node (lf 12416376969) (lf 123154362876000) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669463) (lf 126450951569472) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321433) (lf 137999715991588) (lf 15101321433) (lf 15101321433)) (node (lf 3277119) (lf 999907978323214348) (lf 3277119) (lf 3277119))) (node (node (lf 8117414157133615890572) (lf 954848890023739420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111478853827) (lf 9150612001129799385178) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030211084363) (lf 138001460822078) (lf 61030211084363) (lf 61030211084363)) (node (lf 3309935) (lf 6051252716781923729434) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4899086345) (lf 100064618528822) (lf 882806693175001126) (lf 4899086345)) (node (lf 7046750245) (lf 954863182198341686) (lf 7046750245) (lf 7046750245)) (node (lf 1827023) (lf 1103466581033435156) (lf 1827023) (lf 1827023)) (node (lf 1693419988264484952) (lf 828752500516749320) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11879587985) (lf 1035937874518523976) (lf 122059348181066) (lf 11879587985)) (node (lf 7449600047) (lf 136347495612474) (lf 7449600047) (lf 7449600047)) (node (lf 15101272277) (lf 1130512368456482842) (lf 15101272277) (lf 15101272277)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395))) (node (node (lf 972878684649324680) (lf 1117019160485757030) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576115739) (lf 9150566955237920948296) (lf 34638576115739) (lf 34638576115739)) (node (lf 1876069) (lf 138003608813606) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7305604288900155785236) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 1103463281693196296) (lf 56630687883331) (lf 56630687883331)) (node (lf 893029) (lf 1130534361642156102) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 999892586099720218) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 85771235573788) (lf 882806692772347936) (lf 1597573)) (node (lf 2617548835) (lf 1035922479140831276) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 1130511267736879112) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973843120) (lf 5903588682303826657288) (lf 15973843120) (lf 15973843120))) (node (node (lf 6346382602072256233604) (lf 9328836666) (lf 972868785957175334) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 954863183674900534) (lf 96218878664867) (lf 96218878664867)) (node (lf 5839151123) (lf 1103500665894404116) (lf 5839151123) (lf 5839151123)) (node (lf 1810621) (lf 765686710423339016) (lf 1810621) (lf 1810621))) (node (node (lf 5704491029) (lf 1117009264881107028) (lf 122058542219326) (lf 5704491029)) (node (lf 450611) (lf 1035937872303685696) (lf 450611) (lf 450611)) (node (lf 122610245066907) (lf 1130512368859136032) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 6272613637970259607564) (lf 3244331) (lf 3244331))) (node (node (lf 981871590588432522) (lf 85766202408988) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819284126) (lf 9150566961834990714964) (lf 12819284126) (lf 12819284126)) (node (lf 57731273252903) (lf 1103500667773452336) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 855765300040679444) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 1116978477548142603) (lf 6494019616045590200356) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1026915279752052780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972888033719779464) (lf 1130485979237498892) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 7305577260705321746440) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 136348770959418) (lf 122057200042026) (lf 1187975)) (node (lf 11068532859376786243596) (lf 1026920777712959542) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510599237829) (lf 1130500273559961622) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 999903580008202248) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 1026940571136852058) (lf 8781623065464292442182) (lf 84023517546408279781031942)) (node (lf 65425170161687) (lf 1008926169741606976) (lf 65425170161687) (lf 65425170161687)) (node (lf 123160269373646) (lf 138001058660388) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522869) (lf 747674510937079820) (lf 3522869) (lf 3522869))) (node (node (lf 88521223348365) (lf 1116978477548437532) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 1117015860944044118) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 16845832296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 747680008495218710) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 94565113888779) (lf 999917875538624548) (lf 13221798021)) (node (lf 6912663591) (lf 1116987273641803820) (lf 6912663591) (lf 6912663591)) (node (lf 7315480589) (lf 1130512367516958732) (lf 7315480589) (lf 7315480589)) (node (lf 974951) (lf 693629116385280008) (lf 974951) (lf 974951))) (node (node (lf 2214731789) (lf 136348502523968) (lf 891817192172601406) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1035937872303685690) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348809) (lf 1103472078994309146) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 972852293282758664) (lf 3260687) (lf 3260687))) (node (node (lf 12416458901) (lf 1117015860944044043) (lf 12416458901) (lf 12416458901)) (node (lf 105015642742935) (lf 8265096218100487585864) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304993) (lf 1103478676869480486) (lf 15101304993) (lf 15101304993)) (node (lf 3408193) (lf 8781559983183671934988) (lf 3408193) (lf 3408193))) (node (node (lf 4228128799) (lf 1026906483659030556) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 8486529217773582450784) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076801067) (lf 1103500669115629636) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 7010483408616565243930) (lf 3391859) (lf 3391859)))) (node (node (node (lf 900799099506311300) (lf 1026920779927552054) (lf 122058140074022) (lf 900799099506311300)) (node (lf 3288637449) (lf 1026920777310011446) (lf 3288637449) (lf 3288637449)) (node (lf 16040714443) (lf 1103472078591655956) (lf 16040714443) (lf 16040714443)) (node (lf 136905775325369) (lf 999889286356828168) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 109960491778120) (lf 14899675240) (lf 1543675923)) (node (lf 16040468655) (lf 1117012562409111610) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930377) (lf 138003608715290) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293467) (lf 999880490532110348) (lf 3293467) (lf 3293467))) (node (node (lf 32437539397651) (lf 136348770959466) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814563866) (lf 9150593976835685220424) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 59930162274341) (lf 1130534359494672422) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195211) (lf 6051252713483388846100) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293663) (lf 819749694074175532) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821732469624815622) (lf 1130488177992351752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941677) (lf 138003609108554) (lf 1941677) (lf 1941677)) (node (lf 3441021) (lf 7453340374375221149722) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p37817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b6e13d839ea5b30dc41ce52b786424ada96bc27904f630ca96ad2a3195e076c65952d3826e040c07f8c78a5a30a64967c0bb246e1c72966c7f50e354afe18792a098934afc6248c50a5971a2c6c591b11b0d4b2611185a304c14b1e3f28710a58b04dc65e52c384e609e460352bf85620ab469b52bb8e164ac63f286c8a4eb1a2c61391b118451ace90d86af24ea4ac43458cbb0d66077495f8d0ca4eb0204042808719ca35740f89274a563039c95d8d0c8d671abc65d92b100ce47e496082eb01761b7435986ef248e04da960c68b08de11c46b891b11ad94afe8c28d76a57b019c05d9269027d4aee072816918154ac607e810325614ae634585491aed4ade19791cd06f94ad64048748a56716742d18df2a563489c67252af8d164ab60488454a557039c0728c02a5530cbc953d1f10cf14a9604580a2a54707740f08cdca5431a3c30f4c498556312294fc737065d4a766b885a31bd11b463fb86d0a2ef18b434691770fb94a6e36186a8a5331b0c8f9529781de4a5602b809ea5271c3c948c7f70e394a3e2409276a51b1a4c3488153251705340e852898d261a44026804f03a949ee239927aa50f11bc2388de8a50b1b7405d52838fca1dca940c7150f561dda93fc06900d635b293ec21d054d49ee04592798d16115293bc68b0a9149d68fe830324e700bc1535271a482344292bc68b08de11c46ce91b11b35485e0469216a49f46c46f746afa3f2493c357830724de0e82929c1030d6d4946048847301b11abe91e921d060e01c4345834d24560e9413480c701aa07640fc8033043a08b422c92531b46019c6c78dff0d5e0aac1568c48a49f0c1c038924f045a495c928926f83f236ea936d26901751ade35b80baa4d71f9437752698dde1f9436e46b78d6e1b7a932d265182d49461839251249e08b4045807101b209ac933c6410c7211d42da5265850a36fa399c0bb0dc20c5435dc6bb0e65498e2f08ccca4c302140438ce6a4bf08b492ec05704a1493e9279254a4b71fd4375521581764854362524f860e493c0fc807124ae36ea92cc30700e2495e1a682688dfb1f5437e46af85e2021c23785e105321c7435786db0176039c6945255860e0e82929c1f903ea334a927c6930d1e0c1c045924b05b2493a928c0c10741493e00e924d811603bc051524b846a0a9a924c249177148661a6839c8d6f1adc3788136a3f347e490c5247866e0e72922c08b0141490e0f08136a48306cc9175219a4320e8291fc7f70df148f6349868f05ba0b840478303247148ee1709239845e0a9a3b7c7f50edd48de3fb86daa46b07ac919c2fd074148c610280bb242a1c1a917c68b245b02340cd4cab995606940458c70a45707ac1d0522984f235fa913c1f123f9489637887d50e25488e37587f50d8948861a683a4a43b023c90e521f8d761c5290bc68b242d487618182a284a7094c00e8258a4370d3c1ce52198d16035c2a48e14a42f043c0cf52158fea1b62655c1a1034606946558c712427015404f52119bee46c4703520f8182030c1d2520d80e20c1c905c22d04d148268b58676a40f01cc1db840ca40b007c901c03304a148060299188a3ff1a9c361c8070d861fe63fc868ca3fb1a2c8fdc08d033d45be2408548873f195c8b7439d873e034c1ce51f983f238523a3c30b0c2a03541d046c18d821d1a8e6d1cd0e9108de11b82390c9947de32784f90d011afe35f87f0a3eb194c35051f38cae1aa28f8c7e923df1ff439b46bd8fd61af43b083a8a3db03e410d51eb8cda47a632783710d05479e33283f509a5479632783710d09478e0fc91d707414746346855123a21fea8f0c7b30d7e1d941d551df846600d28eec6c30eb9476e33186a8a3b31d743a0c8090e81475e06b8546a3ab14148e351d38a9a1e248e8c7fd0f5d1ce639c83ab0d7a1d828e7c807239b202439a51cb8662468e34691a30e7144fe26f83f5227d1f863f0862c8f171fb43c551c98f4e1ed43a8479f90121e7a8e3c64f0d011e1e26987870f2720243c951c58fda1ce28e1c3010541470633b91bf8a9a46f63f587ed0f6146ee328858f0d3613128dcc66307220d028dbc4db236b126425851b3803600c41f351b1812211ec1df8458a35f01cc20451ad8eea46ae3ea86f0a353032c0688034a34f16248d2c68d0f7a468e3f687fe846708c4119864ca34301cc23d8408a33f01cc340866b0821467624280d8a33704342554f699f4e3da42678fa28d0f19ac3435199806204ca8cbc0bf019a086a344c4ff0d1146563278688a327034c10d519180da03cc03f518f8abe1a828c6c5550d41114604883b908a1462e23a854380e610ac1db840a8a7f150c06a853ea31301b407a9187887201fa8c2c1ed0ab611dc2a2518380da11d4219840a88a311cc228518188ea10cc204517f8d1a0ea43fd87fd0ebd45f61c186a0a2f711242f9850d22f31a343cf917790121fe28bac305054545ce33c85830fd21eee3fe87baa2e31a3439587db1001123e243848f01b145be33c916d8d4e45ae3f391699012201a8b3c11703314596323863d0b7616d41848268a2c7197433d51618946129401a515f8c4a0cba8aec32507120dea890d121221e168c844515b893a14328acc4df0851455e8ab84e109c62c6a8abcb1709d62cd28aac4e109c62a2a8a9cb3d169e137c591515184be0a22214c3f50851) (ReplayFast.packedGroup 6 0x23462481e723fa4904017935098934d1c38d9217196e0dd40469187066e019403a86930c8a18e4347934b1a12195c07181dd18920dbc12d934105be0b64973830f02e6320426b803b01fe19ec09b87ef0dd61f6c3fa87190d8a0a242e9807898931a4c34781f107420c0c17e82d886eb4d1c38d918700ea4d749a48c4924960dd41a681f1074234cc17e82791a750dd69758d37242e191431c836f1a864bec9a98d3b050a0c4c9908ad30fd20dd494fc7fd253d4d4e04686930d221a2c17d831b018203b40cd8d3fa3fa04240eb4c498e36485c9a3935d25d602348c3868b0c8a18e40f3819b248234fc109935f06de350c97d8c4926a634ea9afd235069a34ec13c8d32a6934d749a38d3f2692461a9aec71b230e4d5c128935ba42e191431c802f045a489c1b7535986260eb29abc08d0d261a44345801b00b6015c0ce819f03ce075a9a9c2fb06354d1e9a39352a6ab0e341d4535384821c6c046934b03ce47f4920802f048a4d44509874914414d46349868f05c20b7c9a7c2f9054d4d361be86250d514d2e8c3871b00ea492c9a4c37116b62c4c3a4c38d0e914d1e14193210fd61fb43b0824904fe090431886410d1e4d1c1d4838d0b222c2a9a3c6310c821a3c2c88b52a5ef12c426b81728e930c8495b837d04fe1d22925d2170c8a18e40b8898106d131e6405874b8ffa1d2a398c06501c60774102813724d61c2a38dc73118f21c6c9258bfe8e371c6c96dd2db19d1492e0b18cec8e371cc463c91870c8a18e438d8163029a4bdc1b444878d1614fc24385488e372ffc38d873118f2059c676471b99fa492c38d534580e611d498ec3b708114bde17e931d07411c6e38d8d028daf1c8c3d586d6a54733848eec0ed059a0c6a38dc0650e6231e48c38337050609f46768ce119ca016c1168353069a09446578cf102be0aa416682c1254633746208ce724c2038c01c82ef00f21b143fa86eb0e3604dc00782988e63461c19b811b19da1cc40aa816902da32bc5ff8cfd00ce00ec8ee8cf125ee079496986eb0fea1b1496d8ce901ee0bec18d924b00f2037462082cd19c20a0c681524b884e340a8eec34d246a4cfa398cced230e337439881df25aa0d3c67847318e6233a4349869102360744676918723ba31f494a8ce101da022c19b934719e24d241a982fb195e492c18d806725a6339c93082a90de20bbc11087d526894d266768ce525ee09d40ab8bfea68f1cc467486930d22046c0e88ced230e477463e929519c203b419b834d069e0bf46728caf063601a410f92d305520b0c3788ce724c21f5417693458e420a628eec9bd135a0c841c691dc8e631a4c348811b03a233748c38ced0e6226f44d683a7256e33c4139834d19c91cc666e86930d22046c0e8918719da18c43218c7d01161cc42639345074e33c41a78173009a03a40504731823631f466e80e7230e33b419b815b02de32bc96a8bff00ce4b4c13f82790dd6338467287f500ae0d34116873119e2094417483a705520c529a2c11f165d4a5604580ed059a4a529a1d30f0ec14d0611a8301054d4cfe672827919d14cf62a5853e8d731c8c00a87ab0d714cee17d8268a67319e499bc68d0fd21ff43fd53358e764cce3ed8718a663006c026932f83ae0672996c7d50dbd461e8c3932ba5e64be2994c1f319a54c9e33d849d0fd21e8428746bf8d7e1e3a98bc2fb241546f68de854ea30f4c5c1ce930b19e21a2c45c8135264e324c98d819f0036066c45a86930d2218c432193291ba2131c57584af1b8e4cac582821503ae05cc0749186a657136457a53298d1636b4994853f1ba54ca62818372a64f042498d91fca64b16dc5875323a6424b8697087e6a62f4c5c190837d0ea61da440892f115514c8632b8678a63f0c2c950531d83f233fa98dc1f31ba54c66046868b033e066c3498691005e006c0848251059a075a359c6b31ac11e863fe87a0a62f476c40587fd0e964b9298ac65d0cf20d0413d83a8a62749ac38f5311861e180c30f530f8fda1faa986c6e101754c2e6789217198d4c2691a923ca60f11dc2a453058f2e1ed440753038ffa1d2c97153018ffa1e2297fc32106614bf622c8dcca5eb0a9c6c252f3a5ea4bca97dca13071a288297cd2f515a54bde6728cf10c8a18e4657836f067a29c497ac397071a2a0a8eec37d0e930ea48ee8748a5e70e4453852f18cc21aa2977c321065d4bb66e6846f1bb14bae04682a5054600bc06991fca5d34b4c657521783de485a973c08d0d1604240db819ca5cb0c941cb837ca5c70c841be52e19012201c8f946e78dce1fdc363526f99ce178467c412b861e49bc357812b1aca09ec6df526f861649bc1d052dd8d164612937c12b24dd4b5e23c80d8a57f09fc69949818212489a095c30f257e1acc185922b070e1a4c34892d9074207c40fc898103a204ac0b1830f0d664b5c96e827f18654b766bd830b074203341a68269045a355a96bc281050a302c603822d04a1260630192d713022624190839f0cae0a0435391cf065d4b5e06080c725ae484c6348cff034a34a296dc2851a05484e06080c724254b5e0528c7d98fa4b5c61d81a318814b5e0d481a518f131f663e8cdd034e311295fc3870d261a4495f8603061648ac96b816325b20e840f881d125b64b7296fc0e718894b6e30183870d1609cc96d8a4b142a060c95b52dd9312)) (q (ReplayFast.packedGroup 6 0x1fac9ad87310dde31340d081a30fca32143aa9213257e3574177931d86f20e626bac1fd026a4b9c0fd831101c607640698065263a33946b38085020635949ad8c4d26da06840d18c8524260aa495f8d5d05de0de49bd92951a66059c01e82211aea0a5c38f871d0fca1fdc36486ef0e1201e409c84df04154dee6b082851af54afe9a382c7257d4db69ad8c4d25ce339407181d901a6031c69d83791aba0a9c9a3822f257f4afc6b0535ba5ce3394042831101c6076406980c7034a081469d870d06f21f546ae86d505460aa401c80989a77040c0429367030d0c461888337073a34ec98ec33d26b61bac97381fd026a07ec345936d0a7e152c98e536d8182031c01b80390142316298ed2e719e2038c0ec806500f21b243f2870b26da081a97ac0d3018e087411192f48dd707f409a92e703f61a2c20986eb1b8e108c6e885570a7d1bae9738cf1020607f409a81fb01c6076406a80c100ca4c7409c86eb0fea1c1c9b682070a9612529b6c0c1018e068c0d28c930e26316298ec0d5019a1a2c29f85571ba2133c98e8dcaa6b74b9c19b839d067a33c408181fd026a07ec07181d901aa0334032868b03424db4103870b0fca1b24377935b0272104c29f85571ba2133c2118dcb263a371a9b6c1fd25ce0cdc1ce813503f61a2c99e535b8d261a440fe92e703a6068419b839d067a33c409a80e300ca01e401e827926b64d7a9b3c68b0df21fdc38492a3a67a081a69dc311066e0e741c88d668e270154050431181c604d497381d900ca4a8c3038ce5010a1fac37586f10fea1f5436786df0e2602ec1888d33050635ea188d2e719ca021407180c101a60c446b0929506363134154803926d91c4e06a80d30d1619143208639258235fc6bb861503f20dbc6b3936b25e6112c6b891b10b75181e973860704fa340a303c1d904f2038c03280850fd61bc43ea86df0e26181c13a8d3a8c0f181c13a827d26cd4db60d28098a6bb36549338d5a8c0f01940ec87eb0de21f5439087130dbe021407180d50182034c11182ed017609842cc831b0c2a0aa414c829726ba181c1bc81f91bb134ee0ec80d501a634ec11182ed0176098492b859926c318546d452a383fa4b9c349869103a64d8495180850d261a440fe92e703a601940ec92a30fd609d413c86ef0fca1bec08181a101a6061c9ad8d3b1b460a3c0fc9312a6b7034c9a391dd1aa634dc0fc935b1a854a8e97380d304f209d49518ce8a4f303540639278a6c34b9c0d080e3026a076406a80c700ca1a2c672808502061fac37886ef0faa1f9436f86fb030e06249b084551ae14d8604281d90c8a18e46bb81f906de359c979838b089602ea973c1f326da4b9c6bb532985de0b946cc52e7a5f64dec99481e703e607c40ec80c101a6031c032868b1ba634a46c780e3010e0bbc9c080bb0db21b743fa87e50d9e1c1c3779361026e0e9c07e800301fe368c0ce8ca30636068497382a9013231a29c0d2fb03e6363c04380d5018e1a2c9bf8dff236211646f78031077211c40ce8de31c2a068401f841924f631a430d8807055a368a9bfc0d501a611b42378def1c2a4df62d88614a6f707cc19b936d1aee482c6a982831c254de62f08dfea6ef019401f842500f14dd617b8d94a6e734dc1418d92a417034c066920a9be716c46a482831be5355e13f82851aad4dc62cc826aa6df09e46d1536d84fa07cc709536b8d160e3453453699a4646c468f53679aae499c6c953659a1e499c684536183b2031c032868b026e081407e9360a6c709f46eb5329a42e4ca29b0c1a103394d7e6cc833d197d4d761768223010e1b7c38980bb04c2166430386151c294d6e08181e1010e0de419e81870fd64d5e93586faa4734bcc5695237802a02ec91b86ac8e471eac3914d3b9a7636040479238a6a74d4c6825267845e499a9a9c3791b294d2e22c8d9ca69308bc16e47798eb61de29a3c08b05860a8a98fc057058e4c661178250a62f1b6c05d52d38d164b4c09b808d01fa0672989cd8106f2366297dc08f26814bde9a183aca4cf023c16082a4a4b30c2430f524b845a4962624c379030d201e03280dd013201e495886d28fd7040c09b478986f20a5a3a4c49d0a1d0dd607b83748e6f01c498b471983e248ca1bac1e723fa008c0179217011a191431c923524ce0dba144c087052d066e03a86450c72461c38d9217268e0dd4624935b25f64d2c925871905120dbc0f89319033609f46b04289a30e4d1c38d837518924d6c97d934b00ea492c38c935704aa18c434786410b1e195c90b808d04b601c414485d30e6e19ec26b8173021200d41ec8ae10e922c8239bc7e90fd61ff43f687370f121d849a483a907960e34570832f066a0f74315811b25ee2baa144d32105124ccc3f74719850a09e46bd93211a5a0d343f48dd70ffa0e9c39b934883371c6c624918726b60dd497d92170c8a18e498c819b06de4c7c1d0419b86ea31248c3871b268e4d6c97d8693011a1a2c0cd869123fa04240eb82c701fa01d4925934b26421fa43fe873726921fbc3ed87190552485c19b806504b60d341448311100e32cc6878d19010e07941c6813726260a6a403d3210fce202440383a723e54cb699680baa6934bbc56952fba42e023434986450c721a3c0f391fd2482008c984836f26820b7407b926785f603641358c818c22499a624c3750e36) (q (ReplayFast.packedGroup 6 0x1fdc3f286c50e0e1c743778df318be46c42ec8d2f1a46178414d80970552029462245d98302060c0d081f703f205fc11592e706224bec93081d900ca1a2c0d181a5187e49e43f5849d066e14fc2a5820b0bc631d42ec85df0bc20ce46e64c75a5ce0c4497d926100ca0a7497980050dd601e22f1c3371bb2484497985e30bb60ce261fcc75187e4a549cb4c5f8342347c0d181a51932317c94a921326d635226f9d2e706224bec93081d900ca02ec36e87e50dde1b643fa8707045636149c6929526e536ce0d0817f04560c4406a80d30c2a4df468f81a518be4a546f94ca382fe4b9c18892fb24c207640328d8f2696328c0fd8db323f20bc405d86dd0fca1bbc9238cd29b670c4497381fb243205fc06a80d326fa36ca651c31102fe4d2c97d8d8f25ce49840ec80650d1607d46e9837905de02ec65186db0fee1be438e92fd030e003c14e8def1c2a46c49bc534b8d1637bc9bf93889947068418892fb02fe363c0fa8dd305de0de4973926103b2019434580bb0db61fdc38e92fd1bde385469491b1034606946ff8ca318d2178490982a9053548463459210a5fb05fc18880d501a61c4e9be8dee82ff4b9c18892fb24c207640328da7269605fc6828ce727320bc405d417f8e26369c18892fb0d164e6c0bf92fd15fa4e740fc8d851bb24da42f08dcca5fb4e6c0bf939f0e26076497e939d03f24afc69d8cc6a73b4e6c9cf934b1b4e4b9c18892fb24c2076403293a1273a02ea9d0d39b27414bf69cd818125f94e6e389939a82ff05fc9cf87132696369c973831125f649840ec8065274602ec9ce81f9274b36141788dd8a73b0c4497d92e703f64e748fc53a38e26076434586d90fea1c1c9d092a3257d4e8636e87e50dde4e7c97381d900ca07ec9d09247a48e1faa9d0ccd3273f1c4c09a81f524bd4da6973831125f649849a581d900ca1c4c6d38dd91b0a0bc405d80d501a60334063868b08b24da41dc8dc682ff1c4c0bf92fd273707f469652fda5fa07e49cd539d85e2363a9cdd2fd089a0c4297ec1a10e264d2c6d3822b25ce0c4497d926103b201946c28dd91a320bc40d181a50176324c62c86db252a484c3fb8d4305521ab438e92fca7334d2c6d3831125ce035406980cd018e1a2c9c9845926d20ee467a5397997a30fc65b921326d708849b5527980ca04e2644c0c1018e02846344713a5ce0c4497d9261269607640328da726e202ec36e87e50dde1b643fa870724f24e4c9cb938b1a1e4e3438993751b1d1c4e18892fb0182031c0d081a30e2632229cbcda724f24e4c973831125f649849a581d900ca4dc405d86db0fee1c741bc9399052e0aa49cb53999b4e0c441f880d3019a087432086390b6a09aa9cbc22b272b0304069831aa7270c4497d92e703364e469378d04889f1784227538f86ee45da9bad2e706224bec67381d900ca4dd29c6c31125f6343c9738ce703b2019462881a51b1e4dd60fb8cbd0fd634ec1c48204a6e30bbc9ba53698dba1f943b983af0066019420c937107f94d8619b8268a697369c1f8831125f64b9c0ec8471250e34146ca91f91c2a49ec6ec81ed03ee31c41bc8d2f19b2069469d4da78c3608aa696d2bf1ba607ac694444da43236ea115cd2d045636640fc8da284570c4469680d501a6031c345822b24ae36a49be8d9b08da11546ce422b86224bec6968d8105de4b9c674837924c2076406a80d300ca1a2c05d86db0fee1c746d38d9b236236749be8da90bc22bf4114c29d05361a8c285822b045217ec8bb401385de0de40088013031a113414e4da7a5ce0c4497d92611a5a360417781d900ca02ec36e87e50ee60354063868b1b4e107c9b083fd075e0ed49a5536181aa034c2cc859b26c134b669681ed1aaf0a147094d2d9aae0a14696433f88de1a2c9b44339867e0ce48bb538b83da363a9b4d36908e207b49275389a36237fa97ec31125f63614973926101aa031c032868b007a088400a8299075e178497e4d578d1e355c30f5287a50e37dc2368e06a4bf374c0fb8cc6a4171b6405d4d57a4164e2415682a906220a146ab925f18d94e261889385a5f64e12905c31125f6482c9c2c2851b25482e34783110d264bec9c282dd24f6035406986150b6207f4973926103b20194172920b03f24e0c9c483a719ee33e42368732a7130b9434783110d264bec9c282dd24f64b9c93081d900ca1a2c9c183a706f21ccc5658ad308964e1e1428e02a70b0c4497d92e702564e0c1428d0326ca364a9c1c2851bad4d961d383791411499699482e91b09482e18892e700ea355c932920b06a60d340fd4311862235dc1889364a703039430d8d10a6f74dec17a82f71acd4dee6bf82f31bb14db62378471249f493c6ff4311862207dc65d827d19ad4da6345846f08e24da26bac2a905451c862f08d8486230c443908d75257f07b40fc8d189aeb034c18887211ae91f7e3fe87df0c5935d66e9922b1a511c866ba831125ce4afc390936584fa384a390c085067a0bcc0ec80c101a601940f687eb0de21f54390827904ea34449b2831b04460de49b5c2a9052d4d6e3f286ef0fd54afe67f81ed19b935d61888d0d03da35da642c39114cd1d561c8936a8c0f1a2c53d839715950c4618881f90c0e35da398c27d1b4d181e923860686230c446ba8606862335d40fe813525ce07ec18881d901a601946728d670206) (ReplayFast.packedGroup 6 0x1ac46c253818062115a9bec30b00260e829b2c0bb24d204e20c0c1810d16004c9b28548a6eb02ec36c86dd0fea1f94362877300f2001c1fd53738d164dbe8c28d18a6d705f40ed92d51a320d7c1d253698d164d9e0488458a6cb11dc0c04d1fa51e347a9aec33d26971784538534780e20bec06c53258d1646146884c458d16461468786b118894bf66ca86b118e14976320863924b908a638e8228a5cf0c249be52cb87e211b462f9286a55f3674951c2791ae149e693c85489a93078c0428d48a4f312042428df684530de417780850451498e3519176a4bb0bfc057445581221a2c23e8454a48f004c93b5233802648663459306a427365404793411afe09d49ae4409a42610246c3521387e211b42048d8aa4230ba41798d608bc70c142f14df38d16004c6d9c4850a913526081833d257906060c08ca38d1622d60488d488303328c70a80130c8218e46ff818101b6038c07280dd1a52368c63492350116374c3588d8f0bc20de445a8db305f6036423a8def0b6a384c6ecc59b161d36ce70a8d771b6616747094db38c8218e49924da79aee385432086391bde16fc6cdc5a3161d1ac617c9346830337fc0c08dd3089b1ac42268d768d634dbc223c013246506066518e1508de021403281e305ee02ec36d87f70e3a060497d86b11b1d06066518e1508de02140f1806505ee02ec36d87f70e3a35dc0c08d8f0bc20de4111829c830335dc6518e1508de02140f1806505ee02ec9b7808f0db61fdc35686d90fea1b3c042806505f24d1c15182a718d20aa410e80390132111c0c080149aaf166c6bd4d4988e61152359c6b31ac91b26048868b08e603ec36484589a7747e46ec4d1588fe4aba655c2791aed328e30d8d571b45326607280dd18a5317e30d93871b39178e04782a7004a178a389cc6305ba1bae15693648bc71a4c347808f05460a9c06c822f0bc51b2601380d88d734ab46e645e381de0b822ecc08f060a0a9c019868b08fe1162204c4790c8218e40479341060a02be2dd861480274b9c00980e501ba02bc6748c4124f6186c9c94311a5f6363a05cd37d0c36366a057c0d5255e02e40f68dff015e02e40f68311002603941158e1525f6363c0f58dd306f207a432286390bc237bc2048e0915ea08445698b0525e613841b483711625102606a80c1086205fe2b08494815f02e40f6801301ba03940bf8dff015e368a0bfd27b18d102be18892fb0026037405c81ed1b1e07ac6e9837903d2334c0818409015e4b9c93080d3076a385463485e102fe47746a944098026039405c81ed0457186c6d140b98026038c18880b92432345205cc01301c60374622927b1a460c4497d8d0f017234bc2f0868b1a3208ac1bc844715f908ae00980e301ba311493d8d2306224bec68780b91a5e17840728d11015e4b9c9308d1906f234a40fb8cb3020605fc684822d059a49720bfc065007a088435c829c8173004c071938080270c4497380d501a61a2c0bf801319ee46c49be9392802705fc973831125f649840ec80d501a6019405c822b03d207ac0f686c9269602ec36d87f70df21c743bf85d926fa1a2c2ec91b11b1e10240098103031a0de46e9440999b210246ec45d99996361c6e5840982060de40c6422b817205fc973831125f649840ec80d501a601943458ca303f207dc3648da7045610248d885d90bc61be43fb86db017631d4976837915fa34ec3048d2e8bc706240c5810306f2331a2ecc0d301aa0c440bf81f90d924b9c97d926103b201942f185d9017508ae6d38ca303f202e40bf80d50d16068464c822b0dd646c4976837915fa182422292108dd74abc943422b834232646d380d301aa0c440bf8ca303f21b240fb80b904564b9c97d926103b20304032868b01761b6436d87f50fee1b1437c871d0efe1c4c62f91b10026040c0c683791a323734375844f000e01e2009ccc7199a004c2274c5f9b960de462f4c999b4e034c06a831102fe328c0fc86c925f6178c6f94c4988621252389cd2f1bb232ac1bc82a9031a003c14b433f8dc602ea05cc17f25ce0c4497d926103b2035406980650d1602e40f581ed1ba61b246c7934b01761b6c3fb871d067e37bc8d88e151bfe1ac61bc82298bc208a219fc31101a603540bf80b903da1c4a05cc17f0622076406a80d30d16328c0fc81f701721b243588c49081246c49be92ed06f231d469d833e98eb33642378ccc881307dc0fc817f25ce0c4497d926103b2347c9b3840898934bec6c3937d0bc51b2636482ef05e2372c9be8dd88d934bec6c28d8726fa4dc2358c0b9194607dc0fc817f25ce0c4497d926103b2035406980650d1602ec36d87f70df21c7420491b126fa17643588187001e040c14e926319b11ac665180b90bb21b643fa870703f207643458379254634622ecc6dd0fca1bbc36c87f50e0e07e418892fb1b0a4dd468744099996361c6e58103189102e62ec8da701720cfe19f8d2e81730c4497d817f0bc602e40c08183034208ac973926101aa033403281a3034a31d423792af193a318c6f4929524263534154803d04420a5c38f87e50d621b2400a8079075e104c2044c758886484261fc7e50d61178e965846f1b29176665181f906224bec6d985d90bbf4dc49d245d9994607e46d98183034205fc11592e706224bec93081d90182031c032868b01761b6436d86dd0fea)))) (q (q (ReplayFast.packedGroup 6 0x2dd635980b925b5283605c933e815f0fc43208639015d1b2699492651b011ace05c819b00261a2c30d86c919e234ec046819f00621acc2f0877f9b9a116423e8dd28d671b2435982f91b091b2636480130d16152436480b900261a2c3bf809108b200c48fe8cfe8eff186c36480b90336004c506877f05f222866c793791c291dfe34986910d162282364c0b90336004c06b8b7525f61b2462f877e8d93035c068861b25f61b2434580cb0026067c017826b0c8218e41f885b49957021c95e46c98172066c0098d050d9249ba5bac47716e9317e9cd85e10d9211d46f44bd988ea33da5bac0d700261b2405c84550c364dec06b80cb0336004c3458bd9242e067c01780fd054e1cc407180dd1b1e2dd42f08d232482318a5ecc0b903363414672926f24ce09d4670473188d602e40cd80650e62021c05d86dd0fca1bbc62f85e11ae22f646664c5f80ca33645ec8d7e8e6311ac06b80cb00ca1cc46ae8cbd01120cf405d9269258931162f08cbc97b30cf409b4b759a5e49046384afb9b2a168c6ae4a0d817233fa4a0c2f31ab92286046922f033e008c08480d901da03dc0eb47558ede1b12359c0b900261a2c6788d85011a1aca398c0b900261a2c67c8d8b0d6749cc0cf445583ca334c90b8cfe8303362c9338d4c817302e407180e50302115468885e30d5e1cc46b045e3861648aa22ac447030302e407280e30bc602e40c080e306234dcc6e941818026060405c86b305f61b2418880db0d160de457e88a5268e11dc9bc8013030202e422a80db0d661a2c452934708ee3852359c6b326c6359a37ccd671a761a2c32086390b7e372c2d18bd88d670c44147818101721154071868b06f22bf435983f123621be42f0939f230a348a37cc4551afe115413e8e188d671a2c0c0831106f2115432086390b7e2bec22a868b03022bf43028d7f0172038c69786450c72097c6e18a6902aa0dba188c0b901ca038c18885e3a64a368a188c0b901ba038c6228311017203749c480e3188a115497e80130302178c3598def00e64e4a359c68b0c8218e41f885a30b7e25049c945e383021154320863908ea16fc6f785a30bc6107c70945e38d1612245ba44558172039406d818100261a2c23c861b0df232646cc808b06f2228406c83091ac202e40728730817302e435984550bc647e43578df304f24b022f1d37d08ab1acc05c81810d16178c22a8df30eaa0de457e86091c2a461469783a715951d5635984550d164bb48d8936c88ab178c359846b08aa4b9c68a87551b9611b46e647559a2a0604345837918be111457e44558d6611ac009868b08aa1ae62a48dd288ab115492385e30302004c34583790d72461456583a71a3d1ae6655924688ab491c2f186b308d61a2c23686b90d6611b405c818106f21d5422a92ca8eab0a3c349868b0d1e37fc93d82dd18d20ab450646078eaa181a2f1c6b30172004c2f18df3245211c423792dd249d495e1d38606a49f1a2c92752299b2a023c9a092289be7495c6d445e38d6602e400985e31be6363a2f1c46b0bc51be62f18d808d6702e492386f9252e1abc3595297a6fa1be2636d2771b1d1be69b5939d010a019492380b9252e4bec93280bb0db61fdc38e86f9270a4e0c184807103020214009868b06f222940c6800f052e0ab423c80d901de0a146365297a52e4dae05c92a0a52f4e7492380b926d64ca494b536b88f2491c05c936b24254e760f181db26e649f294bc181010a019434580bb0db61fdc37c871d04f2359c1bc88a5031a062c00781a1052e0aa415682ab189a4a5c699524781724a8405c8479248e368a359c2790d654dae00985e2a42709e46ae47218ef20fea226c1a1014102e60c080130d160c3c909807125f60bec226846b0e4202e49b58d3b01f603643048948a6d70604009939f25bb4a3c9b6472185f60fc4364861b250d113690982fb002611340f1936b246a4b7493e444da4260bec00983a1089a484c17d92fb00e20c3c0c08013273a02e49d18d3b01f61b2439080d8a73b11dc23c939f08ea372a3bfc47908ea37da226c0130d161dfc9ce854908994e763bf847708991dfe90992fb010a01943bf861b0bbe4e8405d477fa4264bec042806508f2177c05d86db0fee1dfc23c921325f611dc9ce53a786ee4e962ee85d722ed1c863908dcca7474bec0c080130d1615249cfc68b1bde363c70a91b1273d4e8636d87f70efe484c97d80130d1615249cec181010a38546c78ca31bfe113e1da844ea737363c2408d86a4fb078c6e95213888e484c009868b260e374a390c68b011e1c844a44a479a76359c34586410c720fc42d185bf128225145ec8afb01b20be46c283170522291a909c0130d16484c235854924f94db6345846b255a4a1a93ec68b0c364db470a5213a46635dc93e861b26f60604345939b2362484c9ce939f86f24de457e539d80e6004c9c9521383c6021403280bb0db61fdc38e86f903021a2c90980fb06f2088c452818b052e025c0d082a9014a31c29cdc18100261a2c32086390b7e37bc70a85a312822bec1bc9393a726363a93ec47926f649f423a8deea4fb190431c83f10b7e35dc0f1808500ca02ec36e87e50e22035c06581810d1638542d18afb06f20e5c6c7927d04c14e663fb877ea72f023c17c80d8a7270be404782a3271b0c6406c53899aba1ac4626538798b2) (ReplayFast.packedGroup 6 0x66e32286390d460dbc30d8043015e034c063864103360a9c01989410df316dc8c1419b9b1e0de4223819a8d47186c02180af01a6031c0f481f7128210cc94686f9003a013415386a28df30304066807e8d47363c1bc8e151a5231a42f081a51359066e6468a70830309dc0c04043810a02bc0ec80d524fe4974943937b033637346b38d3b1b964bd41da8455198e040c35185e11b0a4e1c9338d430086005435687f70db602ec06f8d2c8d4718e46b380d524ba34ec6e585a30026306c32085bf0d261a4437c8b0f0306374c4fc8dad03da058c0e84455826a497a0cdc639015e035492e86410b7e19140cd8d711c0e4a7450681f71bfd066e05780d524ba18e432085bf24fe021406980c70d261a44322877f06de291c0f68ac108aa0a3c93386b105460a9c0e982a9043a1a8c5ec8d6d197634349c48d33076a040c0d2804301be00540cd809897b30cf465b827719ad1a8e3518bd91aae35b25ecd2b30d471a2c5378ab10306266222ac6390c8216fc22a86a31ada35746bd83790bc23762560c6390c8216fc34986910d1635fc66c8df7067a38642cf8a6f15624d4c0c186b103a62662523c6450c721dfc1b780af01aa497461f477f815e07dc3bf4a0d86de333419e8a6f071a2a02351c33d148e0de465e44558d460c461bc934a830b004c6078379141902be00980af011e0be41538025030a2ffc07980d906220fc45ec4311830a186c6828ce519f233c432286410c7216fc67b85a308aa0dbc657833d15810616057808f05f20a9c0128c99015e0a3c62f938724ce350c0218d6700d2186c9768dcd010a4dec04782f9054e08746e583b5030a331c08181e1002a1ab43fb86db0176037c18841858026061460d4c5f815e023c17c82a7004a317c64cc0fb08ea03620c2c0af011e0be40c282a698bf02bc04782f9054e00944508c5e98db12748bd4ac18d162ac42248ac098bf37fc30d863908aa19141b78c3f888e18e432085bf1aee1a2c61f8ab12566385261fc50b1c2a4acc5608a6f0bba175c1bbc37724c51156057808f05f20a9c0128455114303ec35cc47701b11156057808f05f20a9c0c28940833730fc3694185805e0094322863902ae0d9c0a440af8c8218e40cd80af0e36078c93e8dcd1ace361469d928f0bc216fc6e586f90b46061458740af8d7233c405784548d7349f4057d28f015d066e345819b0c361c6c4508c5f19321ae42408c6c99331a2c64c916f1bfd32661f886450c720dbc64c8d9b07e232643458549088d366e240844699330de43458a710bc249e470a4c5f9142186c38d8639002619042df8c5f183637346b38dcb1a7601b407985a30bc21be458781831ba627e4944848700fd317e31c861b0c8216fc450871b0c8a066c1b7837918be35c46668e07253a0cf45374c5f9142186c38d921918bd2bee4c58391133d291e19e8ccb19b231146cd4a0d8026302c5fd935d186d228630d871b0c8a18e40cd836f0d1636146c58d5d197a0cf4351916f1b1d1cc6026807e8d47365434586410c72361c2df8afb14de2ac4560845986ee142c35193a4888f35dc19e8cd28337111c450871b141a054c22388a10e363264398928f141a066c6e9928f07e21c6c9308a47249e0de4947868b08de17844598afd045234a43fb86db0176037c634843308b1291e9478e148e6328340a986390c8216fc50680f30d261a443988dcd1ace372c69d8a470b4617845878183251627e2398c68b0e621a2c2a48c5e8e374e4438d4da782ae36d264cc8a1088e11dc636c4751bfe374c62fce1506f217846d34a0d8026190431c8c0b1836309c61b83790bc230bc94785bf1b36308a4a0c013185d228623c925d251e1dfe0098c2f0d67055c6dd4447888e31b222cc04d01e601bc03f444788ee363a0cdc19b05de0bb46b3419b9282361205cc4490c0d02be242925c802702bc05c801324a902e605c809100261a2c359819f0062116406b877e817302bc00992550172066c22380af0efe0c0c1858b7523f2317c2f092a28eff004c1d080ae8d672834223c447015f02e4009868b015e33c4046819f00621dfc05c80af261633c4345808d0026067c07e8023005e1acc64c819b011222846b392fb1b0a1b242f08d3b0612347c67f81dd26de374a67fc06519fe02ea68fc46b08da4b9c6e54cff80ca1b743f286ef26c204da450c6b3015e09e46cc40af815e1a2c048801311424e040cf48a18172004c34584730a9233fa398c5491bfd02be057873125f648cc4504d15874e0812450c0b91142066a646c5e11c2931166228cd896eb36746c085e11b511cc605c873108aa11dc68a47318d6602bc9bd8b750d160234009819f01fa00bc90b8c990e621524057937b0d662dd4046921719321a2c009819f005e03f43988c8d25711cc606b82a70e612dd605c923319fd02be05c80130d1611e40578d1f00e20c249738cf7011a48bc0cf80d902122dd268fc47900261a2c2a48d77191b09e43598da296eb1a4c3488c8c815f11e400986930d221a2c5ba808d245e067c0118109015e0c2406c8c8d81f203bc0eb40af88f22dd468a86b3193202bc1828c8d255d345605c80130d16152422a4c998026038c0729271193132361da846d01124844009806501761b6c3fb86ad18be4ae4345808d0026067c08480fd00ca088c00a803b04f2323262fd2131b01)) (q (ReplayFast.packedGroup 6 0x1664115829706f20c4419cc68b009e01349448c7d134a11244d6431181ea1a2c19c42979b02343c2048d871b26039c03583b501761b743f2877307fa0a0420983111a6d08ae184847901ea4bec038819b011603640fd81450c0e363c1158d2906f20e9c5234229a5f6004c3458c0f18261c7460140ab80864bec03880130c62190431c868f05f6186c0558c1b1b9a361469d85e1052e372c2da8dd704d6166c00e822d2312350c2c88dc70afa2faa055c61b00860bec97d8071002618c432086390d1e02ac6138d8b1c0e0de414b8de90b6a380c135859b003a08b48c48d4d0b2237742be8b088157186c055804305f601c434586410c7208a407982970b6a09ac00e8339867201fa22cc59b099e2f042e78bc8852f03cc219807f003e4602114d2fb0bbe0bec03880130c621a2c320868f186e303c23785e106f22bf411487f70fa60a5c611860f18661664135918b045a307c2c78c070afa2c2a14bc46f0026183c2cd8c328157374c6ff927d00860bec97d92610c364dc44a080f306360aa42858dbb08b202ac70a8d8f0bc20de414b829b066e0d4c38f935b19a5142e2378e1488b34bec9b8927d24c238546c785e106f222cc967829a83d3120c97340af99da004c0b48bfe808702bc672804303d233a21bbc08f22e907a613d8d02815f02bc0218d991ace004c60d8dd301ea0ddc0f4444d860a1852225c06d0621111e069854886ef1a2c19cc48d0a7d0c46028807e83d3004c60d806d04e601fc0288d42815f1a2c057918503d10a5e1bc8ac083d302bc0098bd9185d02be05780432422078c04286450c720a5c06380d303d235c46ce8e071a4601a41d380e71bfe07dc1b78ccd25f20cf453083790c12362c6ba873283d30a5c06980c7008602bc22381f706220a8c0f482c70672343468882731a110ce615486450c720dbc303850b2422078c042844d074e039c97c844b08b217742eb86a319760ce41bb46a380d21cca22ccd7f04e6356a226c6450c720dbc303850b1ac236a49af837722f64bca1bbc6070a160ddc97c43118c8a18e41b79211089a11646868d0f1a5e32cc19e831088b3181c28581e3010a0e9c07392f90896311403380bb0dbe1f543ab84590bc217742eb8d5d067a35245308661271d11660f18d7f1b2a0cf498e444d96ea4c4c91c44478086111c6d142978d160a5c9838dfe852f010c14b9219088d0dde2ee85d706ee2982104c54b01d201342268208888f010c0578447128234a46bb80e9009a191431c8e150d46078c04280e700d2484423780bb0dba1f943b983a700da1b84285846f00d2190431c85bf1bde0ed42d1840315a22d5c33093a6888f1a4c34881d31a521a2c1d38e1518d20a760d289b5133e11644de42978d164c1c6d141e9811e1a4c347923b054502be02180af011e0c14153822f004a00743208639052e030406a8615053a1bac0f4429d8066009400986410c72304c8c085ba852f1a3c349808f060a0a8c153822f05c200940098297090a036407481e918250a5e6d181e901d24b5a0f4c0132586302a057c043015e35c46ce827b1c0502be37c80d501a6185432286410c7202bc0f481ed06de4e2c1bc89410b7605ac21991c70422111c7048a7322aa299a057c6f901aa034c30a80c1019a010c32286410c7202bc0fb836f052e31641bc829d009a1bae2dd86e1886601fa14ec0131816304c6018bfb074e0cf453042978d26010c32286390df203540698615015e07dc1b786070b3248440f180850d221a3c16e81d318b20de450682971a1a1bac626429780d2088c14b826104f60cf466b4297844601a438a87110f561f94370871f053a0a5c22582ad25be02ea506c6450c720dbc6b08d1126be28346294c599b02357413d8d92815f02bc6bb46f98df21a2c6d98dfe8e27362c6ce86930d1e1c4a37cc6f90efe30fe345918517b305a46dd4a4788922b4a3bfc68b230a250237cc0430d161be46ae8d611a1a1c761bc83a715a6112456546f988f21a2c2a480ae81470b6405146db83c602143458d8118a2343c0d280e1074e08244de89b50e1a112c99646b38dbe02ea057c069008648440f180851282363c1bc8da3015e34a41d380e715a6112c05d86df0faa1d5c98e86b3088d02be3228639015e115430346a3a4ae02bc22ac15706dd066e349868f05ba363c6d18d290dd631a2057c6450c720d9c3034043815e031c069804319f2186c38d86b1054e310400e818180262ffc22e918919e9010e05780d3018e004c32086390086060460d861b0336361415380330df1066e0c0861b25da34ec9bd80af1ace4bd46e680131836010c0ec80c1019a178422a819b257e10cc39880690026306c0428c5901be02ec36d87f70e3a01fc14c8051055e350a0cdc1fb0026061660d81691b59060632286390c3606146b8819b06de333419e86a30302380a351ce070c8218e41bc8a710c0a16dc537419b830a004c6d38c26830b186c02180af01a6031c34986910c8a190431c86a306de066c0f681850d620a9c0e980330df2004c3458c0b17f6300c5fa833d034a266c2248994830b02bc0cd81ed0c8a18e4351836f0c36010c06080cd030a10cc39886450c720dbc349869103a61dfc1bc8a471583178491c4a479afe34bc6388cd9067a28360d2898a8eff1a2c6ca8d5d18a232f4687833d034a26544c584591335) (q (ReplayFast.packedGroup 6 0x304a318c013181d18260098c0a8c0f004c5fa45df8026306a2eec0131865156618592d6890f021408081a3030d104639d81cf8fb61caa0e6c1cf0d3e07321bac375034a068c77d43759e52069c7c6431583c601a419e87ea853b0e9c18a425980e61042115c1ed0a91066e2ac818183da151a05cc7ab0eb102be83d833d1f89028602187190142028e1ce80428143010c17e86450c7202841b581f50741028619b8043246a0bf41c386930d220e8406381f9015e0284358934f03a600744a092d902c631f44fe8c8908be4a62050c337015e010c17e83a10182031c91a86930d2202e4051804d02c6074405040a380860bf41d080c1063607e491a830f070e1a4c348868f03a60b7c028816318fa26f40518c888173010c17e83a103f22502057c0af00860bf41d081f9018e48d490d92d503361a4c34880b90d624d3c0e9801d1282058c9698c7d0dde1f9437d822b03023102115c089020611240c440bb8fea1bda05cc04305fa0e840fc8d8f0bc2186c8fc40af80860bf41d081f92436334a051c45f22fd010e0518db50086028c0be86450c72485c1b49187017236b2051c0a302d21dfa051c043002609640518c1b02c605bc6e8931b008605f49858d19015e36640738dcd0112004c60d829d03ba019c97d86c900e202343498691245e075c074807f231210cc20985dd1b8e372c05d83b3099e1c8437140a384b201c402180130146309c0b1822b03e637fa115c013184e0a743498691245e075c074807f090e37fa051c0af04b24bec36480430146058c115837501a607cc9bf8d2903ca368c07383a700ce0224046868b0bbe06740d092308bbf019c0448071005e03f41348337026e1bc43ea86df0176039c6d14375808602bc34992fb0d92028c14e8071011a1a4491781d701d201fc2ee8375090e34a22eec07108d603641848433250d0dd6021922f034202bc97d86c9014608ac0f2806701120dd407383a724610dd60388043053a1a4c348922f03ae03a403f80af090e368a115c089015e4bec3648043242e32cc65f83a706ea08ac2368c7503d2332a1bad2fb00d6236466581e91889028e90b801318264aac5fd8c0303ca0e9c0518013242e2fec03380890d1648bc0d082050e1a1f5436f80bb08d615246174259808605f400982592616306c14e816302de0dd498d922e86eb18c43488643098e37446498d670026306c03686930c8218e40eb80e900fe46242198dc71bae372c2dd84af0b3e133c5c942598086485c322863906de02bc00986910c62190c12c8c271ae236746918ccd053a058c19e83a7193a05bc2638dfb14ee12bc8c48ddc84b3010c90b86450c720dbc303817d0892461a115d217196632fc0ef80e7074e02ec36c87f50e0e08140d08cd303e648ba0cfc0ff026d02be057807100860234345822b03ce067c0178375267508ae05780710086485c322863904560da499d802f23fa07cc6dd422b815e0bec11580f300860a74038816302de01fc90b86310c8218e4347861b23120614219858f0b6a09646698e151bde384c6a98e091bc6166c267857d1781142e01883ec845702bc17d80710086004c6178185811a07cc45040af8086023434580af03ce067c017934f03090826018801b08720faa0c2c043015e485c322863906de004c0c2868b011a079c0cf801b004600bc07b924102fa461c90b86310c8218e43478209067201fc115850b230a4624219858f0b6e363c12a80b926a235347038c63253a0abc503450b8d1602340cf802302fa461c17f80d9090a02e46ff422b8456330a19cc013182d08260b486070026112461340af808602bc6e680131836023434986910d16082435882f9054e00bc0ce81d702c636b2104c17d242e191431c836f230e36142f0861b1a7502be02192170c8a18e41b780af04110a76027829c841305f41049186815f02bc318863902de1a041b9429d811a1a4c348868b2661096604686930d221a2c12a8259005e0b34997422b867a3592114c24922e5082605c8db48337019c0348cba815f05f48c3808d0026309c30d8c370bc2303c17c82a7005e47f4051c1f3185d010e02192fb014633e438d81e919ee11b41da819b015e4bec9308cf119ba077c0f48cf700d6339c1778ce901ce02ec36e87e50dde1dcc36c87f50e0e0e9c184801317fe01c43228639045208b4104826904d60da42cc820b02b20ff420184df19f908a66748ce10502340a104c1e919ee01ac184801317fe01c4116826902c6055c19b92e88337028c02192fb0c361c6a051c0a3187e1dfc05140ab80660fb2051c04325f6498405580a31b9a4a846cc8d1901ce076c0098c1b25f61b2418481e91a3e372c03583b501761b743f2877308f218542cc8dd707fa105c9008dc6814702ac02192fb0026028c6138d230e2637fc026829c8147010c0558229045608241bc83390336022c1148379067203d497d86930c62190434791890b1e028c204c22d04a90c460a1811883374bec0cd829d80e20c42104c0f525f61b240388d811b2a343c1d3820908661cc468786930d221a2c0e9829d18a1082697d8d811a1e0e9c6c780e708de078c930868b1b0e01ac05d86d90fea1c1c204808b041214fa204c06b1b1e1a4c348868b03a64cf436d4297818203142a4422b808602ac11481e325f61b249308071061207a423c80f50c2a) (ReplayFast.packedGroup 6 0x472446a49638c8e163a4aac381128623e44bc89630a0625524b1c4d7010a022428888af8f4234da42ec4a109890e061c085330d16334a1c0c0850112020c043869d07062174457832107021d3c0e787830bf60af4120824b12c616444b985650bd5334e47c89790c9e334c3504d958bfa1a826c9c64f1b0f0e0c1f7c5ff0d410f961f2801f07dd361602c8d8187720f9a6bfd1c70c7616426bdc31f0e7e0cba6bbc78f0e3935d608f84b89ae314c425084c69adb17c46664d61a6021eec2c086270961357625084ca9ab70e341bf48f991f24c3c67f87129a3302140418d0c8bd317d43fc875b0bd123e647c89550cae346433d4d4d87ba133247cc48d11f10d0e18f8391068523e632b88f91a9a19ea6abc7150f0617aa6a9c6470b22163c02f83bb07cd3536271892e9a931d348e292fe9a8702140438ce89a771c0c38e4d378f5e1532699c3dd237534be3c78d2d8fe219ea694c6570cf5348e3f4867a9a3f15c42b780349a3313844974d1189421492678c3172719085e10b820f01b1235667888d5071222ba687c12d098d343608f81ac9a131cbc15e4d0389ba337267fc5f312e533f63fc8321256a0e0267ad3370ced33c6042808706fe22ba676c77d0f4933a6190838099a717bc669875b0ff1333604480871999338612382bc99bb4cdc33d41ab810a020c10081aa99b34c3c33d4cd788ee124c06c4cd38112021c2fe896312e633362b485ea8a27126c2894ccb811211bc3b44cc780360942661c3b7085a46ba65fc059248932f602d8254997732f40f08cba997b40040f281e31f61308e07c8c229977078c7e54cb783da03e435c46cf8082019c06f8cb3033e496c3674cb383520262657c65104a9327629b81d6993300fc20c83fd19271d5403c4c8d83de043c0cb4c898a3e1b8a601c0991806081a63ec1e5067a04da3f2c2ed04461f9263ac197245a045c2924c7183ba03fc267813909e21d5c37a4c698a121502631c4770a8d317e29c86a098b30f0c1e0864c815f02bc8704c53877a0f9a626c2fd01ee0c6a622c49b0a19310603781f501b130fe02a92a4986f0bfc18d461d8c3a1a82619c2f1250930be18d8c2b81ae1252613c0f7092a18748c74c238ab6086a60fc0172489306e02a9244981f03b402b8c0e982f0e0c2ff82de98270bf40fc88a0981f0b349524c0b83f22fea603c05f07cd15660fa806f0ab1300e368870897ff1df4231436186c20d6c3264bfb861646725fac481081d2f661db8b75890246ba3f1d2b10dd249ac3f1807896130c841bd4ac188ea46ba533c32f23de29863af83a8948f48940344a0d827226968d5801485ab11d424a41c983921a82169c2d505a61a824cfc0ef0396491246cc3b7235d22ce1db83e69013193c3504807895e048a402c02504a1200e02b924490031ad439a47ff88ea09623fec04d24891fee3b3868c85b7120c06c42d785b61a7416b41c580ae03ac16981c5013d1fde8d285868feb015c3f6c0ef24891fae1db83ea8fcb026436b82988fc7048c26d81388fc31a343b383aa838f07140e386a0877b0ef41dd864c8fbb488c38847db8e821cd23ecc6c30d491f5e38e87d58f3a15323e9c0f909290db63c2871c86cb0d9431f836c8f9b4a041fe47cb80e233fa3e4c05d23311e260438788889f022422747c580d64b223e1c083100d1efe327919e8f7b455c8a9419f83ba067a3dac07319311a2602d82508807193c344407980ca01e20c3c085030d0a660438298831302140c4418d810a06321ffc06b07fd0ff603583fc8133020c04c43fb80d60fea200c06b080509860358400831702140c5406980d2098209fc067027d04e603381388277019c09d413d80ce04f209bc067026d0a6e043829a8f671fb43f047ab8fda1f0a3cac7ed0f291dee3f6877a8e8b1fb43a247a78fda1ef238dc7fd0e351ba63f286e88ed31fd490547678ed21d9a3a9c7690ea51cfe3b4873e8e5f1da439747058ed21c123cec7b50f651e6e3da87a68f2f1ed43cb478f8f6a1e3a3c2c7b50f091c0e3da87028f071f6c3e6477f8fb61f123bec7db0f051dce3ed877c8edb1f6c3df46b590121ad23adc8090f951d663ad87d88eaf1d6c3ce47338f561f5a398c7ab0f911cae3ea879a8e1b1f5438646ad8fee1ab2390c7f70ed91a36402868c8e3b200c346471b8ff61a3238ac8010d191c4e3ff868c8c5b1f8c31646b58fba18b200ac6b500291ab6356801487330de40f182ef07311c4608186f980ce490a243c1db090d1bde038933a8de319ac8fb46ef811e470a343c64f0d0d1bae0399180814f022c05345918ca21642134c07104d1114e048845288af024422b427180e209c2136c07104d909ae038826a84df01c413742a7811e0a9a150c08f05410a8e04782a2854b023c15244c78ca6131a293c68b0a4d14a634585288a571a2c29545258d161492205c073081505260378148813f022c04f40a5811602922c7c6510b1d165e32885968b2719442c945958ca21652266c6530999132632984c8898b194c26244cb8ca6132a03fc06d00fd1a0e32786828d0b193c34246e3811a459a0ccc08d0331065e0468196833b02340ce452d8d1614b2206c0730819103e039840e8143110405046e1802649d236fc66b238d1b761df91a08db701448c846d9802630da364c01318551ac60098c268d47004c61146818026))))) (q (q (q (ReplayFast.packedGroup 6 0x344066854690e701a4912813e90b701bc0368e4f067a3afa33fc67f214242542cd90a28cff19fc8a0859d228519fe2cf85a3229d07fe26b80cf019a01cc038850509fa224433f837102ce05b41d1885b10e607fc2de88790c062494331888083ff234c0ff48798cd201cc03885bd0c0601b44408879119522063ea86a490f30e44967487380e601c443c8877110219842de854d0c0625543d6485b8b3207fc12f887910e6216c43b489189fa141426b851524722244960888091230334068854725b6141426b86830caa19ac96a90e525ba22441fa83971159224606680d10a8e4394282839711214b7606680d10a8e01c4492892d0a9a1eb48b486a50b46166c85052d5870e4b7496f83f525aa249296fd2d512a54b7696a88eea5b701cc87852d58caa4b4e35487d58faa203a967c31f0cc6476c405880d23de1d14197834104ea09dc76052cb8722476c807c3a91f7f1d9c4084f9b84e63ab273ac59f1c713996350853907cd38ee13d8e74922b398c13d8e64902709f4142900e8f6314cc35047959f3638ec13e8f9287e71e4497f438f84f209d482241ff80e201b40ff88f712a624544968881093219a42a687af0f624c043ca84b109a6105c20c8e9283ff01cc038806f259623ac492881310ee231c2e58667063e40647df90971f32153410181ff01fe0fcc3d88da90e8a0e3c1a052cba59623bc473885b90b61532965c07300e2172c1fa909690b712643d787b123de4c043ca84b123ce0f2c438831f065e0904124824511e2216c964c6010b2d4b06438887910ee4b0443948d392a6245444088d3063e15343d787b10f6e47bc3ca8767065e09cc1d4892d093219a419e84d4a58b01cc03892c38ada16ea960c499257f479c95cc54d0f261eb2959c0d1017e12528c0c69923014abe1d8841507f54aae29c84c4a547007c013802d00664584264501da03a09e480c46d5818a030c30a451f87724d9a144c51f23f5061e11b8268800b0de41568005030e000c0078288800b1bfc37e87230daa1e24002809885130b94144529d83c2040c09f5297878e1932947c52123614a3617680688eb303a403f472585321c943ac860ea51706e41c0528788fe0f1c22947a58f061e92940c75b0e69216e42d91e7109549fe3f487bb0b0149f62fd84628fff1ffc21f51998ad21602311c6230c4a466293cc6250cf149d60f58dba987f1a7434d81d3187e0742939c56d0b1d49c63c287c09b0316442c7805f1b0149be2fd809724db1c543be8468a4d30f641f080348a17006c285526587220eaa931c4f71ae149867439077083241e292fd06520f61784841525d84be420292bc11b06654956389924fa38a0cba923c4fd0d09490e1ee843ea483159c8bb523b812202342998528a47319ac3415233805609a2918c0cb018e0244046863d0a8e14b26e3cdc70a9d48be2818684a45326940cf4e19872e38627c2c62d0f1e12c27b9c44922b53dc67c28f71034a3bca430c5f310c13c1678f8f7306f23c1290dc08b011e0b7416b86011f0d486627984c4a42f1db439d5213863e0cc2908c08b011a14e409681d4a4173dfc0d28eea92cb17242e789649e0b022c0468f051ee547e62fd8cdca38709148ddd1a325dd3e0e3f491ef25dd3dbe2b485829e3f023c7b78f1f034a069c7c14f1f9ede022c0478eef03463c7a8cfc73f233d468622485e4a33f17ec346519d893612ca7d6c091011a14c47d651998966464619887918e7e1e427d6c4a10a553d9e00c802b04a13c168c3833d1ece3eb40d48f04a313031c0148148a30f022c0468fd91eda06a47845181995e0b7a7edc7150eda16027b7c08b011e02347858fdb03523dba7e2c2df1f0f006401582549ee7022c0468f239ee63f147c381a71e453f7e3a587429ee73dcc7ef51758642472a8b7c90909ce24f28b3c91d09ce256a8aac08b011a14dc10a81d2a2a71afc25950018f6620326bbcd7709613dce7b981a91e1d3f160d181a51de93cae0d38f2a9f630c0411a826a9f1b4ddc91181369e530bec70342b7a3de1c6c15b83349c3317d414887f9256a0dea70ac23b047a1932704c7af0a9d381e116826a9c0749341c192449bff168c1304dfb850a42026fbc0ed05864a926f9c1f1032d37be07b8de983d603626f1c1ed01b1377617c82a09bb315a42c34dd387a60f344784dd1a66e458a649cc9307f51b5e3ab86cc85130ab404c86d7051137360f08103030d372e17e831a9b8f1e7438e4dc38ab61252403c049100d36ee047830301b136d62288efa9b6714cc0ea4123884612bc09180788dcf03fc0818ee682471b9c0914dad8bfe4a926d4c06726c9369e0f0818726ae04e26d1c05f00693676337864c9b370b9411082ab05313666238859b07f9346606b80c504d6007403f4cff83de043c0a44cd383ba49b409e42d185a203b49524979a38a1d824b9c39722c645ac3544955a2d21a924a1c503232924be2b38582922f126426c84b291ab126446a48f9a5e2153c3ce880e91ab136497884b30f162032441c5030a6e158a41ac535098914563368682870304240cb41ad8a2a2354381808501060e0441a81ad02361e6c04488830a22245c6b8894291ab1c0c0418381106a02140d688f912f213f408f891691070e0468c88348a2b33fc38e438191f225e44aa83811286021404491c7125e19b424e88830a2a) (ReplayFast.packedGroup 6 0x18f4325912707560e1c1b7839110ed449e3b09125a61e4c82880c4cf0236047c48284c721ef18f48e35093823649da80ac011023601bc03681730826034405f90150929411e1d685530f3a1d9280ac06d0ab63b72715c6c90d41201619c86a082ff201420980d1017e05fc7154fbba20243dc2f090ac9c5701b4008811b1b8701bc0bb43ef9b860fbc20980d1017e05fa6e1c3ef1c56104c06880bf00e63eec2138dc322813eee06880bf00e6370c89d4f39a24e1142696c3d109b6449260fc4251bb50fbe71583ef00e201cc80a827d205921e61c693228f2f196c26987971a592016008811b0fc701bc036817087df0fbc0ee806f00e63f3c008806d02364bd21f7c41301a202fc24a8e2b002247c43858805183e038c01d807300da1a8c038806f10f23eec6b580ff0fc60fbc849487980e601b4351811b00de09d4427817307df15741f7484f80e6005c0128caf1a8d2016715801101c600ec38486d100e63ce465982a925162014427887904ea411a402c01710094a2e06780bf06353ce603980711e7209f47ac51f18a9638ac00880e3019a01cc01182070342307c0cb8f12983f068460f51279ae20f9a715d12700da01cc61086a30022046c20980d1004e005c8f8855d09ee0f9c1f78ec51c56114c22e8ecca3e347c493bc06d00de05ca8f8c06d00e6156c768512d8c3616f2893c07300da03440668fa38a8e3b427d0c1ff12b93b5e2fe890f8826243a765c5fd24e53ab63b383a8844f104c1138fe29d1f033401191fa9cd71cfc19a4e338cb619ea716c67923e20cc2714c41b08423b126e9cdd3224a109c8944dd38846109489e4833802637ac2118dda8027106420f841d225d00467198fe31ba600444198e6b0826106420e8e8f1c5a107c009912f259e1a8403880251c524184754c275213d3a3e7d08555225939ae6e980111066107420f8071213e09e486d4e41a42e1622716d2ed1bbd20ce6e9801100e601c4419909304fa44f2714c2cb0d1120ce00884271fc638cc6e988330aaa01cc038909704f2435c0398df100e2425c00980cf017e0c6c30e82cb04ea4172427c30f04f221e2419c41300e644ec87884231c82449a008ce331fc6374c7d1806f00da156c0bc8fe31c66374c7d1855b0aaa49dc20980cd00e601c403680270046005c7168011083610846108e8b1cd23b141f783e71c56213c30d85bd1daa16740968833034a065c72c484f80da01cc0388e8b04f63aa2008ce2d0826155493b807300da004442792f907de38ac20a8e28909f01b497683ef1c610046038806d1d2638b4039806d1cd63b4c93b841325da4b3c8c680830ab601bc03680631ca239bc26781dd01be213c30d8ee305ea11c42d18010909f01b40378e51099e3ab47478ecb1d3e0ab44274ecb819e00941504e8f80da156c737806f1ca2133c06683832516397c0d288289cd701cc03684019da6105476540119b524bcc00884009c5b03442aa927700da009c61483ef1c5a39ac763845308ba3b5a735c06d24ee15542098c2907de38b4013801707d23b7c93b855525fa156c0368e6b00e23a3c0398ecf019a167c98583832516396c0d28833258a1b7c3378372a617033c05f930b06363aa2985c07100da09ec74752fd80da30a40398ecf08261a8476f92cf082e3b1a1f7c0bf002e380c1f7924ca5f301cc0368c291842105460e4ea980e601b4754527781a2033493b4ea99d5a3a9420d8ea8a5db009c00b86530ca20faa7d1c41300e601b476e8eb31da210547648e419c823e86013801709860f9a720c15f0ac5374e7f18e3300da39042ab81671d65028605086b0921f374c1e7890e9c833f8c7198e41083201cc2ab8fa09c833f8c71985571c813e860b390f09c83104c27b8e4102ce43aa720c027002e0f9a71fc625066138f63f49301097138ce719806d00e638fc7d180d1019a3e942138fa11c6f155c2a34e338826034405f8e33083e10747d48fab0aae1252113c027002e13dc1f34225844e089435a4e3380da390c0378e331c7a4bb497c8e3702da3904267855b12494be60368e4300de07f497ac1730aae3f8a979c775250646ac942800902714bb62a58fe2a5d315a42f88582a5cf15b42c84f9b9f363a4a96fc83d0402237a96ecccb0d894b6e9cc870ea56747bc19a45bd8b7a18ec2dc4fe388264aca60fc0bf183d3c4e7898fe3034e3c9a789c1a903463c4a6cac6511b294b5632b86a4a59f009c00b85fd07d14b061c691f2a147034401384529ca74a7c3f44e3584924bba70fce1d1c6e386c0d28e349c3b387470f81a71ca538760d481a31c3938269808e08a06f09142fa9254993317f42c74a678c021a824aac31f14cd234e33592c491970ec464c487980e601c40368e8b206e09fc83641ff90f207fa440d217065d0cee1c3836e83ff07fc4408071213a0cec42d827d229922060ff833b110201bc0388fbd10b609f47ea48818676133c0ff885b00e201cc84a827d2281216e039806f00da3b7472784cf1da10cee44080cf019a232c19d83710746216c43b433b80de220406780cd118e0cec1b883a310ee0e447e5433b918e2204465837110ee09e413a833d0676299a465c0cf019a01c41b888c7074621dc456c391211122060ff88791101224684e84cf1f792206037807300e243ec8788fc720fe133c8e3866b0cda24b412f887690f3)) (q (ReplayFast.packedGroup 6 0x4d6e2b6935aa6bf08040d74f459e8a12ca9aec20123a14d6e33585b4a6af1cd41974b5d89c213ac5ae5353a5661fa29a8c20113f94d2e08f934a9d372d9c5d88e9b172d4d3e02f8254a69708049a0d21312f20eb2114c5cf04514cfe1d693430cf14cf62f88b48a677007c12a53318c5e1a82992c4e709714b8667491cd25dd4976970867a8bdb15ac30285eca4330e345865181823e245a89fc78f0fe219f2704ce09122d449e0678034a177093c2ca50b983ce0362851c713238a484a837c71b0fd24c82669c06719a541262cf9126a0870e3495b504189ca139c5c2503989ce136449b501d8cae45ca7afc7e90ced10ee0ba843b02e13d7608f8f5c904700444114f5d89723d163c883349e7700444734f31886216f2797c10902653cae27284e709b22dc2753c1e704353a6e302913e9d1f31e43534e7d8be237fa701c4b30c560cc26ffc5691aad37be32b8cdc9bb34cdc33e4dd38cb633726d6c3731b6d369e2708cdc800b0ba400249738cc625ca601c0df180534262e08e8e9a0b1a548c048139026407267cc5c924b933de071820699cf03dc10d4ce58be23caa5fdc08b17f5004e0098dd2999b03bc6d64883842a220a659c4711bfd322617e8dee9847040c6d3499f808232ca3c4c2ef0f11113e236844e8f8b0bc43e247c380721f0a499c5352431246e0f990a2904b07cc41248fd8be23762430c39123b5217e0778e028bb307b4611419f80ce067a2dfc0850d16022467c91b119ee021c67392fb19ca176468286410c7216fa429c68b033a00c491680d526ce07c402147cf819a01b434580d10a922502144c1f305111d662fd88608e4f01343ac461983e63222164c055133d095e16487cf0c324a92053c0a704ae020c04485ff0bfa1c9c1298f308e4f17f42ff885e84af095c0538083010e17fc2fe825310be3cba30cc01d003e0a8406b845284af17fc37787270c32035c1828453077e095a30cc6ef054200cc229847f08f6095e2f78089010e16f442981ac814f029c12b88fd01da17fc04480872172030c37782a1045e186247ec5ff0bfa022404390b9254a015c026801d0dde0a8417c885f0112412473e82792071095e053891b018a114c019801f0bfe1f3c2fe825711f9246e2ff92a5003a007c02b845301ae0a8447ec0870bfa410c42fc249048a215a393c69b0bde0224041808710be17f44b3824b057a1c9c396879f0f0a119c1e583d3079e246c47e84fb098a128449947cf8186031415085b98066114a053c69b0bde02140448083010e029c42f85fd12ce092c15e87290e4e1cb48e2879f0f0a1444233894707960f4c48d84a12649029e2f780890106021c2ff8ccd0b723d0474d824100ae029c3468d090f9d3a6e044808701063d048208ea705a242ec02682831d353a9e04380892082020c7a085ff214a3cec0748ea69e77020c04380891e824a940268ea784fe3a6a2dccccd0bfe022404186ef0b72030c150822f0c3203b47ae8f3b04ee3cc230cc08901063d140748ea68b7317fc3778ccd0bfa41bc2dc8253266116e6042808301123c540f986ef1e76186417c8f5d1ebe0a842ce8025047a06b49cb84810b714cc604180891e8b3cc479d82731e894cbe242830501b141be37792a5003a013402b82a105f23a9e044906f1d4e39f413c90489d4f09cc13a8ea6a0df40e4837827f1d1933362ff80850106021c23e8453255a00cc00f8521054a493478548538ad6355a2dfc5a30b7e06b23e7c69b0bde021404480830bfe17f442b8ccd0f9e1e143cd84670a220f2c1e98853109a4cb62509329825a132a42fc5ff10bd24ce044893322b6251a992c4cb02360cd298ec22d04d14c6e33086a4a6270bec1374c938f761c5a006c02f00360952000d37500020034649530b845a09b297ec6490b754be6325836aa5eb488c03c43ff87620ffa946c22325193f9e02d81329e570f4c6ec4f179e2e3cac7f352f38a6a131a976c66f0ada16d2967cb61023e2712945c11f11a90a2608b828897f701b40748bfa8ffb03a43fe527f8942149a93bc1f30701482632683bd22d715d401a51278cae482435246ef846a1bba851c47d0a4215124c3c2450492261a80ac5ff0635361e29b8d8686c716f42da836302913f8e11682709daf0bec1354e8f8cb2159c93f86789ca3393448584e11209393627384dd12490fbe2fb917280233a3c00883ef00de393420e841f1fa53936037806d1c9a106c7284e8f9fc600441f78e8f083e155c0378fd49d1f01bc03680110aae393a634c49b0961089e352916b0cf5004680a82270021243e2ab8c68904b14840cc4011a14600420bfc55d0d4100460bf9015224e004405f80171dae380c0b6841301a202fc03684950aae13dc764869d0d3e03340118017004a243c4128e8f0a4a065c3238383226309442ca4825823601b470e81cd079a209276bd015224e104c06880bf092a44c42ae855709ee49dc350806d1dae3b2293bc06d0ca2243c60e51f18ca6193c2835131819e03341d08042a24f0fbc20f8419202a104c06880bf092a009c00b855709ee0f9c8984f3b8106022479d5101a60212c2849c4ab0c994056008811b00de01b480a81729e2f06a40d18f16a02b3f8c2ad901507de107c20e914ca02b004480a83ef0836133c08d807100de424c0fe8fe30abe08544638829220224dc2748905098e) (q (ReplayFast.packedGroup 6 0x531e76f87c31ec553162998524a39b4bbc1c691cca9870c8418f8a6aa98317244a954859f064c82435d48526f9219603790e721023f2419e8865071a21aaa5fc25f237152f68b486aaa9772d1c598947316452f9e12f8be6a97301bc06683a106c952de2548526a66b09ec1428e86a2a34cd48a854b582360732a59c5370d41449689292d4a96312349b854af802e009c036807307da10faa56d4ad09d2137451354ad9462138c5125371a6e22d942718b94a9572c542718b24a95318f426254a78cbe2f22a52c63d1a1d528e17e83a2a943126c24c8b32a93f140c36f549d8f2231a2982c661260a1a92a4dcfbf0d4d13fe33584fea807126ca0154998236472aa12d4250b0545ae2b9916a99db17c41258713238a1e9c67642298be215a432b8228a60b4c1426a54978c56143aa45c5f92915497632b925c99b34bc466c880c971b13842738b8c91fb13842738a309103220447e548b84961c4c3d391c5066a0cbc08d86292916132a993c4e1264d52569788bc4a92717e42f88a5e9a4719746914ced91fa12bc19a4a398bf217c451c462d8cd20c7c316446399da118aa48c17d03a1523e33591e8a91b14e4a0f84bb2905522e1e58586a91319843ec548790c252168e793dea90704b427e84c6a903181450f4f6f84923dba927c62b249d3dbe9ef92171edd324e649828c866325e419847a584be169a2f2c7a50bc90b6e03982daa8ff1e4c3fc4a578be6295a8d2cc5904b133968d28ce4830f0c240c3547d8b1e017c128516da2da19ea993c65b264d51ee06a8494a8f313643eb547788fa4ab2a3ac4e523a646daa39c3cd09ca5172a38d2690b1d51be2c8858f2407017c90183e6a8db197c5b6546b86264b2aa34c0c50a8d519e23e8452a8cb0f348db546387963262a30c30904d151360be944c9a07196c681545f8bfa4b9aa22c31f288951768e98c688f1b126c22484e5079a12c4231877d0f19516e1e594598bfa165a9edc5fd27b5515e8df867aa8ab17ec2f98a38a8a711246225451803a00cc1f34d9d8ca215b46ce544f8d1a1cfc197862519b9513624d850e94a317cc2fd8a50a8931724a24544b8be62e9293cd279065d51262e98b62a88b091492a5443863e19741a04e9b9d362ca2795c31307513a6e2758b1496d3141c5d38e9b17652d765b48f2b16ba510a5b4d44916d25112a24cb8f174e138c5af5447a35e16f2a22cb7f09b62efaa21cb9709be2d9aa20c1d7012649b2a1fc08d0116075293ec3b908a50db61b6927ca83f14e4a0f48af915e456a929c06724a550f62f985fb14bd50ee27087d525a950e629c812d09f613329eec44927b950de18e832ea86b17f440444bb8c7a12ec8e3500fa01e1a9aa19c245065d50c62e3906ea85f16ec2db8483890646baa16d37d0722403a119c23304a1507e27e941ea85709149ef54298ebe0eb20d7c2011a7606ba704c4d91c11164e2b68592a84f0ac419a5173a64245cc3f48629253d50963128880a84717dc5a95421870e1af2a0fc12d0999507627084eb16dd506e1c892f0a83301fc0bc541785f6187aa0ac53926514cfe100933ea8171c4c8e286572426502c66e54138a6212842628d71077201741f454118236484a9ebc5fd27ad503e2718bb8a81b13ec26352098cde4822a05c11b09ae131aa04c20124c9501e2708b94a26317f48985405862645fa35ec6bd0cf125561c88954a80712745cb540189322eda9ffc1bd05bd46668d291988e671ccc3bb515f8e7e457a9fec6050cbe1a929fdc49b1aed348e18f87df1a454fe61e98d60a7ef0a3c16f53f58bee1c6a9f9c62f0c6616d29f8c505232946468c884b8a7df007437b53ed87224a6a9f5c31f0cce1ad29c1d38317414fa6337836a96d313742748b68a73f4e7c8b153e7866a0cc43158625096e15f433c53e5861e187a27fc4ff238d4f8e301937ca7c3092c9efc31f065d4a5e24c84b2878b0f1494b4e6b9cd61a329eec7150f064f529edc24125cd4f6626e84e717714f5e9da91318066007c89853d58ad618142f253d38c3e4f4617d93cf81f60c6a6bdcd7b0d194f3623f80d894af17dc2fd8a56a2630f1c1dc9130a797047c9b153c984021f829e3c30f05b14f1639f93c38be61a329dcc11f27714f0616c87f505b94efe13983a8a6c30e449b053bd8bee0f4c08f871d23460cc43c7862b096d4eee2f98deea773139c9b1c65726c53e4608f862327393df67be8f91034a3c0a9dbc3b92352114a497c249125d4ed62398452a76711cc2264d098bee34229c0d38117c54ec61e991b4a75f17cc6ec53ad877e11ec22953ab89c22e829d4c5f30e354e9e1c88a96a74b13744ee53a38ad217c49d0d1a50b054e7e18f8e52a73b4d4c33d539b8cc24a6a9ccc0d507454e4e3a68cd98cae33629c8c4eb09c62ef29c7c0111201230600888c0a71b004447d4da78cb6369a9c5c02f00620a9c06b9366a6e7034c06a9372a7130c0c9c3c1f107414e1607a807ea70713845c8538189b22f129bfc62b065d4df633183910d4d4dee10680d8a39b47345844513a392144a9bcd36726eb0f1c1dc858e847b08f41178590a6e70a9c0199366a24b4494406537189ba13a45b7536f89ba2ef2400c31f1002484a9b6d1cf0d4d4dae1e5858ea6cb07bc0878198a6c719ec701c7e923de4c0470153618e72484a71fc71b0e261fa48e28e3f0cf1) (ReplayFast.packedGroup 6 0x179e14895192502179a505d3bf16b62d6456a8b47052218142f4c4490bd11a065098a110d02282a50bca17143e2884340c5f32861181e9a687ab14322ffc1c682c682571a040958606a49f0c84aa651cd825a498a8cfc11b24c50b1e12282c697ff2bb42fd82450e26493c9494a19a33e2b521b6d5530bfa286476592e707960904a85836d2a0254721b6d1f9287a55648e6836d287a297c38a844917fd47e632b948123f234a43f3916925824eec50954819a521fa4a8a932d8bf61c6a50cd5532a7a28649a687ab2ab24cb4a1e93bf8ff62c4c57f824508924efa9a6d4e529012866aa9953d079628643d5943d2ab2556c250955d071a55543af875d0e9645a4a85852b02fa4d32aaec7d7160d556ea1e836d86da1fee3fd955486db2c4c57f844906d928661e58d290fe61d9c3f4874b23de2864a40955715be0e341d492ef05562c22a40d5132901286669487ef0ee65394a898a1886db17ec1b6555995aa288c8cfc245233e4bbaaabc5fb20dd54563f8879d0a9a286a9eac28f1611286650b8a1f1436456450c47abaa2a1eaa9dfd3bf0bea1fe4389875b238a4f549778b10a77f2c4c1c682c68f5728545118a5d14be0e3432f856b0c0a1a9c405880d102247bc3d5876725de4efc2d35555871a3caaaa7c5fd0b21546e08d954ea9930244a8d52278d26010c36492272991554eaa29551985e17f4a815513aa263992aa7c1fd039927fe1c8838d13fd55361c6837caa97074c0af81d4aa9302f4064831aa96f114c2b78d80a5ef07f497b8d288327064ca5b4d3f8d4234fc0e955478a8e14a2898d13108a518c606b8630aa8b17f4aa2553d8a7214dca9e85fd2a065516765920325cd533602994cca8f70304a3d5503aa061b5430f55438daa540aaa0c05f0b1d54fe2e48b7a873f23049c78011073e0e44438553d8a6e30be07d8c2ea43b1b5461b4631818a0c6a095d21d02560ab4318547d845e0a92118c649046251f2615c0c3185554ee0f891fa998f00bc6635539976e11245e549818f9e074c0eb808d2a6604244c0805d0086546e1dc803495cf546c56d84e915cd546e273951aaa6f03fc09c55358c3e122c358430386060a9aa4ec5e105312dfe5d38b7f17a22c1c1e6949d25dd54ce019802f0d1647ec91380d52a5f4da40215329a2c24ca28e6ca4b15fe47345ee4aa1a9760e4455047398e720cbaa86c1252a1954b630288f6aa0b08542b154a78cc2529aa72c5fb1bdd4a4e3468d770e7e4bbca724d8586ce056c1b746d9860e09aa358c30b0c291abe1b783728d472b442e38ac4813754bc02b809b24990b961c683aa858f3cac10bc97925dd026e10b8ecb0e4e17f432882a9070654b404d853729661904345859508ae0b1c16695050d62010c31886810db20e7435782e5081a178419b86090d46088c3e292930531026e04d82170bfa36142cb5531a3521252767c4171d9d54be10b9458a80714cc25481932802519c29554018a6653142938453032646a23edd40328022e7a1a1d3df0fb60d0aa96c5fd0ade085c2c7552b8322149a563d4bb26421e363f491ef25de2b1c5628acd15961e3456954f98b92174c58f4e658b9228aa6c2c2cd2a05085e02c8727011617f43288e6525ce54ac29b95110706026c12682cd05a6361430f87cf19020f6c309803501b2085c09494f89b0b361404585fd0ca2026c16682d30c3e1f3c0218c0b1281473614891ccaa57544473285fd25ce026c12695210c221252a94cb5d044d549e5b38b8b27f62ddaa92c66f2a47541c3265521892a035c23a85bd25da09a2542d4d91509547e17d85b69d430e345314adf8ba6172456f438f9d4239dc1c79034aa3b1284a62551b89d62b5aa8cc24525dd545e598838d15d9544e2e99512aa2b28bca89c5cb14b95206a408226aa0f0ca4a8354b980e2033ca5c5505aa0a1a82732ce652a230164926550f86ae0d2c3265481a90221e4508860514255206a408a20aa1b0dcca78c14302e53a86a788ea09ccb3994a85c47324f9540629f84a12a014fee2f993faaa0f0cac01a50cb88ee1252732ce65059a026c1c185fd0ca2541ca815071a1963b0413c908a9d573aac83882851d213aae13d827d1d555426184826aaa0f52cc30f95058e8e010aa81c49508f2187a8b6c65722d9540629f85330a56064463154ff8a8e034c30a46ab8d4a1aac32f94fd96220e345ac42278cae089a9e2d3c525dd2a1656a8397150953ee2e488f6a9f3063c0e854f787ce15bc2c8437f871a1aa463c837e9ccb016473254f59506181454054f396261814588478d8be61e32a78c27f04e63a1aa77c191041a0742732c3830bfa19442c886410ade3992a76ceb5218a09e484054eb831e049410681cc83df07340b981ef028647ea8f3c49d23cd52eea5d8b4ea9d3075c0ea820d23f538f633d8e3d2891539e0a28172a9cb2bb41e68ae2a9c708340fd4c85871a3212a70c4e714c93a6e74d8b23166213945a74e9b9d3613a42738b1a94e74df453986a6a9bf13a456c54dd871a0dea750d069071e3a82000c06b0001536e563839714ed53661c88a73871a29caa6bcaed15c6136c57b4ab395da2bfc583947315c52a865598aa1152651cc55d54d58e8a2032a69c53710115346085810d0c99533e29c84c702da075aa66c21300fd4dee109937aa9974cd4834827d1d4153260e9816103a9)))) (q (q (ReplayFast.packedGroup 6 0x23be4778fa0924b454c33b490b864a0e241a048ef91de53044a986590cf21f9c8b493fd12ad23be008922711de173c8e6894f121615b464c8e4d124a0f2c91acd290fd248be98091b4a44f01cc03885bd0c064492904c66f013619241b751cd8b9e253c8dfc5fd22fb0f74939495d9ca2247c26c895ca24f16c4a844f4d8a72520a5fdc1f917f5267e06f899e832714cc0c948058c02201242ec53110b93b7e3368371245d1ade03386b6856f3b7c15ac2b5056e50a276fc71b0e261d7c8e2942707593b3e2b991ae9d8f047c97f4eb180ba0f9a754c0f925ad3a6e27b92f286630cc41724e2b8402153a69fc08d012214aa64ec0131d8e3b3c76f4bffa29a44ec20f8edc96ff18f431f811895bf03a49524ac78ade0f6c2c7400581c20012559d4f70b2d2a8658f860516412606064912690cb48d402145af8c9218ec1b44447a47e1b1a1cfc657294d0db62d7864c8427126c25b41d583f20e8204dc66f0b75009e013839f1d960f6c29c836d0706026c2fe86511302026c1b68383004e0e7c76583e30bfa4b9c1269211088e0f6c2b685390ca204b40eb94cd06720754a5c866f22c2548a0eac39f1d96009c29c836d0706026c09681d7299a07541f185fd25ce09349088447048233fc0bb84d704264e3c008939f10e1084e013853906da0e0c04d812d03ae48441cf82130c22184c9bd4213804e0e7c29c836d0706026c09681d70bfa4b9c12682132a41111e1b9812d0cde111ca67439f81360db41c1802710ca2a84563824d049e14e4908839f29724ca2550c539025a075c0b684cc873f0e7c1b6809b07062194563824d004e4844127853926512196013853906da0e0c04d85fd0ca20f6c4328981a9661a2c4c093091433115c0214865804e14e41b683830136219450c8023019a52e4aa5812d23f61284a674a1986da0e0c01392110bfa026c29c83db100a0f8c8b08035025207540eb810f299e286406b87d294334e1c135836490cb0db41c18027242217f44028373073a09b450c938f002253ec4324a198bfa0db404d83830a720f6c40283e3006a04a40eb94cd067214e432885fd22fa0db2402c571049a16421cfd38f002253ec1cf478da5f600dc2db423d847a0a9a01bc613054d009e01b856d0bfa3604765836d25ce093c1f383b7004e00b46a991b3049a0e0c04d86510f1a327456f82dd0db6201450c8b5d244d1e3601b856d0bfa3b2c1b692e7049e0f9c1db8027005a354c8d9824d0706026c32886910a6614dc5ff83170db628643c6873724124bb41ae861126f6141c0bc478d8b7616f433786032a521e3250cc3730cde48241a485ba806f0db41c1809b0bfa194401b82dd05c208bc50c8c9d1d35286629b85fd2a0600de1b68383013617f43288a19006e2b1c64e86db06da0e0c2fe8d3e806f0c3c01b85330a6e2a8412094bb15662da61c68217842e0ea2550d459143300dc9c7836d070617f432891b31432093c12686db1e52532405086a1006e0db41c185fd0ca2286479486db271e09348d9824f29920284a5983e7076e09041e583190a66432c2838b5d16fe549c30d8b69228e51d4a9c478d86e60e743c64a1986da0e0c04d8a188f1b2a843c64d3f8ca2141c5ae8e2a806f0db41c1809b0bfa194401b8ea9193b0854a598c9d03a634fc34581252a760354757d2ad00853aa604d836d070600dc50c824d0bfa19442838b5d1d360b7436d8e2a9d37499c5ff403786da0e0c154809b0bfa068429b80370a0e2d747a68a19049a2ffc36d8eb10f86174c87e4a198bfa0b7c1708a190b211e363c690e69c7b15c4aa7439f80220e7ca96938c8f1b41d4351c27d1d5d00de2fe80370d460db404d8383006e2b1c126824f048214dc29985fd0f1a141c5ae8bff061e0c6436d92f72a1a54c25ffc2dd15bf30ac153478d9d361e346944ac78bfa0b7c170859514330c5c2b882a68d4715bc2c741ef824a0c4201bc6a307960dcc29b853306da0e0c04d85fd0cae00dc01987ab2a060c3c36d85070a7e2d7497b81ef023638f48a64a17a0c23aa476f403786da1a8c29b853307060aa404d85fd03420f9c01b824f05c20c3c5ae85071a521fcc3b38a0b0a7e0eb41d481df18063d82505d1bf1a511a8e29b853306da0e0c04d85fd1d3634a43f491ef141600cc3d5824125de1a8c5634a0b870617f41f3801d049e1eae16f82e1062e0a9a340c12d042a13dc2b181cd0512131a223d2c522c10db62238ecb0d020f6c2fe92e700be15b41b6953d04a208b426b94a5285d1a06aa284468bd30e349b692ee888f19442fe809b2a7a0db426b9551142e17a4223943d27ae1eac3408a0a942f111c1b694d7294e50f43d58a19071a4a6a340c4a11ae206e42954447aaa22ffc8e685fd2a7a0db426b9551142e1a04aab8adf091654141c691f310221d9c1d4830f0c3e111c30a42bb85220aea340d51310f21a022f4d4b30bd2190c41a4a17942e17eca7c906ea407172458f4bffaaa20db4a5894ad0bea41bc539d44909ba13a450ac5c916d92846a5584dd09d22c5a303c07f02e517a63218981098e53340af833886db17f430392e71d960db490191cd0c0e15b476585fd25ce480c1ed805f04a208b41b6942f0cde1954120848b288e180c113943d142217a43618a728bd32d6c56a8b47052217a2508d1bb1429181e1b68607269a50f43d591cd1415) (q (ReplayFast.packedGroup 6 0x3aa296fc6510ca6173c5c849dd8ca6277408f8b8e9053194c482811f105137b62678deca57719bc1b752b9849252123d2c6670f494a4e4a593130c3d49fe9ba8452a46b42047e4833d21cd45760848824a2a70e248ae83a9051e4f1a62fc6530706317a6b0cd611ebd41ce3008590a097097c8a94f9ba0963e6c740504ba0e609e413a904aa0e740f413f90729c930194033806b1c913a4e14082731d2548ce34d869d03a532f61168cbca453194c34585310d41473e32d91c0a39313dc26651978d361a7c16e4adf809a2b7a89fd52f0772010a7eec05d09891e1e8da84990f0d0dee1cb832506f53c3689f8fdd1e1945ce29c84caa2971a6434b81d0a27f06a47864f098352068c784513ba1be167c83a513995a20e5c540509b860a0a9a485c66704be242a84cc475081d41168229055218a09cc8405045a08a0a0413b9068a08b411413d90349f7f3efc932505f81f2158a81cc4f5238d3f867929099226e168c8a54f259e4a42442cd909a9e4b167c2ce91389e233c440d381a31e493c4678881a91fc13db67b68ef89e433c84776502f823e2262815d4ad10c53e3e5608f81803e01fa7bdcefd1ef606947c74f779eea06947c44f6d9f1606947bb4f219eda06947c04f0d9e42068c7864fdd834e3f72502c249048a281280bc3971e4508ce0288232a00348cc06c4fe384f23cfa7e8c03d00f13f1e137826b06aa08da7dec0390131397e0818138840b07741024e5b9cb6107420d8e5e9cb7396c20f90089f67504c2954fa7899e13ba7d0c42b26893e5e1da846d07f93da601c80789ec30c941be4d0983e6065a66cc05104aa0944523c6010b1d269611a830104d125de5ef8ba909ce2fb223dc47b077e09624b5c0fb12bb10cc03f47338772519a307c7330c1d252e184826e925b45cc310942492530c247f146bf896a1afc719491f80be50bc47cc26504a1237e2708cd891ab126426e913f0965231e32385270a560f1ca3348bba0021aa218ac68b0629143e8e4850e915b137491a43438cc60d0a44dc5a30b3a43ca444c5f717dd21de0f3819690b70ecc0258014888f00ec08081a301c606242238078907b03d403681f90d71205e047830101b11f5623683b507f51ebe2158bd8821f043c41241238076048a3a4c43d01ea16862ab90ca872b4c0c3af43518a6249fa18ac5331011089697f81ff8f22245a08ec3dd0c0249ca068c0e3033e00ec97a406380c6034447784d714150346984806311de07fc33084d725a6237c1c688ba80c7047406880cd0a8e01cc038806f00c6195c18a8d290fce45a41a892f1227642747e88f6925260bcc2688fa101fe079409b8225148d0d460318315023a03440668547002201cc038806f227642747e88fa7044e49747d0847104c203fc0f28775235604e218ac06311de004408e807300de01b42708e5111d605cc0fe843f07ba0d44494406391de0474037806d00c60c5426c81ff123e4e3c0b98d7103fa252c2a887af0f421d241ca9439107a060c45d439587ba25ac1a8c5f723a10c56082831480c7047406880cd0a8e04140318315a38e24da031c8ef00e601c4037806d00c619840ff885b227642747e88f69102e00ec26880ff02e607f41a8891f1ae2252c2a787af0f5a1e848b4822522b61d2497883b5134a0c521a8c4d10cc2153c3d787ad260245a411291b525e20ec44d28c7c823b0344066854700e2008c00b8025023a04cc0d0835110b607fc4ae909d002209e413a90d920be094415482cd0f863d821a8c11d0236241447781ff20724d8c49b411d91de07fc08e893706a2226c1c688c686a347cc407879d025a20a446382010aa1047606880cd0a8e047406880cd0a8e0e540968350872b01cc03783951f8d0d460ff80d1019a151c477815f25be0d448174395a1f6133c878411d90b61984477811b00e2138484e8275273904160ff810511de047427088c7072a465c4778105023a138426b806f00da20a40b982011a12046c9b0892d0cde21da1cac105023a18f4101c4d71a1e394208ec1050c7a23bc101811d25bd0e4e8e792fe84070414101919706a324dc06880cd00e601bc2a38fb3099e40aa101c1050c7a047608e893682433efc172411d89ae343c4ae4105a6524aec0ff88ef0caa04149a6891f09324ae42694105a5761f540ff938f09f64ca40ff92bb25ee03440668547020a0484337897707f20cdc038806f1f7a1f5440b88ef00da247c1a8838707260e541b2816d02ce405c7cb8203023a1ada1a8c8f911aa42240fe811b06a205c2090c0cf019a01c444483a31159041699481ff25764bdc4778655269a247c082888907224b4a082c499102e195403183370cde25dc1fb85a30b421a94982880b101e4c043ef879d122e0414191854f024248a29a6d2bb03fe4e3c27d87d581a203342a381ff0faa23ba994d2bb261307fc49b52f783fe237a95dc8ef0caa515a24fc0ff093e1352687c5391a1d4a4e038806f213a0cf47e8528194ae3372913c11f2425473629c812d2819041608280ff0965342600888eb00e601b426b8e51087e004447583cb07ba34244945153864a0d02824c603044d3e862d19048840b038c10292bb00f11f56039807100de42747e8913b0faa195435486a5067a168c444866f12ed393627d907c92af0f7464c4003800604e24a9d37d29aa46e24a7c3210d69) (ReplayFast.packedGroup 6 0x23c046877110922054445897f11c6462445f886f0712395c74b8e271d763a8c7238293052a038423683b503c2040c359923708921bf404a8188909302bc06580c9109218542fe861e90d303240658615005609c44348ed4909303242fe884890df023c0468e991f463962434c59f1c9521262b6866b0b764c7497347718ee22124434838d019603240638021017a006403f90010a0a3a548e3919513ba42ec335816902c64484442486990d2212405e808b011e21bc16b824108960c7c19791d50e6a19ac3a094bf116121be2fe896e9093223c46e886f064a21fc70c884892df02f400c802b00fe14141288d7e90ff21bc19280bd0116023c16b824108960cbc8ea87350caa19ac3a083972096235a3b8c8e3111622fc1c48021018e032c05e80c92002161c4bd83732275161e9008eca815f1dc4738887f12de17144bd888b019603240638021017a024404590010b7a180c4bf85f10ad20e9447191891d9a53649be8163101602bc83a8f490f7609dc22e85869db318fc97e4ecd9116198c06480c7011602341d29189117e238c10181fd039a3c14420487f819603240638021017a00a400c807f2002475428281490cd646541d1816302d221fc2e28885811602340e688371162405c442487f811602340e6887f10623c144554ec99dd615f477b4e95a38e39ee048808d0c7a48c473cc52f0a5539c63b88e710cda02f400c807f0a0a4792738c97f12de022c04788bf11c60e347c38e7105ae218c1898247052240fa738c8e3061e25fc2f8917e8ee31dc406480c71ce222c41d088d7071a032400c802b04d6095474482771cf139c63b88e7b0b3e171406480c7005622ac1d088d1071a09ac7444e3b9c7639c2746c0c901961852725c0c9019618547254e5586f2223c1c888689c970324015827101223a340478ec91d2a166c4ba4887819200ac13880c7074a392c44389751172167c1cb8e889c974624064802b04e2032c04786151c963954764859f110a0e5c4584ec99d06178474a4e559d2e17847614e4b819200ac13880911d76392c7468f25067a22123b8c0c9018e1dc472a866f0749395672a90bb0ee2032406383a523d202444a6897f08923b6272ac771070e02440468fad1caa3b24296923b0c7a191c2dd8ecd0d0624e44b0892125162102764c7711d8a3956048808d0a5e14ac31e86470b763b34246868312de17444814e4f834a081a3b8ce7b1caa523c8c48ec90ee2393a764c0cb018e151c74ec66b1cdb155c8e34771a4723dbc0f2859900d602440458081011e023476c8e2f1cba3a74236837905de3b243b89283247e4a146e680df034e39b40af8e429d93024476c83b508da00b400c83fd0826105c1f48ec89edf3afc0488ebb0116389c335802d00323b1427f903907d6117475b4ec5819639ce06385469cab25bc00c808f0056023445f8255049239e472a83791ce539ee7b78e7b1d8a25fa85dc0cb018e15227d1c3791d713b3606480c724413b160488ecd12de3e8c24690bb12060f3c7624e7b8cd61a0c1b880c9005609a474580191cf542ee016801907da11247d6894c9f47032c0638fa29dab3b542ce8e8a9edf032400c802b04d63a2c73dc27704aa39ea4eec0cb01921b7c30a4937811e3a640488ecd1daa17844bf935b12e920a69a993208d5f17c47b744698c020f8c85d40ed85be03b49224203871a526c172413b845a449a07bc13b25be03dc6de413ba60a193c31a8829040624da07bc46902760c3c0fe92df0c9e194c07b8b97277e2c941d6875f0ec247bc987927881ef11a409d830f03fa4b7c328864f095e03dc2738bc5167a09241d6875f0f76083694f86290b0903de9828469027603dca1391a713ba249c10684890d5d04ee2348169278e469c96f864f186233546d2803b01fe039409d5427a60a4d32a12c6970d32339c07b943f0d5d04ee03c86c524b604ec19b83728d5f18bc31b864f19124d1c35753c7a60a193c32993c6a7af4d1c2db53c788262d729a6c64f0ca62d72984c24917594c162348215269a4c14274811f091a270a982c469042a4d3496f86510ca64f1a938c65d254e4f7a924c3731b79469e23492df02aa36f2526c249048a2932234d3d725be11a49a69309177f0924a124469a7ae12bc96f86510c9e11a42738bc5049217dc8d3446982364f5c25792df0ca2193c2349249049249c2234c6990d2e075c0498bbf0ca2193c2349271978a13a498244698bee11a49388588977f19443278bb9177e50962fb892ca82718a419753d7a5be19443278653172e4f1e5c893bf278d1f1e36087c6a78f24b42f88b94a77f19443298249172108be328805104aa08bc12986990d2a1c9c36d82dca7771944329824917411d563aa87d493a7194432789d313ed4db62b38fdaa613194498453618c9e194c5b3811f139546662f89198a69b193c3298b97023e2792728c64f0ca6036472889368fd7014c3f55329a6f603640f9914a93db193c3298a9d1586139c2468ab693a7194432989d309ce27b2984c11f13bd4b7e3278653261212bc96f5309a606046c328864f26122f1408f85c50ba227945e48b710c9e24dc34a89390c6618bc2449329041a4bd49bd951f0c3d4ca6328864f178a17dc34b869928814c2632884e909ce173c5dc9305891a2daa981c64f0ca64b7e96f8b96a5ef10cc39352f58c26))) (q (ReplayFast.packedGroup 6 0x17ec15e482b88ee51ec2a348158cc251b225bc37106c90e56079837580a601fa010c021072a20ac2e98375117222544588ecb07ba17cc40a8dee86eb00842e9882b072a0dd441885f30116023446e88ff12ea517c765824107960f74190904325de24741c681830e7a126c39c883b0f1e546c25b4831872a20ac4188975106f21bca2f483186ea00842e987f90f3e20ac1ca94530e36202c960882d91ae230c8df88c49057172401045db871a225225ac42b0b1d0e5601085cf11a222ac00c802b04aa0dd4045808f071a0b1c42c887f05ae20c41878183072a0ea21bac3750bb620b425a882a902b226426e889e896b006401481332476032c063802d096a46bc2468546896b006401481330a660234048808b246614ac3238021096a163c41b88150c7a16d43018227004120de045808d03a60e0c0108673104e52c4246902b106e17342748912906f23d467688e8896b006401481330116023429980910a56191c24b9233023600b41e583ed1d62164412084b5091a209a25ac3350e7a1e3c25a89070cb64e7240ac58f102920ae1ba882d023600844158241066a1cf43c788a51f0e3b2c41b48a59212046c01683cb264a24f42468eb090570084415801900520dd44168133011a176c045923300424b9c41bc5c9128920b60108fad10563eb41ba811b129217cc41682411cd520b62fe8fad0042517c2cb894507ba20da2edc375023600842ed8215038604b4442916f26c624222edc375023600a400c81331f5a2294190891923950dd61ba85db11da20b43ac8fad03fa00844138dc71ba6249a416c0c7017a086c1c1882c91db0244046852f0ab614a2416c08b011a36ca413c82709ba139c4934827920e138448645db86ea008441385db105a085449e921112460e0c32d84e10eb233722edc82706ea008406380bd0342086c27b92f3092e248c452865b12920c842f9917719ba15a42ed893e904f0dd40108909104e20b408f80c7017a086c9b184e9091a23b2413c375004208548b7882710fe0904a2789198be62522413c02122de1d646f74375904e00841ba882b8b9e24fa1bac8271292008441583751246176e27184e111da13cc49e4375811602340e6882d06ea3c7c2ed888f09ee24f46d389229057022c04681cd105a25244158908906f171c4764827904e24aa415c11f126d209e4138021011602340e68fad105620dc08f9363126e137449a48378042172448c482b8042172441b48278042022c04681cd1f5a517c120895b12c6209c2f9882a92c73c7c1ba89370bb6047c8dd889892b700847d6883b123a4ee47c8895b09d2123447f482b9a0620aa495c08b011a073401089631f5a0084495811f182d24ae4b483751e3e3eb401085db1256305e2e7891292571c6c38e87130fd21e3c8e289dd27ce24aa4eec49909ba12ca4b7c11f239525a601085cf12d1259614880910116023c04680971e823c2c22481831171223e78b8f7a86eb0244045808d06ea223c7f281a91e29258e2e78830926f223c78f80cb0192022c04685e10bb63df438991c5066a0904a2f8614911f0244045808d06ea3de2445c3dd12c624ca279c53509e63532443c8a5089222e243fc08b011e305a40ac965004117967df8860804320540108fad129a25fc2f98449127245e48ad450d889217cc2f2850c852b00b401484aa804320544bf8021052a248443f84991271221606580c701220234aa3487f92c224841f885f312721364330947f09a5205601080cb005a205412c484984fa0a147c94815819600b401091af0dfb19ac8ea4587811600a400c808d0266057c0e94331871a4e6a14ac021005a123456040958c7e19242da408186420cc2010c08100420252143d20b1ed5085e78d8fd7034e3dfa010d1eb004242ec73d80cb018e39b42a340218042031c06580bd0192400413e80c9018e0e8c047808d20ce422472a8fee815f09f414282832065025645f808105060a145b488e2810303240158081050e085c13591eb12f622fc04a8815208a09049e2897e812b02bc0408287042e47ac4bd85fd117e25fc01580c904d6023c14a809505223a4c43185f310fe1bf210bc08123d622fc424830f050e238c064858712f600ac135808d110a41e47fc827706f2085a442c59b0b3e186c8414849850e02bc05e80c9063625ec2e5890312fe17f4015826b0052006440a85f310fe21240b39243026521fe045808f07060b7c437c24123752126143897b018e02f4420884910d3123410d48498116023470e8e7505252056045808d02d2058c0e688410526167c8c38f2103461dc60d38f1c8b0f0a1c4bd802b019209ac045808f011a0a542c3816902c63c7c0e688408b0f41942cf90a8850f02bca2f8241010215b404d8587061e096ca4782870e2e47bc97788be8b0f161c337808b011e17f4a2f82411ece0b741c191e90dfb032406383a1011622fc471884106420e348218e27034a1ce2040c0af0102032c06480c7004202f480092c30b7a19ac301888b12fe22fc76683250be6526214ace990b3e3a0a040c0af01020a5406580c9110e18544348936852b552430080bd003200ac03f82950a0a47546bf863b0d67480466c429586e60324063839b005609c444588e3117e25ec1c4913a85273c4c7b640959d4a167c74240818102032406383a4810302bc048808b0102) (q (ReplayFast.packedGroup 6 0x4d842e792ce8f9b016432886530f991f76166808b01560c5c3ee8071196e3542055c3170156038c06e8d0723ba310a493c05f07d9246602e81328f9b0ee41f640ab862e02ac3e68d071a3647741608c4311ea4ed422e8d208f9b02ac474861b0c6618bc18b82a90f9a16dc2da807108ea142c48c8431124e35148ee822d195e316c02d87c303523252493c1d900ca00fc49382c3059a34d46ac82f1275a352c96e8078924f01d4493822d0e6e32bc02d94e6924f01c41548c470f86069466f81851aa1246623a8651235e1b74019801f04aa35146a589190586117462349199ab219443298d35275a352c2f08b8307a62d923e6c8e90c360194328864f062e1f340388f2904d63ec46aa8d590066087469a8919081a351c2cd89269233186c6ac82f1010e0aa424493b50a16352c0ec85e108de4b423e6c0ab11d2186c18b87dd23ba0b0447a8919081a25a46f288ff1c2e35e46c88df1066e0ec423887c50b461f324b4c6510c9e1cc4493cb890b9e2e0248cc0ab0fba0b0418b91dd11ea122422989191bca31ac22e8e00923309f46b48c4b08ba35ba055c61b0ca218cc3178653062e0f9421585b5015609ac9a787dd9aaa09f469840ab8ca2194c00e80aa8a17194434c83190bfe33c49cb808b1f890056328864f0632006c00680151232041c084892706e6057c09283370a1632d466f8d070e22038c8d586cb11d23da49228c468a171944329850b002a249c48c812502be006c18c895b0fba0a0c6f2495b81c603749228c428fbb193c4938373066e24640848107002a256c3ee4963850633524adc28312b51f76327892706e60cdc48c81670212041c00a8cfb11d2333c3ee8fd092b7108c7e886c524b6251666a87111a01249e48c8107002a0c644a28023005233c44ad8075124e05e24adc1251293122c10d49459232041c328800d1a7a00540178317128a07e46dc49458c5e18dc1b48269125709d46b14919802a01d4328800d01fa18dc3278635123207640a0811903ce05c41b98337125631fc65a8d07007604dc071893fa3561b2c49ec8e900f124ae48c86370c6a050408c864f002a01d40f3817106e60cdc0f980fd11d224ac3628fd101c624de1418d2a9257076492d813719a1246648c8023005233c4493c64f0ca6122424585069233246400a8651001a353c1418e0a9247079413a8dcf069a35ca48ec64f1b59246626b801500ea008c0148319062e245406c86370c6a050408c81e702e5245632786530912122c5ae48f38baa03da42dccb5099e351a2eac6510c9e17549dd84dd04922f8a2eac6510c9e194c26c84e126110fae3288d3d1b8236dc6608db11ac6133c2d182491781005618c83eb062e005210fc4cf19a108260b18118809733246f58c971bda03da00ac01b00fe19440068023005200bc319862f0ca6186c2198209091a122421e85b501b209ac0ec8141002a37946a282771ad1005631786330b6a194400680fd0c9e194c00a8d55196a353c6a38731099e25dc1e99302802b18cc31785b50096175447f8e1719aa37c46bc833700ce04dc1d8821f0b4646ac0d680148bab15f42ea87318e6216742cf8df48e6335f42cd8d6a8bab1944327865312ee09dc6b943eb8036194400680fd006200bc3298317180a241c19b814317f2186c4748c31122a30040ee81370de61cc41f5848d07da30742be85d504d609dc60445d598621944319862f0ca616642da85d5086230a49ec93ab277d0fae07e801b120e050c5fc8337062e23a448a8c0103ba04dc8d58c310c36019c328800d180a00c4319862f0c9e194c1f58c1d0afa2e1447982430b92216c5c08c250dba16d248ac023005232dc616491389ba2daa483c64f06e63052476c62f0c6e05141b748e991da23a448384130c6618bc31b86990bfe186c2da89131bca376c20d841f1bbe30740b7872702b224341b5491388262312486cfb11e520b7a483c64f06e623fc6d88daf083e480460a48e991d223b42098907268a3072483c907084e23b420983190ca2194c1f282d51bbe155c6f0490791da104c328865307ca3792476c2a9120e01d40328423083210947058df111fe0cdc486815b02ce05b44768ca51a5603fc0cf86cf235631ac16182cd1b2235549d680870442216c700490d920e10946de490988ea05148d7802d0f69241e20986330c5e18dc34c85ff120e30c447f861b045e1c9c47485b505be37c47d884151c1605bc0ac836a920f193c20b890706e636c44748c14920f108420b84130c6618bc31b86990bfe241c6108deb0c3605bc117872702b216d41b58fb105bd241e20988e90c36241c5f986dd08ba3092483cc350ca2193c16182cd181a30142be93ad184a17842e98bee91ff193c92448f58066007c68248ed97f2109466a48e988260c647c748d7803e2b02468c16f1b792316328865307c9230e4589055210209d475a48b1916209f413b8e76916340d41418e86915708442b148a5914a22ac712827b1c4522ae13e82851e6922967a38fe31c61227ea6594ec8a3707cc28d922c9027204c48a8e6e91330dbc118c23104a5225607790ca90932124805827d1cc1212614182771cc520c61c6839114d515162a2888501b11e563ca88311c8a09e47cc4831909209ec71c40af9f3620c40578e3a90b315f45b0483b87223a82418cf9b05020a0c13b8e84857b) (ReplayFast.packedGroup 6 0x1c9c24688f310b5087e375801f12d5012e3288408807b00e4154803d1812012c6b98d6302c6055c6418cb901ee1b3c2678c4b25ee35aa025c16f1ac500f601c803d0096079c0ad8c1483cf01bc01c8907028a142c48a8c28809700f40a68157191e07f401e814d02b202740ab8039062e012c6db409d80de1a5c2b1848b03ee142a025c1fd0d2e1a6418782a911e634f48ee82c103ae31546c180df0352267c02087e513a61b4c963928d0b8a324c974403d855200f40f3804b013a05bc66086cf02ca05bc647409d82de3152025c1e7007a0aa4025809c827b0774267813c813b18bc31b891d0156058c1b5404b91d2079c30d862f013a01b431b8319062e245428580c708160fac1b7883d0096087c07b8ca087d718bc31985bb11fe0fac4b4440b8c5e18cc2dd863702c6013c1b5807f11fe0fae39889ec83cf027401e80390c5e18dc154890717f230845f9836b03ba1b3c5fb81671852133c09e86f50ef2186c4748cb31869027601e80390d2e18bc31b86990c9e194c154809d06e60dbc0f38bf917e61b3c5fb858700e6304c61641e78c5e18cc18c861b08ea10cc2db807f003e102a055cc65199e1b3c64f409d807218bc31b831905520dac4838c5519821b3c647804f12b900f601e82cd007202ac97b809c81574bdc602403d8c3618bc31985bb0c6e0b34161823f007202ac393803d087a0faa055cc05013b09dc618403d8116005434b86330d3218d418c806d009a1c9c0b19201006a12241e4850b248a53bc9564039813a038c0f3864f06e600f41a7834d066e02ac01c801511d23f44362925b04ea194c65c819f0e22320c67181b712ed02760f3864f06e600f41a6809d007209d4685403d813a00e449b81e70e3e056c01e8963007100f601c81e70e3e059c01e8283194900f607180390c9e079c1b98337007a24fc0cf471f81560b0c01c871f0506364238fc0ab00ea193c0f3809d00720dcc3ee886902e6194c00a8977036e0cdc154822111da038c38f48ed9a2e32c42ec8cda8e3f193c0f3803906e61f74434871f0506375238fc039044202ac03a864f03ce02740b98653002a25dc0db8373066e0aa438f8ccf19f617662ec87108e3f00e411080ab00ea02740b98653002a25dc0db803d055223b465687890e3e4ac449e48ed83be02ac03a864f03ce02740b98653002a25dc0db81a106e60cdc01c88ed19ee1c2c141926b128923b60ef80390c9e079c1b98337007a152c2ea893f027921a60a7835310d11f7604e864f03ce0dcc01c8075023605cca73806f06a6142c48a82751ae5027632781e706e602ac045862f0c6e0c6418b8155013a0844915836f09164d1a04ec1e70c9e05540b6815f06e60cdc05582c300720c64154809d193e321c63985d504421f740d081b318ee308c1bc8c91069a21a613a8c828fbb339c75381d903d631dc09e8c910bb31bb49488788813b079c327815502da0dcc19b80ab058600e401e806506320aa44798d8d199e021c11080ff124604dc37692910d5a02746738ea703d633ec3c48dce813b0ebc3288653013a0fb46ef83b1076637ac9d68df883cf00e41418dbc815723a42ff86990072090416f80150ca60c6418b82a90156079c2ec8133002e01743ee87c310d211741418e011a5611cc0d293971a0207cc70848699a36069467981851bc11f761418c6a8bb300f434b86990c9e06840e987c31886038c03c86c50d96496c386938718ae077c1038c550a960dcc0b3814f066e319461e85d50279079e047816102be052c2ec81eb03ce068410a87c318ca175448a8e5083cf194c099801703cd1766317863706d2269449541e783d625246dd40ab91d2019400a82a9015630e430d80dd0f863da465481a10d8a079c63d85d91941079e0d081a518ee37cc64881df05ee332c64d8825194102ae47485ff0d3200e412082df00ea1a5c3278319055202ac1b9833703ce075c3ee814529ce21a44ba8d2b18d61b3c66a48698d2e1a640eb87dd066e186c4748039007a090403a86330c5e0c642ff8437086201844ad85b500f2243436288ed24b607c414189448fbb186c2ff86990072090416f808f0c6618bc18b87b50b6a243414182751af1079e32783730c36023c319862f0d320c5c2ff816d02aa079c3da85b5121a1f744b48cd51c1637c4427c4cf01ed1f763288653091a1224a57942483cf07ac97d88ec815731546de87c3034206a40d389751a2633ac0f3886880731f7460b82c111ea194432989270ca2305c7c387dd01560c5c474803912e2186c637847118ce213c65b497191d200e400a80ab182e1f7416088f505521f0c0d08c970c3617646fe846f08ba379a01cc7dd182e0b0447a80ab007225c49da8c6092e3186c63782c10c6631ac62786511f0e18bc18b85e118b61ed462e85b50b363ca44b889690912142a62dc1ed18cd00e606e87dd182e0b0447a86511f0e019418b8039189e316c30d8087007e31ac63793b505e231841d980790d8a1dbc3b48d9903b21ed462e40398fba305c16088f50156005418c82a9192e00e422e87c3034217646f040398072020c03286531b12186c7008e0505e201e43e186c503421da47f381d91936086c2468974992f1a5c31a8c9703421f0a64bc45328ce115c06a81970a4d305e3ee80ab0552311c47487c3034217646a8497780aa04ca4bac6510ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ae5ba80f51f01098613b827b1dd61b6c778413da43e4a32003c0071dda03042558e1b08123ba478082771de63bac0b7844b02ae3bf421985871dca3be43ba91ab000e3bb409e88f504c11ab61d78e1a8b0f3c042558e1b000e3bb4209843d086610e477e8ef91dee167c1ff84cf1dfe07dc77244ab9e02001c205c27d1dd9098619e8ef48273039c0728ee90812386a09ac40b1de9001e09a8ee5075e001a09ac139026a001a09cc0d304d20074060800700fe10cc0698269045a3bac09c8f010502247209ccef901a609a400e80c1000e01fc209826f0b32076478184711de605bc77e84cf04c21dd48d5813912461b9a09ac58704ca04d478084ab1de20a04775805104aa15b4359458788123ba406080d31c0e09ac1378eeb066e3c041408ef31de205bc18d8efd0d5a3be4267813d0dea1de42c3861b08e23c0a003cf011dfe07dc0f68ee5000e3ba22d8c4310db9001e70d80e303b2034c06680c7187630e448a8f0312560a0c7758ef3045a4c7479485b106aa0d2419b85990b563be4326841f1dfe07cc77386e70e223e3437a91ab1dee1de436586d300f212a400383fd08da36d2495ce1b050a3bc248ace1b01c62454773892383e63bfa2d8c0d30b62381a48ec61b1de1245648e8e1b12563be42388915124524ae70d892b122b08b448a492b8206247470d892308de3bec48a83bf03b203540698e1b263a0cdc7c68ef7085646ba491c103010a076406987ca923b386c17882eb1dde3bc4933891585063baa484c4811dfd241e244934691eb07e477f47e583f21f92439c0fb1de1164e0fa814889573b9420480f305f609ac255807f0b2610f40ba459381e601fc20984091dd23c0419b816f1dfa48044b5861b1dee3be478183b1027a46b46cc44ab9de60d3478080531dee05bc77e84211dea01442c98ec900f62c741c68adc860301c41ae864d077a044c8b084aa841710cc7c0918280d30c04777808705f63bc403382e30ed21c1c06b80d31dfe151c2a5855b1dd20e9c105400b83ca019c19e8009250a4af4963800f00d10026004800b10e523ce17182fb05fa3bb477a8223067a01a4912929c91db07740ef8ee506be3bd2474c8e901ea386a474c2831e01235e1428f0090d33bcc9258eea90b701b407980d8909f077c1748768907b021c17792848fcb11e471b47dd98b21baa3e6c27d1e011c9613c8ef08e3f0efc37546d3877a368a356c235045a0b5c00e896a8bb33bac1408ef08b0f4abc9008ef688ff0c1423f845300660a9a286c3531de5142e9f7807e88b30bc4392440b869a3bca204c1691de50fb613d8f0087d711c49438f02875f055c77942df9a924b8a166cf2b12f250ca160cf0d1ee10a6690c8b54847308e453f8397159d08e61c8838d14d9087e89c8391071a29ba0f3c9ff14020e5c504419f833e0e34418839129c1067ea6d84e702b329f41cb8acc81572cc408f89be813b14cca95403d893a143201cc0330472553c1f640158072005401e8c010156057c0b6815517ee30a45fc80f7099e30846168073013902ae01c8c15007b005432780ab06e6344c01e816b123900f632780ab06e600546898153198200f4647806d01ee133c6d88db9013b07b404e40ab807a01b400a862f0c6e02ac0b4816f02ae31ec6928cb1058203dc267836f1a3a349c0fc809c8157005468980ab02d636da055c03d191e0054689806d01ee054c00a8d130c5e18dc6608369099e07ac6d88db9013b1204285404b9a9e32d46a3884f18fd00f600a816302ba344a00ac0390632005419b8907007a013c0a6807f02ca2474327837319821944319862f0c3610cc47f8dc11b6216d422c403d8072005419b89070c9e0dcc0fe86970d320aa4647803d03ae31544cf86d32506186c90088e911fe37046d78975086636c4023c3b11b3100f63278015066e0dcc6478039120e0b343938d3d091a23cc21e891c802b005401e80390c6618bc18b861b008e012c2da826f02b20d4c60a404b8862087c4848906808f23a400a803d00e200e4317863706320c5c02384750862142c063804b013a25ac4838c3106d2059c5fb8975265230b2025c0390096027621888d6809725ac483834d1829011e30d8015007a01c401c86330c5e18dc34c8319062e17fc2da8f29121a3ec4135826f0116007410e804706d2304c025848d00fe30b2023c16f02ce2fe46108e49180a30345fb8047010e03fc0cf86ed0d5a0ec41da8c1d0f9a3092025c34d23e210f460a4015807a01c40fe80150c6618bc31b8653062e02ac0f3861b013a05d40278133009625ac43f85b504de0da46098db8813b186c03886330c5e0c5c04e8299269a1224219850b0b6a051413742998c3601c400a8633062e247470581450042142c3da848906c634620f3c1fd03ce05e2055c03d03fa00e400a86510c9e0dcc1a9834d01562fe40b98c19197a301414c865305520b0c4bb8c0d036e08842ec8bfc85331a642ff92fb05bd02ae01e86330c5e1a642ff80ab0c360a64486821f0b690a660b19201192a329464f864f0ca20b343938c7f091a17542be930327b22f12055c1630c9e00f41b9834d06a60aa41608ccf0156373c03380ff033e0b0c16686ed1b1a353c948808704420bbc14c80470d5a0ebc30d93b51c1e17846fc42c18c9e0dcc1a986330c5e1a642ff80f70c36087c2da8f29121a) (ReplayFast.packedGroup 6 0x4bba138c29106f5098626e93b0846f14e4263843722e5082e0fc85468337192431d8366831b0c2c6f440b981ce066a003c007017221ca0c2c22d0da504f627084e71649036e20986dc800f001c05cc0db06d9001e77880071e01002e2f08458800f008400580071dda04f423a8ef90b362452003c00b0042001c2ce859f1e063be417f82da8017036c70d800b00e2102a005c02101b6386c0058007187630e413e82831dda3bac77993470e6e08b41aa846b069202e43698ef708ea232c77c4139846e09aa06dc0f51e02061409c8f03004201b400380db1de20bfc47a80d8830b04e47818f01004201b4003830901ea036448a81399e0204e42cc859b1df204fe07a820a827304fc77c84711e02480477b841707620ff43bb921f030a04e4776818d01ea0084036800707da3bc41d78ee5067a3bd417e848901b1063607a8f0100da001c946827b1dde3bc42449396827306340d68185027e3be42388f0124023bdc20b83b107fa1de407a806b0042102477480071f623bbc178826111da0cfc09c89071de109867809313261617620c6c13f1df211c478092011dee105c1d883fd250601ac301802108123ba4036800b000e16f40c68051045a00d42b985b506c619bc7728737134a48340ee8ef11dde3bd409c883c831b180c09f818d0b79066e1759284831b3c040c280f50042001c48385d8830b098477f413f9dfe10cc255413d800e04d607d93468173008409c8ef1000e01d405c8eff114211dc03885b31dd902e670d81391de20bec2054069883e3662011c0fb0dcd002e01886ff1df202e4773800b08d611b40c68efe80173bfc00580b91dce008c03481851de101a603480db87da3bb2005c0db00d23bb437f8ef905423b9409a813d03363c0c2d1800b089e3bd209ec0d701b601a47768eff0dfe3be41508ee501fa02b409c8ef10f120bfc17c813f1e063bbc37985a30279066e06d80691dda0a84772813501fa0c2c1828ef51dde079419e8caa81b701a47768eff0dfe3be41508ee5000e133c77e819b0272036c77880d70aae1e2417f82f90a823c0c77785a3251a4b6c1f5419b8dfe3be41508ee5099e3bf477f8023005209c40ee8ee9196e035c0cd427180d23bb41d28ef504e2113e17e86ac84e309c419b83a50f9a3bd21d2c2a11dca01a4776833d04e30a84772813501fa0e9435b418d84e23bea034c18d05f63bc409c82a11dca0c1c77a81e500d10fae05c8ee70dfe3be42848521089e3bea1d2ceff01723b9c01880891df60e6623e82718a424d9a0c6ceff01b602e477386ff1df20a84772813501fa008c014802f000e32dc23b8ee901b2077407a8e1b031a133c77e85570a82148477d80890f95063677f80b91dce1bfc77c82a11dca04d407e8da90002022420c8efb1dee148422840db804600a400380db0d7102e60c6850d04e20a840be8b7f0dfe3be405c846d1df60fac2dd40b987323bd40c68ef10172001c2d68337074916b604282711dda0a8477281e1031a3bc409c86ff1df204d407e92bd1de6133c13c8efd02de386a1ccc18d1de209c477682a11dca0cf41cc418d831a3c0c0118029000e0bfc2d680fb01b116b60c689148a1b063478188f5000e06347818ef1017200a401186d501b10e6605c813904e23bb439280230052001c23580d901ea16b205cc139031a3c0c1388eed05423b940f086ff1df203f401880d706160c1477a8eef067a0de405c885b0e4906361388eed0d5a0e6406b86ff1df209c477685a305423b940f080fd000e0be417e8eef1dea23cc1bc833d099e1f1477f8efd0e1e48fc487818c87330e641508ee504e23bb4391833d1dea14343e6c00707451c8e37f87cd1df1143637f8ef908e20a8477281e1010a04d407e83370d6e0e660118029000e1432138c02f0e4609c409c8ed71de109c60be872304e200bc1cc872484e31bfc77c82a1004600a4017800708d611c47818eff061209c406c832b023212a414b47cd88e21c961508ee5010a078407e81350d6d1c8e15086ff02fa1c8c18485ab0062006c0118029005e001c61d8c391dfe12142a484a92a4a09a2391cb7f012a16d432381188dff1c8c776802905423b9437f833d1dea1f3470d8725000e21a43da8ef090d31f342d6472585fa1c92391c7cd1c361bfc19b802f0dee1c8a3e6c0310dd51e261508ee5004600a40038c1301f63bd49a3833d1dd91bfe4848031235e10cc70d86ff0e47235c77846ff85423b9407e86ff05fe0bec17e82f91e063bb477a8eef1e021674946921f0de631f237fc029000e1ed21ccc33704d902e637f80b90e46088c19e878906260e62356c3ed1de10a8615087cd1de20bec3568eec8f9b0ebc1b6c8d71c350a86014836d054221a477646ad8f9a1ab2434c5b31e01216e0c6846d0a124d9c77d45b3800e09ec13e8ef110b6386a2d6c2791c35143606d80d906db11dc77f42a18a1a0a8217ac5ad0b661932150c02f04d104d615082e3005e09a415082f51e060bdc09a42f591ea0a841718023005200bc00380d9054e3bbc1778ef511d221a2173c5ab06d90a861718023005200bc0038eed05ce0bb47788eef05ea33c415042f59dda0bd448acf0311eb121477f47118cde09942db46e785fe4b5a359c0e300f1161e178949c84c309847788f0101ea112c1408eea84c311dc07a80071e0200849a382611dd9)) (q (ReplayFast.packedGroup 6 0x1332672d1610995338e86484cf218d338626790d499b7443c2679118964f04bc264437986f22b521eac49d164d0126257804907a9336697d82dc99a31a2c3268ccf8952333a1b6c2150a6e0db2667c4a700693326900822d00a209542b68cd8987f191c61f410d821a367412a4cc187ea136c88644bd897a466a48ccfe71232165265ec3710cda491a02bc05704a932e61fa8292996b047c7354cb389520462658c08f265d32b65458ab707ea2a8a2c2c56704921612655cf830ced32a689990b50bc244aa636d04f04ee41da62bc0e301ba3c9a48ec60118ae2014934451b851249dc28d84c68f4707cc23e91fd00624da23c0c63f0c9216da3bdd49314b217d45f742a18706279415089d9135e1e044fb8c6d0f4627ec332849906421dec48e4c6d89b2136c4f8848d13951ece12092ee8f470e0c3c089f70ef61e8a3c0c5f70f011e8e1c189af0d3a21bc97347818706279415089d9093226bc1908ca90f650a861c1869f0f020a8426584a113d6279463689fc85430a843c0869f0f4613dc26247a3870612844f5811b135e279497f8735195a27f23c0c2a1091a0e0c15089af0642279465589eb093a1e0416589fd195a1cd471a89f728be27ec332856b0f451e061c189fd070626bc1508cab13d611444e583cb064227942f98449195a1cd43c08e35065e119c4fb824101260f6ca2f82d7081a27ec7d883f5212209cc8684cad8f3e3dca655c9bf13ca32848cf92fe8f6719848bb47a38f661e8c7b945858b8a1612654c3830ad227f2214c32b06210a862148383054227dc4d78321137e2794124832f19431cd48b486ac85430e0c4f889af13ca1a748be89cb09be0a8469b4429870627ec2148383135e0c848e5877b8be627f2214c383135e279434f811b19420e0c4f2811b1ae213ec4e5869f0942132c1e584d713fa17cc389877b0b9610a2650c66513e20c844f5849d1942272c49e89f70bee4902650c4df257d1c8e39183aa99370f447c24c97830630ea64acc3b1fbe242a649c5f7132d323e1db84c4990f139c8ce4c838cb2172433c4c7d8be6275a63dc28126a931de2e489c698e70dcc0ba4c6f87120c943a1875f0fd24c52635c0ef0f89319e62d817298cb022c16b4c6184d63ec417d82d698af315c2c74c5d8bee160a62dc031003e04ca62cc5cf0ba62c7262bcd1f049e165a62ac80528e1312e625870a95f719cc1b9437d83060df24c5c98b023e29924c6c98d15f5313e0d38004989749ac4b5498d871a2632621d1b3123126361cb898c987f04648b54c3da58231e49274c3b87123d8261ac69d18690b9610082e48273192409c4c39974217c45d24c3599e2187a612cb2d0c0a2cba611d393249d1f363e68d28982f4cf45a64081823e020260ac9ad023e2baa179c2f305de41921c9c39325811e460d182e486671e441994c0d86e6227a574c38d24b90206100808093532ba458089a927722c32600c1110b251e36324863f0c8a192c70a878c97fb15042954bf9893a134a5fbc39725e12fce1cb91da825f049c097803492e3076c4b8483d8a6220f20c6c5f727f103e607c818c888f076c22342bb8bea0aea567c5cf257129e613f8e9293a700bc4e9400583c60012533c2791bf525e6218897891d313ec47444098c6610221bdc37106f5142e079850a912b155444a412ba47a04aa504c0dd1ed1205e03888168f9f03e434587cf031a00848c28e1281df03bc65f4a018c8218e42da84330d16123429f89408d574b5435549ff8bfe1eaa4f6c5f719c9274e00d94028d0314dc340499f8bf233824bcc4750f1103ae0758cbe85ab10ac16a497580b6477a4b8c0df1c9d25ae0f08e5e92d30ab47de496383e236ea023c417008d257631e92f8881318ec32486410811256e098812922d525261e984e71ac125162e78baa927f1a14170493d89f6353249bc4970c8e518c258492b8402411a492c4fd238d248e2ff8c5e923b45dc6bb856528c524563a28340921f199c82547378c3e1cdc484cfa10b79241e33092d291eb46f471948f38cd64d6c96192e706124c72476c2010bc923a609788d787be1322439cedf029121a627b8d0e90b7046ca48483d90ba542c68847d38ca2299a0c6c47903191f369a182e48f97172c12f90968f8f48040b94115822a21da04bc09722e20afa3e2d09b05ad1e9604392d08f1315843e94777998e3f9a09cc36906d60c1c09c4725a0ca0de483a4723a3b20d02387c65d2671160e12485828dff0c943ef45838e2a1a343b6873f0b051bce2fc824b0f7647bc2c1d4130b051b9e7c18d288da7066c2db46b983ee151a356c38d25e11a1612982550bfe4d222ecc4990cb624922e0c1dd040d16ce324832b065249a464c45ad8b821964954437da3e6202c3a587a1292e0df22a0c197033a07cc292450d98b246ba255c1010245118e0e9805503a1116682587c70f49113e0848198881701543f6440998b210321fecc8514f10fce2fd8a4a813b14f404e436384920d8c19a43ed8bfe30fa1e3c3c708ad0fae1d283af875e40ec13e8e7e875f0a0c13b8e90874b418c770827521410dee282866d0d090db61c181d086c7485c2c24355a1ce42bc1bc8ffc867f0244038830927990cf6048847d1bc50c162f9844908c63dca0c2c07103090be608f83f309710bae15c8411065d0b6e1ee84c90c8e3262150d1ef27b6) (q (ReplayFast.packedGroup 6 0x2b02699c69d07064f4a4d4c6731351349e6f785f31a37174c57047cd8ce61f344d4c5cf1351340e01086950c3e04d4672c015272931ee9d4894498df17cc4a24c3d9fba131a4bac97509952de630884070b792dce27585cd281d2d8623a850c963307e406c453d8bf6025a247c52f0ac614f42474acfa70e0e8491581f902f2149c03d8cce958b31ec373491384ca026a259c12919c90cce24c811f066612ca425c14501b1208e12093f6902750ac514457990262b6a1c9c5f70d190df61c9883b109615e41be925d22ae2b144e288ed16f10df62bc865d107649744898acf13620df43548b191016208c8f79410959f135c5628535138a17940fe85630a360df45b9897389423eca489cadd0bee4a6a46fc4f70a6a158a425c84b10762b14460c91316c122ee34d861e909720ec92e446388c649322bcca8d159e298a1c9c83b11760e4c42588c1187a0c9432e88df12e6135c68784970af24c8a46fcb7911be2daa460c0630725212e41d839300c62b6c46f8ad8872722ec4258393159e230261ecb1b11be2c5a460cb61118225ca1c9c84b107622ec1c98ac58b9e4c8a1c9cb1d158a0e4c61e94872596046c0be82b306da28a2562c71b18dd212e45d8add15ae17dc4258dd0917720ec54688bb00c617dc5438d03151122ee54588df151115e645d8579290d29d668d89c0907720ec53a883b072e2b124cfce15054917ae4cf845d0bd52e165c285f715c61a34692c73f1c6923ae2fb88ea9a4317ec5144b818b922e0268fc7bb25d13476061919290d314e46b884c7094a53a2340c3cb1a250a265bd84e116d9018e29c868110d204b427b82151a26158c02c828900c5346e4e584dd138533ce32d9338802300446794ce580223392658c011196133ee0088cfa99a300446684ccf8022333a61fc011187d2c9e0088b2692eb00444ba4c35802230d2097c011025d2476008891c98ab004462a495b8022256a07cc01101f1258e00889628b6700442d9433d80220cf2678c01122d5335e0089250804700440114cb780225492644c0111a3d151600885449907004497a4c5f80223aa2609c01126f5302e0089506970700449344afb802249d253cc011272d25760088dba929300446444905802233c2480c01119ad23ee0088cb691ef004460548f58022304a450c0111141036600880d8891f00442474035802200d2478c01122c123be008916491d717cc5c148e78bf2092c65a418d831a3d7a469c2490ace0c7c9f59356918341045bc48718bf217c4516484b89ba2b62424cd530a49208e26b8d711421204e2708ad88b4f47842a945a58bee1c4a1c7c5f3234104166c392a4819f14c46ae40cda07213d431e92f2817f21248068e6f04ea4062038c81303522292037c60118bd01b6891908d0b3e444a031c1d110be0732012c38305b1005e2f9933880233474031801706e24e3c0128011049223c4122884b0c020904460807100de01b453c907325ce192431d88f706de172432c9420804b018c00b8371271e004401288f70b92320c32c87e90fde47bc3bf832f0c5203342d280bf0b4d033630288fa817f004447b80cd271d0096008866f258a23c49c685cf2745005e0828011071e240406780bf00e201b400b8025015e4054411824911e2342c559482380220414438838f120201c40368025015e0c3c4aa88c0804b0044438831f1182005c012824104aa4f7c469873511ee1f8e3a094be8d7f336c7e543638ace0d8a201d22312d50e8e2fb8948820b018c1b991d5091a04121c7cafb00c501ce2fb936c80c701cc03140cd8b46167c8924073891a03343f1811b00e64e3c037806d071e3cec0bc84d726c50e3e46080cd00e64e3c1c788ef0fc60044037806d02f204b426b882311d6080447a438f80de01b427b8178819b01bc0388d21019a07f4039938f0022230443883a322c61fcc3b3939f075a0904187838e819b07f4039938f0022033443889051a36135c27b9163237a23ba066c6bf079601c4037895d019a13dc41a40cd819a02fc20146bf918201cc47386bf00de01c4690c365070e07f400888c107561d7c9d488fa8d7f4e3c037806d0fc605e435f8f3b09ee130409688ef203e080441146bf89ae046c00888eb09321afa473c06f00da239c0bc801110e207f4037806d02ee241608d8073271e1974460807100da0c7c71693352681239e0088073271e135c47381fd120a13dc47788f511d52416039938f002221c432e84d70cf61fa49808f3b236a23aa473c073271e0044438865d09ae19ec3f491ef28221f8a201d41504350e8e1d184e909c624121d1c8eb09ba239a039d4b900e50e3e038806d071d01ce20180cf019a0e8c460807300e2004443883911a421a0c335913b11ed100e20180629a4301c403792349183230468ec48d00c51b8e25086e297db34745f685d1171134762e585c51709061e324863f0c8a192c2dd81870129346e0368dc29a33180c4354d138a721332078c0f102d60dd42664d118c7618f427c8d329a1717f427e8d7e9a0313ec16d4a3d8ae208b42c848fd864247bc97787df04821594aa7428791fa28f426e8a32842f085c1434cfb811a42e210bc2170352068c7834005834a001267bcd75023e0cca679c35d19a20c02676c08301123c52675c08524a533261168cc92a12014412a8ed704a2180430f4ce78a6a) (ReplayFast.packedGroup 6 0x23c409788530621004602f856d0cde1944010945107ce354c2838b5d076e4b0c66486c91b3a1f24008834902ed118e062821b81aa086a202c5f327b90d6629786a080c3101403082f58b9e0bd42e48beb0be6369c1ac440580c2123411b43ed8b9e0d646d382f486bf035430a43598b922f021a8c35108fa074a17ac5c917bd08de2e785d3170107ae027938483b315e46f741d5a83a2df20e9c4a10a6204d65fe81090a5503e60609468812b194c34584a10c99018603080950042075407c81f903a607e409a412b891a12241054127814204aa07cc09500c207540ec86130c2213ec010849101f220f49568c41024e09942d581e9069a08dc0bc817511e248041e4812e824f0754010809500c20764309819103e218442488c4109f607ac11b809b1db233c4093846283d7025403081d503b2186c2198eaa83b3280409a814503d613ec329866f004207641ac834d02f205d43ee807b024e33c42da41d989f600842db85bd0c8e15d42b9842b164d04d601084fb032219bc010826705fa16dc45d813483ab0254030802103aa0d7c3088613091e07dc0ec82f524110d7e010835f04ce0bd613284fb091a064429f81f3094214c4295885d1ae223a409393b683ab025403081d50c2613ec0108191107a22d40a2804303b2482413285ab046e23c424f8328846f13ec03d83df087d076620281e92576192c4748c0a83ab025403081d901820fb413284fb0cde00840ea85b50c8e15cc09a823711d22c9c34f88bb197e09544ff939483ab025403081d9091a05141f68265140213ec3298021080a10cc215812f02e62c9c42e84cd03fa125c32588bb061e0bd42a881d509c22d348bd8b3e8aa30eb43af875d0eca1c6c8b4879d25821544361c5f316090fb633780210b6e1e04323836f11d2050c67841d98cde00840c882670b6e16f43c081d90c8e0dbc0a783ec89ab007c229449f87ae0f22231c64711ae30fa11bc64712b608da1f6cf3108561322194c65311e232da0ecc66f0da5074e30886c280c3025426a809509120254030848d0a7e15e4010832904ce123c0f981ed03b203046818a0104ca0cdc153849f0a660fb4699861d00ae118c0e946c38c26123a26ac603091a1b0a247c5470a9203642808219091d0d7e5bc8781091a3162194c09516f20184010848d0af2082c62c85470cae14fc325863706560ca43c08ed90f1a07dc0f681f30c3610142198431275a00d40b9852b250201548cb4191891204de24880d880c304dc0308267012a1cbc19b8021091a122424884d501b104de04a848d00c206441af834d04ca099c397866f066e0084244849101b207649c38387004245b409b86030a66231c56784310b69134e917880a83230254397848d091201841338021092203640a2833709a6064426ac1d9093f195c26a849f22da50ec4d48def071a305a26ac6570cf61fcc3b381d516e6180c4d48def26aa17bc9f241918322538a269c1d9026f195c33d87e70f261fa43d09301044e134ca2b8137128a3dcc5cc44d38cf61fcc3b381d528ae2b14577449f8cf61f9c3c987e9260231ec09bc9dd093246d424f84d309aa04dc8d680468e5f12342bc445588aa0d9a361c2270af315e42e7938280c302540308387091a0c36186925c88cb17fc30f430d8af231bc94c42bf8a4a14b438c88ba80c302542488b790cde008403085bd1db2184c425836e80c302542488b79091a195c01093ad00c2192c31b832b06521e043c686030c26185c30d80d9028a0afc18685250d3e015c940430d8cf61fc43ce928100ae0e0c66e819d03f607f42a987cd182d0afe2bc8c6f014b1b0c96a4061812a19bc9d6842b086210cc2488b79091a195c010836706de050c0a2814f01b2184c2db86470aca33c40308877120a4a02030c02101b215e44a28c6f061a0c3c4828253050e018404980a5298a1a3438e872f0f0a0afc2328a4d08922e32186c8bb061a14941478d5708922e345cc45798b9e4f6217ac3f105ea125c2bc4c598cde1ae41b74b7383aa45b41c685cf15e125ce34e861e90ef3b7414290d8894f129c254845310ee14a22bcc5790b9e1e5c59b45798f2e173c5748af083ab173c59b4095812a180c0ea92d5044e202c5b9822b91d61c6a09ac575045502560ea88c10ca631642bc864b0f0202541ac83490dba1e344b984810a7e04d462fc54703e614aa4b9d0e51f760e3468d457983aa23042bc84770cde351c329813512e616d429f854703e6231a4b9c6dd0a1a478c02149018bee2c022bccc590af2135c5748d268af319bc4608d4504ce0754132890101aa0e8462c897306a643ec8728b73071a15e24b9c0d5018a008423a85b50c8e15cc6878b27025e086c1ba81729203008409a822b0b6a46bc2518c8e8457191c2b9812f098d04d601088bb28f604d20eac8c109ee23046a48d4b1a9a184c3088c5f0a6a00840ea864b06920d7461e8901018207b4a0c41d583aa099429a865300c6146c4b994770a9208ac02181f705ce128c09787c70999352e337942f1a96026a6a6c66f0b6a2b046a5c4a3076e20d26a4c5350c8e15cc61e83e91069317e29a80210ac63524309821118bd352629a848b0926158c33780211a8a099c10880d89a8f16f42db84811d9d015e16c805705b923064608d4724b923062e985cf1181351e62c838d1a4d35162de85b70ae6)))) (q (q (ReplayFast.packedGroup 6 0xf2ca2c8cc70289086e2e98c7724de39920a2cac70ca200842c786470c8218ec4ba40978bfa2b1c3378ecb28be15b448f40378022025c3398061004e00dc2fe88051aa6124c24581450c3e066c120824f1006086c1e591b3276e195ca24844d232e2ff453983f0843717f4010858f0c76322435881430ae5066e4028c6b0b2d0516008848b0926025c3398061004e00dc2fe88050a3e1944010830f120a0514127844b059652dc0508c2702fe103c539819b1886539a0cdc0610042163c324863b1912051c19d916d1a5232743f98ead15410516008848b0042025c482830f0ce601840138037289217f4402851f0b2e164455983cb2402192431d856f276a01740a2821106de539c1c388f50e32135c2ae85291a521fa43f993010ece12c41d494a0806f01842fe8d53100a1944010866f1d96517c2b691b31886017c10482891b020edc96192ed006e3324308819b092603bc06c919705ba2ff434983011b3a0d2410881708337018476583b70c364bb204bc0610bfa0dac03085fd002219cc0139545051215c428f863b0c920c6c010819b0c3e124c2ac83670c82103404b858b240202ba04bc0610bfa354c3289459048208cc25c85d3012e28442e483131455066e18780610ce6009caa282890bfa15c428f819b07960f9c75880530436174c04b8a750b920a0c13b8b63023e38e210dc65719ba1f7410d94550932047c2a9c9850bea278a0cdc30f00c2004433980272a8a0a2418d840d28b2090436d8097033612e60ad84b883370184008954505120c6c2fe85710a3e00840cd82fd0926122c62040978ce64dc42e98a750b9228ac2fa8096897332746f7867528aa047c3c6431b8bfa15c428f863b0c920dbca9a82fd09260c6a1b5c033003e0944559421b86d61fa469440eb80422e0c644858e8023086c008806101d606d61ee943881d706d412080eb057e1b9c50585c916050dae980871b097251520dac061002203ac10d85fd0b2e0f7415f865706d616442b88647004216cc0a18125023219ec3f8879d086e10e411381fd036a06cc2a989ff14a233722a3c8bb062e064228fc26b2a12505a1b5c5fd0042165c71e8b828437004403085fd04360c461ee84fb0da5086e075821b057f0afc28f84e10bad0afe27384dd0b922eea10dc0110912086a143c67b0fd247bc9bf836a843701842fe801101d647e44028287057e090401085b3123a0c4432b867b0fce45a41e58143273a046c10d854716fe32cc1b783f1070e4bc428f45478062114c1e5802102fa1b640ca89050a8e31d445d844d01de0b7236cc65707e2147c2eb8def264e0d962f98b9c84370b2c4b98439086e086ca7842bf9c0e3ec4a848f29018625cc397428780c2004401085b301d647e448e8311050e0f2c0a18031100a17f432885910c8e190431d84530db20dbc2fe85910c8e008448e8365057e046236ccfc71f62542417d897305b10d9632b867b0fd24c0408d84b928ae175a143c3110022008403091f9123a050c00d80eb0bfa0a1caa7824100c220141b2811b0ceb195c9ce436588761b6468e836486230044010806123f224740a180310036201407585b30bfa19442c794590c8e190431d831108a619d408c8797057e0dba3cbcfc70f2e030c92242bf8d6207c491691e3057d1e5e0108fc71f62542479480d3186a0b7233ac16702c61ffa2ebc5c91745147e2e48b9286cb10ec915836487e30dac315849b093233dc4ed436b9a5e12c2143c0210622050c64440eb802201842b682090bfa49cc337945f0406122401087c901d6304c1138b83147a10ac9614227824a53c2104c66f0c26099c2db40eb80c200443e491bf0bfa49cc337945f040609041f0856d004216cc3288287041231544028cd1044e14fc1b5851f01d5080e2178cc9258503ae03091bf027a15b401085fd18aa19442d9927307c20f640a183f1022e53c40fe80eb0cea01848df849f0c06080c96a88110ece0eb41428e2f1c8639740d389a08a3f139c26e884b177a17cc65a449f8bfa49cc21592ec827b04f459a84dd16510fc624f8cb686d704340b18940844f050c337836b199205dc19c810c8413018400884890bfa49cc01085b30cde19442b683e1050e2014668851f237e14fc62a81430f92517c1ec87cd0412089c30192ed07e2125c69487e9260224dc6f791470bae1e5c5ca4209996e214c10486c88f9b050c1b58cc90d921ddea688176850f018400887c9237e517c2fe927307b20f841e584890ada19bc01085b304a21ddc51e87112586180c21782870f9a0d3ca978d9d092e1f7433a87d910ef2944273945490974e944e847dd9a5237bc3f4910128a91f36337836702f6313444f4287a5760e1c8b68675050e1a9c996880a8f93004403085fd24e6135c216904925d91e362fd8982851317f464c8c070b210046008867300c2009c14486570cf6174c3f892030f3a17245bd8e2b138d0a262e985c90511086e68e86d5043618523c2d47b23d91cbe40182dc8db309ac6648d1d02e115ce2fe86490ae51b4e56380210b1e191c2b88b268623192418845aba65a34da2bcc0210b2e16441f18c888ae715c41b795091e52187a188c63b06d60c441b445518ae204ba24fc8530231123e17d8fc6862328f436c40118ce6018401385fd1d96517c02f856d0cde00840088ac7285e302c1328329006a) (ReplayFast.packedGroup 6 0x197400586790fe21e745a68b3b06db13842a642618a022d4c0c6c5f7030d05de0c6865d001619e43f4874b02ee14048f7941106da05f461d8673030e19ec2fb8b0a830f19740c3417784c21804259865d031a002c33c87e90a021a145de84dd02ed1a16300865d001619e43f487f30ece4c043a5838309ce49c4120915315ea0e8e24c86852369098632e818d001619e43f493010966140413087e722d21a4c1d14261977a09845f043a38cba002c1d18da7178512ce32e818d001619e43f391690a021a8c259941b172912ce1c18673242212ca351c18d0a02197400586790fce45a483786938bee506c5e1418d8a0219cc59d86930cf612340318b53165e4dc432e800b03191a4e280800b08b22d32342cd23079615942ca467b891a009a33ac91d004d13ce56b84e315c9119e4e689d507ea2702194c4f306e603c218dc44908cd05de18f832881e314d427b84cd02ee03c418d413da94204f20bbc4f725e605ec0bb84a504220522280c00b0a010ca69808499236a0ca43ef45018be61c3a0e8c537042a14046398cff03a207342b181f710be006c0a441d38be641ba098c00b026250ac0e946438b922eaa2e7d1ef0b9309249ef41318cba4f7c35e8273288504a6098812919111606615826e896714e4013805b123a0f74402824f096515662fd8a12897b0fd487944b5881a0f042624237846e2fb2232c66117f1117e06e8968801302cc0044039845a00e222cc4e1239d0f562ba871087130eec25e435b8062274a1a8c08519d90c461ad8c0085eb0bd4944430d8d261a3c3d542f58036214c34986910d16013402794e8857f199c22c40098162002210dc0e7109d00e600e803883a70e24509418f83a6114c06a838106a1061e0059338827b0f5459240a58e264ce43d386210cb619742c08aa48017029410d813d0bfe0c4410d848d00160bd202dc3dd28b1002e10d80a5027a002c1c1853900b6190c8e6405b8bfe47d2005c21b027a02942ff917d0b320aa4008867306e6173c1ce805b062e186c874800b20ea16f421986a28017269413490a7006608749da90e108de002a02dc011014a0e7409e85ff043645f42e7867306e612448608187031e1a7c4b9860308be135c02d8255045a09ec83a405b87be016c266418f900617fc3738685134a014444f4187802202941ce813d0bfe086c8be85cf0ce60dcc8608281209905060c7814129c504f610d848d014a0c34008867306e6061c09e82bf00220294402826d0c36086c339801106e6122435885c9113e087c21e90e2827b029418688050022086c09e8021123a12243398373030e09b42328317120a12d48ee94ea896b516490088c2830f156440286510bfe00442b68ecb28be12d4900818711de19d430d82e7113d19d62ff80110e6d119623280a48ae714fc87d445f8b9e45b2143c4e7280d04f610d8491027a122410d419f8be62f8209ec13d0436123415f86570cf61f9c8b486a90022172410f413d84361234186821b014a008448e803108a6006c922801128be090476583cb033e0c3c09e419f8bfe067c309867512e633620cfc67306e63b2c40282692402227a09ec39d0ce60dcc143813d033e45fc7a4845f21c10a1e32b8d29050e1fc43ce939f0ae50c3610d848d0b9e0c32397c637030d1a267908f090ee23f621f6d3d927050b6e5c18c98814b086c246872f014a086c3c684d707da255c1ee82db0ae21a24a2c43ed94ae0fb2397c72f0f1b02946f785c906f91cbe05282be8ab3190419c9201193107669009458814b086c05291bf14ae173c94c40a58436123410d81d91d9617f41f0945f04a228f448486030ab221dc052455983b2517c7658241079615620ecca5703b119d62fe856d096a16f22e7c0110b9e08e2226ca39146a17d45d5437d8bf617cc52d421b8ba619d410d837d089a1e5c2f9878d0a6a1cba3cbc21b0b922e1a3c6d53f1b4e2852397c7132816471432393df0482553a33ac675043651242e485d3043600445478b87138e0c7c2f9896e8dcf1cbc16c46758ce6009c1be444d80221724547421b8cea0df42b6844d100a008423488f10c022b1c10d85d3002219d41be856d20e60904373883b0ce60c7c9ef939f0e6a1cfc8f787bd0e821fcc3af93148dcf2a449e28a6286fb00442e9867306f91b4e0e98d708ceb19cc33a80270ba61b64a2f82411d960f2c0088d7b0da51b662fd85f314591b4e501926f131d0fc61f887f88ceb174c33a86d32346173c40946d38022174c2e78a8c8ceb21c4690457988363ae2226c8c10022517c12085790ba62c54543844d063e19d44aa45799182517c1208ecb0bfa00442bc84e909ba1cdc5088d19151119d613d85d78e6a1d048dc45799182517c1208ecb0796195c143457394ee2a6471589908ab312e431587dc8973394c694444da7be2a1a207c52f17f90fc68b4886084cb15b40108ac70b1e50bc132806086d70e0c3e941459f6205121b4c11306d10d762b692c3076e50ba19dc5fb0be62882030c3db00c10ca62b2936a863748040bd43018c02315217dc0d704b10a260618cbe828b09ac17d82d8812f0d241ae817680c315b41f18328806f11d423c92ec80230044246801100c217f401080370a6a2b1c0a28097100a08ce478821b825e3a6a0a2c01b07c605142bc4097802219cc03080270bfa00dc29a80970436)) (q (ReplayFast.packedGroup 6 0x2c32b86770fe61d9c3f8879d0fce1e4c3f4874b23de0d9402d87ef0ade1b4c83787730be60f2c17289691116256c1fa8465129e063c06747ef8bfa165436983cb0016195c33b836500b641bc3b9c7f30ece1fc43ce87ef0ee61fa43a591ef0be60b944b4888b12b6456458281d113dd25a62f9854d1699253e4f48e2b179d1b4e005865720de0d94005805b0da6253a4adc7f30ece1fa43a591ef13f20744587488b93c60744445494f8cee1f9c3c991690be6253c9608af5161e2b848f38afc929f13a45ab8b2123ce2d12369c4f70da5154e2f98b9486cb195c00583650cf21fa42a9906f129e256c270944a929f139c26e85f31779154e32b800b06ca19e43f8879d129e33d42a985f3174a38ac4eb495ba7522e524a7c657001619e43f4930119ea253ca2d91b4929f17cc31189e286cb195c00583650cf21f9c8b4894f20de266c960848d1421253e1b284dd0cae002c33c87e722d21fa42ec906f2582222e2f98af48bb31c6c274c5f316750d9627486570c02002c4b48def0bb20d944ad899b030631f22ecc00b1bde19dc3f49301130617641e585950aca19dc3f386231116253a4b4c96928b1256e67a85531846266a2ecc95b0bb226462f98c1492d3264434f800b12d2195c0058cf50aa62ba44cdc5f315d525a632b83cb0cee1fa4980874b19ea12c48da8553092e18ac4ad896902fa55324c8d45909d2180471e8991063232fc4ff499185c2124c65f498398d246d431189da92b7188c4d145538be626f43118b2e89d351641e584e9001621dc2a944e9891a002c274895b130513a6274906e9307195c4c1855292b7256c6ec49858db24ce22a9c6570cee1fa49808552930713a499c4553a0de51548da93cb0aa504a6323812922e504e63238641027121de43b906e92eb18142b585e68da71b4c6b8885d0772063a4b9ca5109d61b624b7c673004d2466a68891892d339e43998526928b195c33e87e926022512311c11f0c46380c33b496587fa20ec1fa821e92c307cc06c428985120a9a172cae113922c841728b7c92b71b641e69454928b33d42fd945518d217cc524491f89625152274c6d909d251522acc5f30ab122ae29785268f8f084445581f70f8d1e1e1e68786922b3224668490b88922bfa484c0d508a523be753817291d32c1c57684d915ed235e38d8743121522262f988889117222c4e6849d139d235651d8a4309b2294a463c247274123069c08bac9117126c24c89da80e70f4c039487190e22aac3328ac290e3199c3348bc890c74dbc5d2484f97962fa426c8bb290972f8c4fb820116a90b6e64482da90630fd43e54827829205ca038c16d02de01c2409d35117d120365cb8bb107ea2d9a3efc38d16251f764bf8841117e218c4b2894c8fa73c447bb80068f9b0ef48494159906205623e4d1050836441a3dec4db13b11ec620b90dc8f2f065408c45c78dce0f342e34791a236105c886478d931a20ec1fe8cb9043d1dc606b93988e6f448c889841f1d851c5e2ce859b21090f2631e863b07911c4634587b08b9b198c353891510190ff61fe8397190a2b222e3c5c70b9a2ea2387c3cf153503b607682d88dcf0f3c1e68bac8d7b536c1c6839114c91a8e9da852c8d27445485885e122390d6634583588d13209c490896109b224e2342c0212299190e3458eae8803387c20e8292842f085c70f4013993a004c71484008b4b436c80490bd22363ea46278f6280e301c43ca457b8526387c20c8f11000e15ec0d28f748af73e2420c8f8a8a9f0f44a3a4217842e09d434445018a0216742cf90f48a0341e42cd90828907120c48442afa06a3cdc157906486db1404654841906d9140676d8e9f0bc23b8a200c013080112ce8a790bf0bc245221b6d145226e178485b43298ad2326a146d0f52106167c88142618e2e0a320bbc68b0a661f4a052c0a502622a0c0bb899b00164c843f491ef0e961fcc3b38a7103a3493c3c892fe830f17dc0784177826202940bb800b0ce62aa40318a9f09ba235433e811b0fd24c04a3281d1152105de09880a515522ae432d800b09c24702098c5f301e3002c83740a58a02029432e800b0cf21fa48f787e70e8204c4a158a20814b197400586790fd247bc0bb85010ce649c412080a501e2061c9138e3d28be0dcc1368cf9175d061e2808177014a03c40059271048219cc71e945f06e609b467c89f881e3197400586790fd247bc9878261244e190a052c1870cba03c400586790fd247bc2809213023649c418f81770ce613dc29a92631d36133424b83cb0652197400586790fd21d2c9878261014a1f7c2bd8b0b192e2f52052c00b014909862d289f4830f03c4005850124e2090432e86790fd247bc339818704c20db49138ba5267e38f4a2f830f06e609b482243a38e4e0b821b6c50102ee197400586790fd209840c3860124e2090498089ef13ae139c1d189e284c3061c300865d01e2002c33c87e923de1404909811b24e209040bb8261001649c4120831f0cba19e43f3874106da12cca2f94bf17c912ce32e800b0cf21fc43ce941d1c550db6005865d0cf21fc43ce89e306da27ba130c4fb07ba165432384c8830f14040bb80f1030e197400586790fe21e742fb89f517c22f0c10084e10a9d03c625982610c0205dc28089bd0cba002c339831f1c5a046c08f8b2f06e6222c07844b38a02) (q (ReplayFast.packedGroup 6 0x1b1492d896b1589100e7438a09113e230c94a8f36837f1d5483b803f159e104c22e8f37037e06dc8088fed08061aca3aacacf082610dc21c842b20fa3a1c83c8ae51f6e133ca85907b0eaa1f5479b877501de46ac0db8a8c95cb41fc56cc4770d712b5e0b090108baf0c7c2eb9212959f256c865907e958b3cbc7f64ac386ea05e242ec14d1d0d0b5616a907710ba41ec4ad812d18362aae22e8f3690bb256c23984951c9a0b5426b885d11690b564ad82d5158610e42608aab0c36227a561c95b05aa130424a8479155742048ca85bd0a02002c2874aa1883a1d52546c96b1fd92a2620e84cf0eab1d545044a778c3641a2533cfa120f1297615682b120ca51f481a4a3d82ba40424fdc41f210125ee213908092b703d474380fb14ce41a2482c1df20ea1f9483f480188ba41ea3c3ca3d28c11d1e6538ca50d41049e021812724960ce224dc49b023e2002356c5352391143e2878b108b8f1a343a991bb048245fc584830f051e0092287c5c725de1cfc28745c796b20e342e38b090ea6143a2e3c2410b8e0c3c14782ab14ba00944ad45c796b20e341d487671209143e5ac88110d5a2f22107d4fd0bfe083c3a3897b0b8e1e1c5d88b1113f6180ca5e873525fe046c9318e9b17b6125c0c1850f25c51e1e24685c713f62c4408f84ad1d8e1cf43c78bc90f0e4a5a2e3c67b091a2e2453b86531baa0f942e38dc494ef361c11b8dd692f717fc107c20f0c3d256e4fd8b591426241653b868c841f122c5888b59071a0c3c9aa875f23de1d2c4bd890512b60a844fd820f0a6e216a4adcb11002a2d6418793550ebe47bc4ad8bdb0e96060c927495b8d16361c97f811b24c6256a543ceaf0d4104a60948026950717eca224a778be62fc253ac6d9266d29ce8e991b494cb03546c3849494c711dc58c4a5b8c8e192408c40258bfe0092528c08718652926284853e9473094c6aa8a358492190e1228a588143007c0168033018a190c65180430142483c95088f71281190e34786f724b209a2062c07f018a483c3214a2b8482033a513c68d22be4ce2510c6ad0d4d270e331834129aa476a40ac56d0cd650bc98e80d7061246bc9ad412182421ab22f3c5f50bcd1a9e3538b1685770c4c15d46a795b228ac40a8a2116d60c841c68a350bd21a9c120880b10221d2c3b38a1329ba4d544e1828f061e0aac5138601004928d65158b6d0c0a2dba515c27116d628865b785f10e26471471a8ad884e315b41388a2720e6090456c91bb0be62dba138c271055223e2138ca891442184c765945f048209c4402826906ba19ac5b8800b24e109c65448a210cc62dbc3018a2715b209c41cb8e8e944328845158b6b16de15a42f88249145a523c5b84a2d80164072515ca210cde15b47658fa10b69288651085fd28be09045448b1727ca2552510ca8916de2dac2f88411849235ea15dc24505761044a8c4a1589fa1b7a509c7670e7e1d4c0e84a1196462ddc4e58ae31417060c8214a03935e17a44df4a0187ea27ba2d7c24f049a00d2247c63b0c92123c2d747978bfa27720a3c1470f2d27be4f789f51da609ec74549f5850a09e484b49efa1ae3a9413e906c939f273c86949dda6ea4ed24edd07113b60a1413e906a93b73a8c13d8e888e5f2e243028b8a85cf0c247e382e706921cba4ebc249048a28724ead01b04f6404a310c05f00b21eaa232c62108ca37622bfc57f225d274e2068012935326a420b84251cd1274646182cb113d273e6708fc29383338c7e049a9a04e107c73346e1873a010c22085df12ca1b821e2c3c5276926864d2931305ad260e82c82812199255e8448ebf04fa447a499d0f7099123c6a3d819718c614b23e9d2a706691e965b3857b13b114f6189853c860310ec2c742278c0219bc93992e70ada080c113830085db23c423489328447088c17687a482530f74094858e85271f4c4478415052523c63008571049a1652234c64708d223c23c3cb8909b62ec21b4c3690c991b8e1fa8786846714d427b823311e20f6c2624549a72a18c42a4444f8dc6113c74d45518bfa255c6808ac70aa123e63378ecb28be0d7402f88f88b57137c2d5496f8812481c2c7496993fa047c5d9495b9762047c4fd494f9476047c4c4494584924e8a22bc3c508ad24c61cf86a8922b136c48a44d389a64c6a48ac4990cca3e1233bc3d30ced231e2a4905f01b1222e0f98c6286bf034c1af4863811e3192143c28710c5221631c933090ff14fca71487780664cea42dd2ff10b64b8a2fcc5f9118d1fbe88885a321150cce18f83328da70294008906f0cae17cc05286d30022061c06786790ee727d43408b0a8da7061c0678b528d031fa43f991ef0e961d9c0e84621a67218847ed4677879e2d8a279cd1123ed0436085810c84cb45f4132419b8c02066a274c1e119d5123e247836e88cb135c340436582c61332172c01d04d905de27984dd29bd05161c18176819f517c067846505ca21fc48e8e3d2a9e1804052863b0c92191c1c18145028607bc1b7871906c90b96232805b28b20b9423283e10796033c005954f1c7a192431d84e910ee2512274c65106b614cc442891488cb25bc067436586060b62172c0cf0ce619ea0eac65b0cb224c20c7d39103a9033e00593210fd21f9c8b487f30ece1d2c8f7836500b6033c83785f3031e138c57092c11641063e44584e8819f) (ReplayFast.packedGroup 6 0x71c0c540db9d0e4a0c94280e520d2303c45840bb92b60cf483f40b980ce05940d8816b01220572033d07f00ce007ca3340678e6641dc23e80451f2a04947f6810101b63cdc83e895b248a068440386e50176019c80892ad0a12062405681e102463edc0a98e8680cf01147ca907d024a3fb408088070dd202e40fb806681b741fc06d81031fd9036e06d901120fe01147ca81a920fa019c0fb80b90dd2043a05cc70b0171036e83e8091008a3e540998e8701ba036c83c841d141206c47f681a7095605340839076836341fc290918481b704cc83f8e87077e036c0d841338e3e0114099907920fa054c7db8415210241e41d880451f2a12bc03581fd0082020c4ad80ff099e41fc0f681b7255e0ffc05b85012a6e283465886ed0dea0c8c83287210eae088402485ad09e106de25787750e5613bc23091d080d3058450487c30d8a1dbc0db90690c36420ca85907b00d241e421583b708ea511c8c54069876a01a20dbc2a900be0ab498c90648363024450491b1073214240a68fec82cb0ee4a33907e829b01147ca81a702021b1436380bb0da205340c4415d808a3e547f681a71d0e03740809077095641f42d8926114121b1436380bb0da205340c48509116905360228f95034e256c0f1907f20ea11f457d894903850416082814d1d0d04160ae907908e601147ca895b02ca1b14365876f0e1a04140d081a91e6e062e26a9244820b256c0c590772102011c841861b120a052c8348cd700aa04120c5c3b9073241fa0b2c0e3008a3e5401d907913f601e20aec0451f2a3fb408081a303b60534743803b01c605743858709256248fc03c8189020e49820aec14d1d0e038c0228f9500763fb40ed81a309ae11cc220895b040e152c24a841300f2111c36292b1115e496c05c896b1f6e07dc83f414d8e9241fa087c0451f2a068c080907d021e201c7438133826641da05cc95b19ae11cc0228f950df6121c05c906914f20bf439240b9808a3e5408081db0df60624284895b19ae052c84180b9236241e205cc1db010a01ac23880b882970bfc185906900aa41d2099c3b900a610e479c410f808a3e5407184ab20fe41dc3d7845120f2142420e8446820f1424228406783fa011426b817480ab039c68a4045820e41e423a810f235e041c83c8055036e011403383c1106a316a087c48d00cd00fe01f86b2820f015483b804512b6306c79b880112b6011460d8f37036e41f4033854b020e3edc267907f0ab64044087915d1fd9043e6258970820f06dc83e805520ee01140a68e8720fe043c0d8410583e241d202ac1b720fa0114033854b1f4241e40778f3700aa41ec082815d1d0e282455086cb099e1c3483f8fb70ab607dc808897107023fb2082cfa120f206dc83e841d02c101567d09079036e41f49008e87083a06dc9008e87008a03bc79b8fa120f2017483e8a090d8a1b2c92d870d0e5601542568133020e04247db8fed099e25aa02ac1b720fa0114033854b1f4e3edc083814b20fe20947f68971202101166b28d6300ce011479b895b00aa04120b0d2011d0d01160e08fed0372062c80881651d0e011483b80670a6e35940e4907d098210dc0b041c9811a03740d0854b12b63e8483c841d14121b1c36586d10e1a081c0ef907f20ea11dc4b188f50387419422f90688383062c80881651d0e019c2a589710e164ac450481b712f641f20dbc0670aae41fa0c5c0670ab641fa0b2c04520ee05764ad8165087205340ae8ac282c336541f24045808a037406f8a3d1d0d0116033804520fa05847db81650342152c74385612022170438592b126ee42020b0c161008b01147db818b10ba06c67f680670a96108c50486cb0e1a25c40a590108317117483d8125a0fe040e29088b4808b0114267907900ce117483d848d0db9011603381a102061dd4022907908ba4eb483d41038342019c2a591ab0e1a25ac2e08fed03624042022c3b1082a01142a583fb0faa41fc05b847120f6156c84190111806186c83482ad08fe4192033c1b700ce40440e181c102ba35946b1861d113d019e840806703923cdc0db81a10eaa41dc56784130236062c83c83b1020641f40b28e8714121f0c36282a90ede3664841861b14ba41a2081c75520ee046c5678067036e07240c584d7087e05347db81dd20f2133c027875520ee0ec403581c91e6e011404181b700ce02445678125043628340818fed123641fa10dc21d04860b6c12a903483173cdc0d08413086646c4743850914121b1483f80bb251e3fb423081db0316062419391ca839307240db42059672171459b41b785aa019c62d93b482c3054483e406782c23cdc16a8067036e058479b81c980aa33341648d631aca07220dbc10712ed05863aa880120ed019e7db907b0eaa41dc033907d036e01545554067959e10c483c846d02ca3a1c840806701121d5483b841320fe05840d08ad7037f11dc01f90790042019c4ad80e303ba08149bb88cb0d8a140405d87690fca0b8c83a80d9071607cc6e68fec82c32b3c218907908da059484080890826100c362876f1f2e14043f2907502c2404410d8a76836f3edc56784d7036e133c83f907908ee10cc0c08178836f3edc83d875520ee2b3c20981bf086641e43ea8775235625ac7f68a8d036e2aaa546c75520ee11743fe8f36837f3edc83d8acf08260b5474381bf0806))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c245848d038a1e5c09982410bfa18f431d852525e6163c0a591b300be3e8430f819907ce180c0168385118e320c33880dd0203040c50880110201040e3ca88a513de040c72d81a713c20a844d185cb2909040e4f788a50f2a396c1fa81a70a1e00440814133820e17f4099858f091a122c2b0855b0abe3e8436f9195238e05a433688850296187c358892902aa053410f83fd140220ea0a6c6bf2232039c353414b859608541c241338c7615848e341078bfa041c2818d7e824710348c58122824b197c807412387861652083c5fd0abe156c2b0848d020e043e41e89dd1091041e2fe8215020e0844246844f0332006c5594107819e517c10a81070abe156c24584a71155041e245848d116a0864108855b0abe143c08782e303fa041c5c58b5b17ba179484c8bcb07ea44d48789005088605a40aa8ed11f9e01dc27441078a1e15ac30281070c0a197c2f9840523fe0e3457f410f99ae33ec06c852912fe10144a6410796b62d1c01e8b3c820b19442fe83590916157c5434103a90a26aa080d1251421039e0738427083a4442073c5791d8100168738ffd204642bc86280051e9d03964c38a4d0402275a06ec2630a3d036e2d780ce818715b42c78cc311e502ee02f83e909f2249a05bc9e507ea272a04cc287109d01a604c91eb00d102b693992e711e6017c4594069953201a45d08249187235ea034c0bb048202b40348a330176090404c88050bfe49cc33580b723aa1bdc1ae40bb813201a451985ff15324b9caa7945917464a4c31d91d516be481c4188b8e816f2a645948069146617fc68c861e815b2ca45d18a99063e4f7c3f18734813f112489b409981322e840c38ba681332e9c0058ba7019e090404c9271153102665d3801128964ce432d8b8e80d317ec0349445153101a65d285f523d603c45d34067801633ca032c3130722403a02acb4f17d2294c15d8b06809b0dcc024c50f150a00fa023c00f008b226c146403fa276439a01dc9d5204900c606381f314b600d2011c0c305fe4f5a007c00f202241fc0f6855b18c5003e033907b20fe003c236907900461ebc83b4023a0fe02b4033907b001e11b483c846f210600fc0228f9500623a1c01d86b30d961c3436292cd016e11ac4ad845d088a110c79b844701163fb40f98cb101b2008c832814b20d206846cd8803206900c683f80ad00ce41ec007846d20f200fc83e80451f2a10cc5ec9077095e011c0fb8bf515821a1c01892a321022d9c0088148808f01140fe8174807f41f42098bd9007e41da007c0ad20fa003c4bd8e87008e480483b4047815a41f4007803f88424202007c00f210601a483a81df015a41f483f806720f602240228f9512b600fc743803b01c61acc02486cb05d20bcc38690691962011c0f98f371fda0b0c0d184ab2a2241da01fc00f210601a483a80ad20fe07f4022895b009a015401f82f3196207dc0ba4055815a41fc035907920fa01147ca87af08662b0483b92a3095e2392026c0e714ed00fe83f800f21061214034907503be019c83d8089008a3e544ad930d0ed21aec38380471e6e022c026803f0342068c04f8fed055207cc06c82ff053a41a201fc1df00ce41ec04487690e0e00fa023c1df008a3e540d4803f80aa29da007c06920ea077c033907b011201147ca82f7001e41dc01f8f370082037c0238161009301940244047801e41dc056907d20fe1ebc83c841b210100fe007907720fe256c6b18d65008e104c23b9511007e03ba023c06920ea0bdc0ef806720f602240228f95008e3a1c032803b01c6012690a86b2808f003c83b907f12b6358c6b284772a2203bc21c803f870617fc8c68494801f01a483a82f703be02b483e806720f602240228f95079612bc01f8e87001e01ac83c845d1e6e011c3fe8d1308662392007c06720f60224056907d00d241d40ef82f7007e3a1c0078aab008f104c393400f80ce41ec04480ad20fa01a483a81df05ee00fc74380451f2a12bc1e5907f001e037c0738f3720d20134168908100921dac3b7804720f210cc36d8895206a165c26688588093019c83d83b3008a3e54024857d181e40d2007c06720f602240ef82f7007e3a1c0228f95250a4c5c66586e925221c1c22e8f37009a1ff456f81a1055201544039069001e37dc2c39064807f019421180e3242a00fa034c0ad03fa01140bd806920ee41fc033907b0132420c5fd8aaa813301a483b907f03f2256c23b895d015a019c83d809911ea022c5554099a0ca0bc4033907b0bc2180c0228f9520fa41dc25790810842026483c8433117613345b24099808e166c307406982c202b483e8069083a299a034c0e3008a3e5401d907f03f2256c23b895d0d661b1c36880bb1e6e06a404c82af00d2420205dc6c5259a4ac4071806503f2256c23b895d20ca0e1c033808b2a2223dc53188f50552420c92f82e320d2294414d8d9b03b64ada056d07f015a256c2d040ad886e104c033907b015a41e4236806b011201147ca895b20ee11dc21e8e872102038c46593770042140436289050ed20b8c06c81f303ee3fb47db81a3037d02b64ad80ac8173317c29f40ad8902155c6244067815a404403385b1020902b60b2907700ce256c6b18d6501723cdc23989790f1241e421e806b1d0e420405d82e301ba420c7988501008e11c40d688cb015a036a06ec4730c2e) (ReplayFast.packedGroup 6 0x3f347608f5322222a2488d405f8942354a026c02b0032486c128404593160cd2009d13508de450a002c48d0026013431c84f70bfa18ec2c79451018600141e585910482195431f8d530a0619441b982511b3a361c02284d70016017c9d789e91eba2e7202fc4d7001619f43f387930fd24c046348cdd0be6154c5b291e7175d0116328804d0c7217f431d8591002613dc246858f28a2030c1288d87000a140c1b9863f1aa636741f383b7079609046c084d7041e027c7ae8b9f080a2eca002c0130a061234026805f004e18e431f85fd09ee354c6ce863b0b22163c8d994510482195408a80dd0ca2147c02286030daa0d7c65f8199016e3f9c0b882c106c2426c5018103001636541658004816f004c246804d09ee17f431d946e808b017c246800f0026140c02686390c7e17f427b8d531b3a18ec2c8858f01860f9c1db865509ae194430f855d008a1a8428782cb06fa040202fc5fd009a18ec2c7801309ee123406183e70b2218e4328805f0c3e157435082cb2409017e00984f70a0612342fe804d0c7616442c791b3014a195408a80dd0c06009c1208fe702e24d940a485930182280c5428cbf1e450136009848d0bfa017c05b810709ee354c2818115009a2504328864d068e0dca083c01309ee12342fe805f016e36040218d530ca219342ae80130a060dcc1a485fd0b2213dc246858f28a2030c1288167048219446ca82d30596041c03882a0820f0c7426b84b8816f17f402f858f002613dc24680c3236651446c085910a06045406e8651016e010c0138fe702e24d9412881031b2a0b4c16582c50582001400582a08207157400940b78bfa017c2c7801309ee12342c88d530a0612348d9811501ba194433d8fe7067205c4188864c80bf004c27b848d0bfa19042b8805f156602dc29b836b04a102de2b685710bfa147c00981150206037405b936502e2192428183731b0a07c491641038026059c0a88651091a017c2b68409078e040c09c80a48207004c0b3811b09ee17f42468ab30482140c26b87db1e8a2e7c5d9880d089243ba05bc01309ee17f4246805f1566090432086510c92314c2b684090ae215bc2b28d530a06135c08a80dd016e00d421480a50a1e21c40818b6716ee272c24d8a9282071fd42bd87a5133a27941e6831f122902de2b68409004202dc0ea867d0fd247bc0108cab066a039e817881e816f022c481857b1081017e009850300be17f42cb824f0c8219ec328838502fd017e0098503091a009c02f409f93fa27ac4e580b70b96027a02fc0130a0615b402f80cf00b215bc24684f71d62006c2b88641022a03742fe86510aba1a8428f819d070a00f610b82a0802717f401e80c30c76471c01e804d091a007c06e85630a6a14dc08a8013019e51641e580ef1d6205cc0bd837326ca0d4c10b8106802717f401e80c3091a007c2b6840d022a093c02f80130db203c4287872f0205030eaa08590807b12342fe804d01ba158c29a85370d220454328803d0b1e049c2fe803d0b1e013406e85630a6a12341f383b7236651445598241092614dc92289dd022a1b7c76f851f1886181c43993650b26034c1af82a70266030c4c680e70e6e446c34990870b3a27e2099c83b1e46263ca4389b0824f0f9c621817302f60dcc1ab834b0779030e200888e807b03742468115009a158c29b85350bfa2acc31d856f0ae2471c2b6840d0b16004c353856513ba147c061850f16ee2e2c2248fe10c0600f2061c00b0186048e32d800b002d0456246804d01ba17f432881150b22516432086490c76014c46f8c52822b1234028849300fd043e13b8e22821b3ccc79f82751c61030e9b88b650c462722026d307021a51dc0fc804301861234087804c821b1944091947703f2010c6c380dd03ee030440280c3217617f4246861f06be155c2aa819b1d96093c225817906e61f1c119810d1fcd030e09194770bfa4c1c06a81f90086030c1af81150c3d030e2fe865128be3b2c36f866b09fe48e4061824f06ba13d41a48c528247048c74e85fd0a924c1c1af861e82470a5c2a4848d004e42ec2fe86510c3e121447b8555070a2a1a026c5550ca218742fe81f7272a0b2c1679073100a517c0918647091e318402641158bfa19442aa85570c3a4c1c6bf82cb2729043e2469477019e043c60786db024d043e06785fd0ca2043c165918c821f19cc32885550c3a009c1c2410793fa279418289ea820b2a74a158a3682072b8c5c58a2f0ad6179a06ec56101b904060088cf481bb156c2fe89dd020203742f185fd13ba040406e81070926187c1658dca820317f4328918f020a1f3c432861e81bb040c0808211042a17f434f848d021e122c3cb84930266041c225838505960b1430f8c75022a052c01080d9190603744e8414b86aa43e44858b12822b004487f4103842a17f408381030c3e0b2c1c24103891a040424981070c3617f42258787113d04062fe869f091a043c081815f02aa08440838169091612340e287970086124c32881010ada3b2c1ae8fa1102e16d430d861319060b9c67d8021052a169425681151dc210748a041158b3209c441685db0d7d04060818155020e04cc2fe81011e520b2c44c8372820317f424690990206041c24581330c3e180c30a830906e6057c0aa821502d20714120836f022a0404118410382be084410a810702d2)) (q (ReplayFast.packedGroup 6 0x224c44e84db0dbe083a10dc085010e211c10cc851108a210c334837e84232234a358866841f224c44e8085010606b484c83f51eaa06ec801420d810a021c103c24525c107c60f8897d1ada1f443a98d43117907c6002896c83df17cc4be41e38a661a2c6c941b79992003a0dad34905c1067e34d80ed0d360a243d5419b81a233520c7c5f322cd02460108091011e02341aa888721f1043e2b385c50bf10436086810f1c4209f4796410f8506043a096c9a526260b62091c4810f7d036e20692072545031630482f50189019e005906f01b6001403381b501b6048c031800500ce02942f88b3713be05d43408af080cf019c271865b001619e42f9812301b604b446e8b210676066ca11412d81b6048c2fb800500c61dca091c18f024617dc0334123831e137409681231755063e096800b02622efc5e1412d800a036e049828701b60fb42f9800b036d036e0498229050d024e0058093023604b406d8131033e05740c7419f8236002c71f89350bee15445e1418f8cb61f4a06dc0930236002c0c78e3f0be2078c06782411051024e005809301b613ac27086a70da6090468081ef144d036e049800b015a1b4c12094848127036c0498a570016019c2328a27048a28fa049c0db09ae344c1e58d7100160e0c4348093033e1c5403384650efa2f0c18d8bb4833f07bc27085f7033d07be2f981b58bee2f0a06dc4d71a1e14e400580cf036a09045138973070650fc25284a301b5078e09c84eb03c506de0db80ce83c7503c09c41e18552088a0edc31f290e0e4496582731385076639f941283ab4bbc05641c98b8a31720e3d2e303464bfa0e2c4df0fad070e1c1869b27fd070643b840c837f45fc8dd868d061e09043a993d505b106e63dd8249041904064d48100836f090451340658cc601920a3c4a9028d06c698589a083370f741764199865607ba0c6c575122501c60b38070831719bc132418985620acc0d7417f873a1a2c0508a1882a717f40a9416baa8622ea0b2c1390bfa05940a986a7151e2a4430285f3291105960528a92827304e456e40178cae004400b4139963a04e41c682c7145223ac2e34139938a2c745098811144100fe3008139007e054e765945f11e60edc40a4139815a475431d86550cd6553c0ac8241027205940a98a7c82cb4bbc39a8741121d04e655b8be50be635ea01fc159007e0dcc84c882b02722adc5dd8b4b02ca13f46858241073a336c1a14165956e2eec3348b4b015a1804034849911fa1d7c40593e30c3e0c3c9aa4139807e0dcc4158159027219943338aa2827302b409c9099100a09b40b2839d02fe05ac2e587ee82ff189c47e8743121d05ae2e582be82cb02b409c8cad0b9645020a9cab9029718142f4413995161a9c5bd8b7d0cce243c2b5874323de1bfc97784990482342c034403f900a09b4300800f014a04e48ca86830c76553c2c7824102960e740ac800f21ce00fc55b8b4b04f625520a5c42d12dd04e65f38aba825315ac1c741158bfa04a2083c24b0ad217d4190829125de220439d81cf0f0617aa056c115020e02b458381391602052c8df80688297041c0568b07027205ac58041398296063453540ad820e052c0564107829629ac5818139020e2bbc034849911a62c042fe814b14d604e408a88d3160214146bf8acd0482521a0a5c11502960dec583414b8022052c58081750fd247bc32b815304820cbc31483ee829705940a5806902d73b2c1e588ad15dd0596581865900221b0c99c4153802241bc0678900829704540a58b0702ca05ac580815302eb0044990416b822a052c5838011237e016c58182410cb21f4a0b2c115114e05942a88b0082cb04540a58b070022046c2fb892d08ca057612086d2829719b48fb411582ba052c08a8b03026b47ac099411595b6172c2cc814b0bfa04d408a806915b647ac577909909b60fd489e90f302de3b4c94989f506e229ac8a893de826b04d41208165029617f408a83831c7a165c0b0cab300b227fa09ac11500d22b6c09a84db15dd04d60b5824102c204d20b5c5fd029505860a58adb25ce172c5814135822a01a44d3811f04820584583814b02d64b9c09a416b829618040b2c245141d04d608a806915b60f3408a8069026a46441b894c282c304540348ae72795045608a815d960e2b6c2e981d3160904560a585fd158e47ac08a810682a71fa412492b282a3092418986f304c1052e0a58b0715b62c041e785f702a2174412485890f821e3c65e8aef236e01a20a8cadb160229ac0a6c3cf0bee17441248e410b91052e0c38b00827302945834107960604e40838b0082732c0c53585fd09e62b6c4b78aef07ea4a4c3e5413596062b6c8768aef240e12f2099c6df024f17f476588f3085a0edc08a40ad8cd629ac36f91d509ae13f45778adb00d219a458294c309320ca458085fd0159045640a92e6820f29ac333825f2986173c3a181590681040e6f884191bc904068169029083239ba06ec5690fed02de165861e813b284c3464005891a037400287970a5e17f402f8525016e155c24981031cf233fc04e85fd00be0402081c44b03b1040609a8172816f001429785fd00be027406e849313ba149420781350aae006c03f94f0813b19442fe800506b20d6c0a280dd091a122c24980272262017ca62809d1cf2155c43981b91afe112c0b9409fa22e) (q (ReplayFast.packedGroup 6 0x6ce08e88f8835b192c18e9257099504762b681ad148e0f2c067811d02ea1fa48f78241065e18ac98080110e36019c2588553000a116403441ad835a05d43f491ef019e090419786250c564c040338ecb0796247c66e41ad82ea1fa48f780cf04820cd408d917d0d3624f20c6c24f019d06163288918826f46cca28832c8003000491b411780021ada089c00119a503f62b68c9907b203f401083e1181619bc328856d022e0634a2f82030672026c1338d9d0b1a03ac089836929a248ac21d4117880e03f4010866f0ca215b4216945f04060ce41ec83e11816367408b8b8307aa06141b3830b27d207d409b40fd8ada553c2b681ad013643cc24f84130b32332475a84791d9649f487c8f970ef21b3407e808b14123d3a07ec1ad21e6104c2cc849f08f23b2c93e90f91f2e1dd48d583e107b215b40c68dbf0ca22e0c07e8cb6835b15b42158c98822f044c3bb40fd866e03f408981171f921be47fe41ab8d3a1644a2f85710a3d069e4c0826a825b4c2c0964135965a13945a540b58ee2082a059c8050bfa08f484d83170c3d02c600586790fd247bc97780a9a7522bf2053c0f521fe01fc00f80a716ea43ca053c44b0e4e0dd403f801b009e029c0548f9d21da415405884d7095e10546898245049228949648138814f3e748768f4f0342069c05340a980fe007c23b80a9235e43ca053cffd104a029a054c37521da112c05480b18e9243f2054c4d7082a465436989ca814f117487c408983fe0cd2043c47712c1021600288888107171449740018002020c0528089010a021c0ba87e90e96356c45b408982620002041c0830fd21d2c12140838002002600593208003000409a886d0112211c04180872856091439d81cf057900060f780890012000442a81ab0e021e2c0d980a7108632f4426918110a1029e044800903de000442a81ab0e0247140d993df244e1724120884d1a16215a000c009011206cc05480b5016202cc00288571dbe140c42186df063e06b42e482490b8a097c33385670e761cd43b693330efe1d042c2828b0b520d1420c800109a2234a004c245062604d40f78009010a020c04382b90e521cb48e28703035607c40fe8d0d03760cd443d88750236498c05341f1839e1d8c9ac41ef836600240f791eb103507be0048821011220640ddc31f0106021c189824505d504d68f581b28113021404381ef011222dc46d8d5b0e9a1d448e28703035625640028e3512cd022609a8089010e350c0dd8e7d115106ee09a8d43111a07bc00280ad0be606ea09ac1ef03660224043874f0ea21e0c3818d6d0bda06b40f88135115107c60d9866b010a020c68681f1119e24440d5903912a107c604280870c0207c20f7c009010a0224043881d107207bc2ff874f0f0635b42f6882f035a07c6973824125c107be0048085010e20746ad882083c7136469b41bb9a7606aa0d9c009107e23840f8895f03561c149e1897c814f14d427b86ad1d3603bc22885630c320d42004c009117a0024042808703de33f2021c35b0ce900260538207037600240218371010a02240438ffb21564e241c690e0808706ec3368009008602240418087108a078c1c3820d06e23d2c85581b30dde40841b383a704763774861420d810a022404383511fea4c7c1228fe883c7021404481e306e23fea0f1c089010e078c38c9389062642920f1c08906e243820ddc00900860214044808301460e740f1820d10ce0e447ff8f51037606f404480871b2a22a452b8dff116d083600481e3073a028c042808901060e347ff8f51037606f404280871ab61d4c34685ef1011078e042820c801302140f18009041b223443692e518f22fca004c043041e078c106839d0012246c10880850106021c1bf838d25c2197c3318f0f0482092c0d6825725ce21f2106c085010e08620f1c043040e078c10d42078086211c106888c83c7010c00486ef041e246c2df847d040e1d7c0f18f2a840f19b432780850112021c3a587a11ab61444451851d133d078e1c386b9096d00260218085010e0024423820711190026107891b010a021c00481e3073a219c1c88ff283c7021404381e280130214043837f071a197c33186611fe60e740fc83a1060e3fc47f5834f00123eba107c087041e08744468231073a219c1c890b284630dc4856421d8086021c10d8085040d086e0428087108e21141bf866110a1083e10e80430c9e020c97586ef06ee083c291899f0cd611ec0d6821b0086083c29992eb04ae06ec404421d8086087415182a501ae16e210ec085010e3fda0f1c3711fe1010e02180830112078c10e8f5a83c7078c0418043010e08747a141e383c6083c10e8043010a020c78c421d83c614fa021c3830bfe0c5402185bf124608c410e82330ff217cc4a34233810a022428887a90ea608cc121cd43111908ce04280890a221e6c40787a90ea6021c6ad8861112e219ca39866d23aa224a118c0850112021c466893b015a01a42898d5a844307e42a2421d810a021c95a821d1192356c451421d8f3e02140448510808706f402140a78a6e029c021c0431b25086e79e8f650b463d5a107d373271647ea021c5bf2a661a2c1078303054e010c06b92ac841f16fc04480871b161e8c6c740a78112020c04380a70b7e4bac628927b1b15029e2468503041e029ca69420f9dbe018c10d820d112e) (ReplayFast.packedGroup 6 0x25403b805908d21a343a980bd22ea46ec08d824120e6165c324863b07c63224214814302fa4b8c6748387051e0dbc0d580ec817b2bdca799488815717cc5894059800a180403b8058812f05d406787e9048247bc38d92ef13220cd202cc50f0cbe016458994f30375016602c82070be60e345f48bcb13fa4a2c5d940598e361a348ba875f0e7e1d4c05581d1071a0a840df403d807a03d41ba403d8c0202240028651007a15bc56383bb0f0a2d743648c5b0406543c0bd403d812a025c8d98601012a201400285af006a188402c878528f606ac01e40978112201400283e3025e00d43c294f0807b180400d824f0c4201740cb80cf0079025604a80cb017a084a04ac077005a032c12c8805005200640d380050192031c0448031012a291c324863b012e10fc1d08454812f032406383a11b09025601083dd0d1210dc8a64077811200c440280050c0219442b68ecb28be039c33780c30796090403b809b0b6e0d74217842d0c2245f493f809703c2025432585b3011a14b204bc60122fa104c2b68209000a0aa40d080970116008434494c6812f304c11340778c0220140188089012e19bc2b682091d9619441a4834d00ee12248be80c101aa48ec02140d5a27e19343e6829502820642060c08901ce0014a2f82411d960f2c300856d018619bc4028651012a07847d092ec80ef025c1a9834d0692517c664856d04120a9c1208ecb0796030c33780e7066e00143288027012a284403b89410316141c5ae818502e62ffc231850c80ef19442ee864d0712447c85f8fd51dc23eac17781e501fe01dc08b846b11b24de48a0846d2291025666880950d12042a04bc56d018619bca2f8ecb000a03f41ae8027199243fc19c80fd0cde15b432880210316141c5ae8185012e33442b9408986e60294018839d150a4392024c6a326ea14b2018c21b03ee07cc063811101f20014300853f0d160124a1a92290a2e00c41208219123a046408d91eb23aa00fc32a83350e6a45a435486bd01120ff2024c8050436034c0fc81f701f2180402480a500ce039c135836f0c76164412080a5000a0302024c0050a7e086c06380430d16201406982a703f207dc06a811101f21804328813704d601241b7863b0b22291c12080ef05ba0c3c10c891d028e046c73582070be61f7c10740498ce20dcc8d28048826f201430086510ada3b2c0618cd101de3e8433782dd04d244b2060c1750fd21fc48f7879d0a9a0752018c1f70182201430090730b2e1eac2b78621197e072c0184111800a180434f813720e6165c3238477022104de00286010596187c23b81370ada53fa09bc4770d3e0014523950b017204dc1278805000a333c29f4137800a3b1207cc0f90c9211dc32580050d3e291c088d50b0171042e4908f5d108103e60028ec503da001429f80f90c021924523863f0c8a04dc085837515b200140bc81710982061418a850682171924300891d0216044418041378c7e04dc8ea85b306e504de3248a470c7e0dd410e8371238e13f409b421d8c021924061800500860dcc1a58c0b158e080a0f6c1ed043700146314219800a20aa109c0050929084600284f30a75083e1d4875d22d224c2106c0ad278a2fa2103c5f316b5080e2838c668297197c0a541ff8be62fa42d38b5a83c3180c0f0801122490786301824103c226fc4d7838d25de52f439a41e1800a07845cf8aff17a202045a341e1848207840d98a0b15d907863018241023e0cd439a873d22d21e3c10983cb1d961aaa0efc241031a077c5408a6f19424bba0efc241031a077c56892ef0e6a45a45fb41df831a09049ef873522d2506a0c6c1350a1e029409a850f02ea1fa49d48bc6826b04d41208bc70be61a340ef873f0a2a06320efc13504821a3439f8371031b4f7c5534135831a04d45e081df20e618ec34141df96722f1c2f9871b10160dc44308aa6826b04d48f58b39154e074e9fa880b10c106365e3818d206e29020c6c32115e504d628780a502ea1fa43dd801104924ba45e3411d800a0c3c0c68241023a06cc59c813515020ccc4dd411d84820014187818d023a255455b84df154d04761208005061e255455b892b133104062fe811d03de20ec2fe811d0b9617740e985fd21324a4c00285330a7e186c33f40138bfa04740f79099252600142cb858f23ba190431d8683238e074c0ad816d0a6639243cb853f10760ff410f810107ea172c30d93cf03be3b4c62b801306da425c0f090b683eb1c5c3f741ef8bfa4a4c00281ef0a6607c629f895683df177c0e9c5fd06d648740bb41cf94564bba0d9c1b3165a2cbc612865f037717cc3ec41b383762cc40d98005165608a459741bba93e06ce59785f303762cac2b481b3049228b459841bb83662cc407380a4836701a436f84d724721bf458a8371024e2cac69b82490ba2347a0d6c31f0599063654789c716c62dec9a58b1e82ef4f3c30f411d8db60e542cb40e783764f6c0d9945f049a15b40c681ad023a05d43f491ef25de05dc328866f002219cc1978335063a039c66880050a0e14fc8a641ad823a23e40ba87e923de15b4067824125de073c328866f049a11a40d68691286e19320e7c01103a622e20d6c0cf049a18040dd824102ea1fa48f7801108d206b442980671d962b1c70684c1085216ba0ddc673023a009a0d6c56d0ca219bc03081ad0c99)))) (q (q (ReplayFast.packedGroup 6 0x32c61480db0aae47c2065c0db01a2032c24086970c6a1b742ab80b881a30224328865307ca20cc06d864f0aae141a065c6510ca60f9404480d10195039e13c827f1af204ec6aa40df802a1a5430f40db985a00546d082851c21008e00a86510d321a54116802281af11d404488d901a1035634c801510c61a5c31a8d3f0c9e455436987dc811f005413e827b1821015e2cf850e8047015c12940158c36023c01180890ca2193c00a8237186203cc1ca807f1bca007c2068df1082a23447054015811e008c328864f27e60354618800b002a094c51a8c0481ab03cc7c7408f811e008c319862f2132005430d93d10b6d023e01180890ca2194c1f28075011e040a068c42708463792065cddf084a382a047c08f183e3082047c417083e3072011c02301160064047802b1a0a5522061c3ed118102be328864f0ca6175412483ed1789008e07d80c30046193c67280af002a18c461b934727e61cc428740af802a02ba061c4130d2e1a6434a80a5066e00446de80c302de05b40b3815b186234ac0cd87468047104c34b86990d2a008c033800b1b7a382c0b6843502ce056c6958c310e8e3354068833711fd008e07d80cb19ca18cc31780d9268e008c328825910ee193c00a8a35015e04fc698827d1809032e67280d70f69030e033800b1c1503063278dab017f029454240af8ca2193c51c40ab871a1f8204fc2470a79022605780ab013e022405f8edf151d02fe05581db163d02ce5098392815f0224a4f809e81472da498885e8813f022404f8371013e1454044409f815e028c58d809f0272022436f84d7164217c43eb40a381660fc405f40a1814602846409368817f2a2c0598089015e1b7c26b87d68167027c47540af813e04e42fb80ab151e0fc458f40ab8112004c09c85c511d6160a04fc013011102561cb832504be270a044c0950112027c0558a7502e902ae04a800b02ca19744c24089812a027c09c808902ea1fa48f7871b0be6073c570409f812a02940ba87e90aee08aa04bc38d10b5025604a8027170902564e58ae3171617cc3468a131645024e0098b9080ef05bc05340718ef646ea037d17b17dd00a62f98abe802747ac0998013005200142fe8c6301a60d7c0bb4029a3d600140098029185e17f409992930052004c9ca94a30c6214146bf9205198e48743df814900db016c02fc67f043d016e35f818d009307d40364029a3d604cc8f5839d0bfa187c3c38603000a3a3402491d50aa218ec014858e809317f430f8479000a017a014c3cb0872276c0608158802700142fe80290092190431d856d06d61a0c059837123aa01bca3d8c2b0b160e6c009816a809300a431d91c70d0605b415480050052190431d91c70d0601c4024853b0c02202401886490ca2115c0b780b3100a15b428f805b06320c5c30d82cb059e165c05f810d1f4210dc8d980df28f647ac24a819d02920e6c2358e4919760ebc25990a1044642fa02dc005005218ec8e386830c0205bc402856d0a3e02bc3fa91eb0a0a51ec615839b00b501c6014863b124901be3008597100a0e0c0378160809300a4320814500e2365402488050c02165c310819e809318040a2807100521904328922901664f0430d863b062e20142b6851f0c8e00c4024808d191a4e1c03b848f032a47543da867f023901c601486410c76192432386510d3e04441e2852480b71a0c8e391eb00e226344ed402980b618042c88029059647ac30f8479000a054c02fcc2b0c29016e300859100520b2c30f8603148e48041c183cb007e201427984370dbe471c28f866d0186016a014c601148e00a4049809500be475473d891d0f2e18f400284372402124404b80310a59025e646810911dd017e002805f1b0246cc4784095812600a4002853b0c0200a48f5809502fe202204ad1d504222212049c6010126221449240938c02291c25f86df005213cc90084c301b6201428f91c70cda03bc91480050f0a51ec916878d073a00140f84029800a291c04991eb0c020c5401f88050a7e0e743cb80a31b2a025c36f851f012a02ac04f80290196151a060c0c107f9032e301839d0796480430d80c307fa276a061c39d13b6030635e80bd89b2134a04fca4707b21b7c1ce8601018600fc402891d01d646a40a4808b04b21a14900809f07fa136435e40ab818e050448e40958dbe025204bd1eb0a0a049c04aca4724020e74300800502d60c5c080821f03dd024e25d8f4c80ef15bc40286010b5e00d43108596807f001401f405b800a01dc02d803fa3d600fa03bc601159226cc03b82410b2e35fc1e584d705f2342c0d94077967617cc8dd8ac880b7016c03b8321012608041c683ab0e721d7c12091ef1d8e342c2a940938be6278a03bc32124aa0904a2f9073031a18ec46b868300ee0dc44c94077a7920dc41fe405b80b200f402d807709ae471c33685f315a6076c53840778be62b4c4d68005015a08042d3839123d629c202dc059007a180402d84d70dbe471c6bf866d04821c4c38d81df238a202c9ef93fd14e1016e00287d7015901660528175261e1c4c339803d000a033c120808902ea1fa48f781d50fe21e7400580970126195c65585f315a638ac4d6403d800a180404a820701560e3402c80770a1e02f4120859700b600f426b85f3102607fa05ec38d0642052c10693510e71025604488050c02) (q (ReplayFast.packedGroup 6 0x6ba036c0c100da2f8c425888923a101b603680c3161901b60d0806c81970ad49af87010e0647143b2833503120eb2061c77b0c8646ea060cb0d05320b1c52c868b00a227dc5098811292902c608f82de80db0a842ff806c815f0f340444095879a1c3a047c3cf011100fe2ff803e80fb2cec0478b3700fa081462e407d8ad217dc03e866b012a02a612487f6812b0f4c1e781b323ee0222047c01300fb2cf405281750bb21fa2003c00714c901ce0038b6080db001c3884051800e361a01fc0070d41008e1ce806c802f4d5415594dc8023001411b4009802e004c0088b410022002401181b2801300fc0088a7b002e002427e8f4d0dbe125c4698b42804700445998017007e29ec01180890012153c59f949f0a06220c5a18acb073a2fd41cb8cc0807f004401f8b430046022400b8edf06e201445a08249166614fc1fa90f10382414a01fd48f002d008e028803f0046004453d8017001214148ea86df0c7a2d0c7a6813d11a500fe1bd8016804700445a040158b8a01ca008c01507e217dc0084015802e47ac00880170492002402b83cb07a6507c54b401183b6004400a80168023004476f80168023008c01f805100fa005c008866109be523c65e8bd30dc62e6a03ec0170cda475404440518026005a01fc017148a00fc5e64023802e09141898b690045005e00b80a500a204c400b405180a2005c0ba87e927ea2f52028c01702ea1fa4067824123de4bbc57e4017802e2f5c124801717ae01441e780578bee1fdc0ec839280a32f7400b8bd70ad202242fb80091cd627b43fb811b173e0f2c27d8d12802f014457f801700122d1c025c38d0b8d005e1f98aff002e20dc287401794962bfc1f9897517b900260048005009601f45eb8edf002a140c36f8bd30cce015c00b93ec80fb002403e848d011101f600b85d10b05019e12f85d6802f005c02bcacb0012012c5a38edf14f6140c36f80951685005e0258057001217dc00b40578026002428180570dbe17dc5e9405780123b7c033805703b62652033c1db14d1015e0048edf00ae17dc00a40578cbe0e341908c9504be175c0d18722809b0f440444017800a2f5a004c0170012004c02689e7179a015c4768aae80af004c5e68201197a2e6c008811f1c11013600491eb009a1cfc1c9404d8bee01342e48994809b002400b804d023e1a3438987670f4e015c1f88aac80af4f24a0493a709fa1b7c0418ab0809b484c8ba8a68802f002400989b5167e2d045a285f10e261e2c00b81b3023e245c59940178012004c5a08b450be21a3439f8cbd0b9229ea004c009168e029400b8b44801300245e880a5002e2f3a004c04d00122bfa026c009014a05d405487e8801301341208009237601462f98bdc80134bbc39f87f30011013636989eb040204845db404b8cae0574058402380262be200ac013155d00460098bb4800f037c00380151c21001e008802300961944003862f002a05a40b786970ac6332402686330c9e194c21985bb00ae143c2e280c2802b004401186950d32012c328825300a232bc0b18015036a055c0748f8702d23324317863711ee0dbc060404b800e004421e8067000e013400886510c9e194c03e808f009610bc6aa8de5095e4c22025c067011e012c07b408f9c1601f600a807d1b3e0a046a7407d80ce03dc03e804b8236001c011801102ae012c24685d480fb001c219801080af35cc70586330c5e193c6f585bb00ad019e0118011002a1a5c34c869502c631fc64582810e8d001e00880150d321a5403383a3000d019e1178010800f004439380110046058c0b780670112013434b86990c9e194c0eb807d000e023c6838c471a9e06a43de80f6811f0134328864f1469001e00a8c7f19160ac4003407d8112193c3298a3b129e327c26d8a4280cf008c0b48010809b008c008816900ce121400a869900fa013406a8e7280fb019c047811b015e0304011801100fa055c242862f0c6e23dc1b78cc9061203640f9914b0da50306008802302ae05bc3278c72815f002c0478089015e008c008816f1c1502be27180f6811f008c00886970d321a540b1800b0e8d019e0058e10804700440118067087a36f400a8d97002236dc057827b036e34f2033cdbd0046193c044865300ce36c420d808e80cf008c32780890ca6019c6d78421011f141c6db40678022194432987ea804719443278653091a02246de83e51b5e002c37340118c6e0304033848d01b600443178c6303ee0dbc011808f1831030606d812b00cd00460338491002a1a540658011067e187a008c0c101b607e460c80110045032e033848d01b611dc34b863501710306008808f80ce123406d8477011e104c631853f0302082c0fb81f30a12008c6e48cc51a2e33bc06584471b9e32440b380c08197194c328864f099e03dc06180a50bee45d447440238c9e02fa008c0150d2a187c1848011046a0a9a008c69701b611dc033848d0922035c1848603002a194434c864f0d2a008c16c80cb0042004447d8087146a341c66f8d391a6a35041d3837881973554328864f224a28d2047c0d11862032c0478c0881a3005434a861f01a23694141827d1a7204ec6af40d1802a1a54068861e81af0c2c11040d1850a039a065c0150d2a07a430f40678196034403340cb8196035c033c0cb011219443278653118a307403386e68197) (ReplayFast.packedGroup 6 0xb4129816902ae0e7400e85c5047200ac63180d3272a09bc0fa89828057016c35f825b00fa2a9401585d6805b46540b19201238e18f42648025027e001c8f5801304a605a40ab81cd02fa0e7400e85c5047200b444586be805b01f45788c95154900761ce801d1f9a3e7c888911b22164094257812a803b08e40f381590d7a0ff4123801c803303d48f58025001e009c8ca8163240204fc00391c70c7a132400980db238e022432a80191b96187c2f7929a804f04fc07a843d02de01fc1728046804b1b7c0b79238801f04fc00391eb2402004c07a800f091a022403f844b0a06013c6738025073a00640138b5107222af2013c0890ba219dc123905a804b281c0a68a54803303cc88d9111082a442a007c135000e47ac900800f011210f48ea93f10c7a058c26480190bee1a3439f810528f2293c9f08ab6803b1364830400f827e001c8f5920101ea01d4209807f08960074136800f02de00642e88025149e05445a5402589be07142bf90608033004c5a88abd07220302007c413014e003c6368277082e4142003c007087a465490091c723d617fc36f92930866004c0ab801910ee0f2401380230c364ecc0124027800e10cc900843d238e00641e4919502c618f4264801302ae05a424686550c721b7c8f5839d0552318c29f81f30a32364c3fe802d1e464a6c2f98c9303b626f200cc007087a46540ab8169238e01ec24692010c7a058c264865523d617fc36f9293086612241ce82a90026006430f803500da00b434f8383007602e49d9802504821aa440591ef004d00ee8e3865500261afc03e8049007608044e689df07a64422024c07d00262ee40568249014500d62ff8007087a46540ab816900f603d40b19201238e18f4264863b0c7e18e48f586df252610cc244848d073a004c04587fd10be364c18a81bd0a7e2dfc0fd803501b20a7c11f82410092447c35f807d031a1714a438aa4809305641fe86bd043e08e426c85c522990066003843d232a055c0b491c701ea058c31c8433091212348f5839d0bfe480418783170c36006404587fd059e0b0c60781911b260c540e1887e8033471c31e84c90bfe1b7c949839d0552004c016805b1d8a016c22980190d3e02e2016c15907fa1af410f823909b217148978fa9019600b200cc5ff00b6021c0e68f23009201c2003d1eb2402004c07a807f08961c9c00e80190036007c02786eb061a037c18b861b0a1601dc499800680ef16f41ce807702de039c280821e800f142c2de839d01ea465406d816902ae0224079911b22163e7c25791110b7a016c450800701123424149846681e71f24210879081cf022403b816f0f62437a06fc5ff0f8a187a06dc08907fa259435e8d2d0471030655e8a55035a2d42038c9ab137601c453040b1932e097c4f94099815a29348dd403d802600f2042c7ff01ad020603481b32792030a038c74b23de4bbc4118b0880db17fc49f402585ae00943fe404b807a0e0c06d40438096001407e80f90086040410080f30242037a021c04b008603dc08a404b801601c407e85f700da040402580de80db03f4058839280870264097808501f203ec02180fd0202020406f4043813201b400480f700860242042c0850133026434680fd020202c650980de8133026407380df0ff603f204cc06d00121a2c02880fb01f251e4079406d80da03e407e80df071a03cc04c890681570804060406d80da02ac0028138815703f403680ab071a037a055c0e70d1a1cfc002800b04960cbc312929a80db037c07e838d00da040409b8537010a1fe434680ab256a1cfc0fe885a80db03ec07e838d030602c2005c00b00d9050e00588d4807b002c01e40858016021202ac00b00a90506005894e827b002c287413b801628d209cc00b0ef504de00582a08267002ca8b4131801653ca097c00b287904ae0058c70824f002c49c411d8016238a08cc00b09d9045e00584f08223002c57b410d80162b52085c00b13e1040e00589888203002c4fe40fd80162d6a07dc00b176503e60058be881ef002c4bf40f380162f2a078c00b147503ae0058a5281d3002c51140e78016297a06fc00b162503560058aec81a3002c45f40cf801626ba064c00b1485031e00589e48187002c4ec40718016297c061806d049601c458940c3800a002c5f480c312fe045404c943d0fad030e002800b018625a45d98be91796002c1128b128187002c4bf80050aa22fa4044800b14be16ac5e540a58b860222048c00b11110236005800507a601b202cc193001101162508008805b030c7e9402b93be047c5c84027a7be4bbc022400b81a203c400580a502ea1fa48f78059004d002e068867301e202940ba87e923de002c015838301b6033c3d9899a80571d6408a94548017034407880a502ea1fa48f7800b004f033c3d985588017034406a80f1001619cc01380a502ea1fa43d0930123de010c48e80cf001209040ea84e7126e51340cc400b895a02940ba87e9260247bc005808d00560064016808b018e03240c783a1019e1d6449b8241006250040ea80090122321c8a6816d2969036e908811481af274c04440d5800a03460c380a502ea1fa406893a91615034605281750fd2061c06893a916a50346005887881970cdc1e986bc818740c43678f6280df0f6c241406d96aa01b40048bc5093a01ba060c0cb056e))) (q (ReplayFast.packedGroup 6 0x160a016d2650b9e1d7a00dc945153d003e91c8004800f001c875400d801a003c75c80712219003e02d80771d7900368838eb700ea4412003ceb300ee43c2000c005000200148e3863d005e001c261869f0026003c8ca866d0cd61a6c949802d0a6a292429c80ef00223e84036861b0062006c0b9800d0b26017c88f403194920554011402f800a000400291c70cda19ac34d9293005a14e429a8005238e19b40098253006e29241d79062804b171411c40218002001200fc6df0009006e00380ef000a1a7c34d8cbd001e03b436f80070f5600b47d885351492130c0178041073a4804008911f042e2632003c4c5106a1324955800f000a002c205802d0d3e1a6c00386df149201b4486808510ee0faa00ad1950009003e002801f001e1b7c1ef84c9009e1ffa007c0150992013c0074015800a30f429c85350036130c029878528f6471c3368826801f001400f805d0dbe035a005c013000b003c005804b0009003e007803b01d1003e097800b000a003c08886610fb24a6c05f8131237e0052007c00b000a0e34198812700aa0094063400b8122002c9cd80310221002e048806b0ff21e7c005804300c1002e048800b000a0024010400b800a01bc002804500424734010848d001e002c0028045005a522a037c027124500c6035800b016600c42ff81370bee06fa035c10d001634941c94061871a044202cc0491b8d010e7b9804280ab1a343a98713238a071c3f0400f81d6003c8e84031806204e402a939b00f9015609c9404806304e49cd80c88043002c032808f00d5007606991d6802f126433086b4800b00c4002805900aa008400e87f9256a1c6c3af83212376018400b80f080c300748dd871d0f1e1fe495a871b0ebe0c8403091b5002e050a030c01701910166002801d00b2035202ac005003a0154030805980b202b2030c055012a00c202ac0050062007406a813300c20202002c021003a001400580430ad202a2018c10d003a1a3439f80311c6a002a018c01d0d1a1cfc3fc879f021a0474a8c80e900fa010c7b980308043008403780e90366007402a406f804200ee00e91c302190086010803b01aa0c841c68061059a03c2030c38d003a171a01dc01d007601563fc875b0bfe0f2c1e9800b1d96165c09e886f008604c40688129006100ee00e803b00aa002c026848d003a026202ac00500a900ee1e5803b23760166a3c811080770904a2c813a80430f2c0108059011a0184037801d007501be0a0800f1c12032201dc03b00dd0236046805880c3042c075801d11ce32d4005824128b1016601080f101860184034800500b2002a030c01d0e361d7c10093588043007401080d5013a030a010c01d00c21c4c3c580950042245c0884095803a45d42ff801d012901862ff801d00c245d404ac11f071a04dc0df4061803a00840568713000a471400582490669016607881b3013e030a01ec25f0b9900c6018803d00b219d201dc11f01550026022802d09f6022426283d700c200eca33800880df51e4063406b801646640214061821215044848380806f275c50280e50bc90086067811f01a900460108a15002100861e58021006e002c021809101b900de124800a8043001400891bf185651eca2f9201004201bc2de861b00d500860088021045a4c7401b8061074244fa035c56d01363032008c011027a01ac008813d07ba1714005401180220f2c04a84bb0146029c0e980b923ee18e42e285f7018214e4491948b143d03064dd926d23a206a485140b983a617145a540a78026025419b80a716a20c7c12f82391385029e9658281290d028e04a80110002004c19b806b00ca2f7c3708b5111da51ac4f9892314a9025665e809500220f2c009948d014e028c55a80b58492015a053c5c514fd028e2e28997040200a48e84095802232f455b8013157a17dc540948d26ba2662044c045005a131a008c48d002240e43368089000a022e035806515790226002806b00ca076c5a84087809238aa03cc41300f101fe209811880f7104c08b40778832022203ac41d011101c6211808880d7172c04440658ba2022202dc4150111012626f8088808f139404440418a120672004c527001100ee2958008806b14cc004402d8a620022013c68b001100960098114803b17cc021401591f204c41cf87d8801f040c10080e880030094007802523d600644a5861b01ea000421e816f08964112000c019000201f48ca81632402471c31e84c90c06001c8f58013003a28fc00a8a30803b01940878aa4800347ac07a919502ae009400c894b000200741fa8089091a009c76288f70056167c7dc84cf210d00ae88d84cf1f99009e448859f1faa133c8a6401d81ea004c90091eb004a04fc00c894b232a055c0b191c70c7a1324000861b004e0074010802d11ee270413d9084803b444405a91408003004c90091eb004a04fc4a5919502c6471c31e84c9004e055c30d800715be00ac000859f003a2242000c3f707f201ac01a90db1fa6427c7d48f6305d2079412e80ff008203840004035899e00747ea402b8c7a132432a8603005600d489e8fa5095e11343ec4035803a00b64e7827b212900ae894908f04f6433a013c48d01120fd441885cb012a44a200ec35f18c5006601291eb001e009c00c800715be471c31e9201091a104c8ca81630992009409f91eb0026) (q (ReplayFast.packedGroup 6 0x60008a9c800f001400c40038002001c001848d03660f4c03e8055000206cc00280351695001e00380030bee0014017803b00362a02003c001000606cc0268005001e2d2c00f84d7169a004400989b727f6001a009c001277a06ca008cb4d1436041c056400f800600040d9804d006a01f2001c00516a20004017805d036601b4011803b011a000c5a44005805e002c008800f070600140e4859914fe097c009868f00d208e40968d66802700040e48011000a003c00581b3002601440258b488027004400780050392002c53f825f0b32004c02983830bfe001c246812d14924272009c001070606cc2ff8007025a03140288b49011a011ca2e400f801600040078005036607244dc811f244e1cd4000831f03661664033801d002d003e00281c900290016005802f002600440e4800f0042001432f802f0706085429b86a503b6202c8f7874b012e29b2007c02f002607242cc800f0162265c18f800512a5003e01780110392197c002800f0002001c54d8ab50d4a1f6440587a1188a116c01a8aa48027000400981c9004a47bc38d9227005e002c0144025800a002c0e4880b26fa00bc98d8aa4803b15ac5a940118016007400880050cbe07240178a050bd229b200ac00b0029007600581c9002200560178a7e802300140e4831f04be254c0058a831439003e18f8391007900362fb87d8800f009c0074003817a01f2000c02f001a0044000806f0472013c10f85f7000a5222000c003001a000402d839d0a962924044800700560046006805b0006152c0008a490112013c00e839d00fa0ff40c6800500f209bc092830f13b50006006805b0002013c037839d002a011404484c502360f2c0088239043e00941b14015801a013c037839d00220ff411c821f093a17dc04188d30f7245a400a931a8023016c000805f223e18f400884c4801b010402f805d006e000431e84c50006152c1ce882b0022447c1fe8965009244f2001c00302b2003401680590a6a158c019805f0c7a017441a8c3d12ca004481680630fda263428d8f59034a401a016c003091a0562006c00302b2016403d4003801600b40018031073a063484c803900b201c400681eb00223b0488d8075222100e60568aa3177202442b380a5057d000e1ce803100b60004256805f0c7a5034262800700ee004421c911b1f9a3b04812807f01c607743cc804324b6000a018c39d0072016c000802b000e00c2015c05b0002017c31e84c5085600440154039873a0104000805f0c7a017426284c7006e004401c402b8056444201cd111000e00aa006c1eb001900ce02c8fa10102128c41a4023802a180c011805d003e00ec03680a109ae010401c803300fa06cc0268499236a1e3c980862d0ad234dc5a64039804600ec00f804100ba01b405080150c0600cc5a4807d036602bc01a40338722017418f83f10bde187c18783a90ec21d148dc825b0b7a1e040394023802a00140118beb000a2d442f983f0804700542fb8410803701941f886af16ad0056002801500332af455f803b156a007c0208aa5153617cca3c4015800a002412480150116317200ac18d0bee123455b947900ae2a741e5806a801300ec00f804100ba01b4124806500364e8c0268ab9155206e40f14005805e024430280050016171455f400580160244302860b0c1a1664301809300a60024002887709120182002c015011e014c2468005153e2aa455c84d9142d0056047806d0c72014c00a80010032008c1d2400980da18e431e80530b32180c0198001098e01ec00380790012008c830905d201a3ed474080e3099e044a011c00b04a617fc05b803e8013014c000806d0c7a131c005848d010e102c0038a05001206c452480228067180c0058599006600e404a8249157d00e6029800b10ee249c042403380a609b40198039010b00140424093801602442cc9099073a024c1298a0520ba259482b4093873a166484c8093012218142ff929303ea0e34538406b80b601ac00094a8812b40f42d1905c812700bc048859929e9024612f8091063e0cdc302932b0cbe0d04360881125e201f2048c31f0722270a03dc077000200c601884c6800f053c003406980d2001a03cc163000d01de0af8006806b1364539402183b6265a00ac007008200042178364800f00bc003400f806a01da003c00f002a014c03d802100161604048825310ee227c00a800b00f20c6420690cb000d024603d80210b02230a033c07d00ce0632047c26d04de00cc17d408d815e06ca00cc481000209642a184a30989001600c8004810f523400240818246001203dc943000901e605d800480ef364c0024071819a0012037c4f3000901b68ea800480d747dc0024069a5b20012030c7bf0009017e8e3800480bb19ac002405b89f2001202cc4f50009015637e800480a71414002404f8de20012025c4d900f9010e03c86d700f5010627e8004806f000490384b4806343dc002402d942a0012009c02d005e00dc03481b30402004c04380590f5a1edc2f791690ece4c6c30181b304024f941d6401380d200140d988ed00262a6c8ea866b006100eea4f8004806f00dc0ed81b2806f00140178013293e2a6c018c1c9153900be8f58004805b00b40498004805b00b403481b3005e074c54a402f9dbe0012016c005036608040168a950cda2e548ea85f100ca) (ReplayFast.packedGroup 2 0xb000200bc001802300da19540064003805e000c00580068007002c0ed80028003002c000802f000e0c7c001802300210006000800303b600bc004400180060014007802f03b60002007c02f0006008c0078007063e0046a16886b04e6254a007c04d0169)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37817 : (runProg 6 (evenMask 217) (s37817,get4 s37817 0) p37817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h46 h47 h63 h64 h76 h84 h90 h93 h96 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R Z7367 u47 47),(R u1 Z4 1)⟩,⟨Z774,(R Z5209 u96 96),Z774,Z774⟩,⟨Z1790,Z5970,Z1790,Z1790⟩,⟨(R u126 Z2816 126),(R Z6666 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z194,Z4350,(R (R Z7595 u28 28) u116 116),Z194⟩,⟨(R u20 Z983 20),(R Z5438 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2021 71),Z6116,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6804 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R (R Z7767 u28 28) u47 47),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5566 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2286 76),(R Z6286 u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3454,(R Z6899 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z606,(R Z4923 u93 93),Z606,Z606⟩,⟨(R (R Z1472 u30 30) u61 61),Z5693,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2581 u58 58),Z6452,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3671,Z7069,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4071 u96 96),(R Z7447 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R (R Z5243 u96 96) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,Z6002,Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z6717,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4390 u93 93),(R (R Z7630 u47 47) u116 116),(R Z295 u102 102)⟩,⟨(R Z1072 u117 117),Z5471,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2115 121),(R Z6158 u47 47),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6829 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u26 Z460 26),Z4584,(R Z7795 u47 47),(R u26 Z460 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5594 u96 96) u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2336,Z6326,Z2336,Z2336⟩,⟨Z3522,(R Z6936 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z652,(R Z4969 u93 93),Z652,Z652⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5768,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2629,(R Z6522 u47 47),Z2629,Z2629⟩,⟨Z3735,Z7154,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,Z7506,(R u1 Z40 1)⟩,⟨Z864,(R Z5280 u107 107),Z864,Z864⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z6744,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4422 u96 96),(R Z7688 u28 28),(R u71 Z320 71)⟩,⟨Z1103,(R Z5499 u117 117),Z1103,Z1103⟩,⟨Z2177,(R Z6194 u28 28),Z2177,Z2177⟩,⟨Z3339,(R Z6854 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z520 76),Z4630,(R (R Z7830 u47 47) u116 116),(R u76 Z520 76)⟩,⟨(R Z1363 u28 28),(R Z5626 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u107 107),Z6366,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3572,Z6976,Z3572,Z3572⟩⟩,⟨⟨Z690,Z4992,Z690,Z690⟩,⟨(R u65 Z1700 65),(R Z5802 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z6566 u28 28),Z2668,Z2668⟩,⟨Z3782,Z7239,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z87,(R Z4240 u117 117),(R Z7562 u116 116),Z87⟩,⟨Z943,(R (R Z5418 u93 93) u96 96),Z943,Z943⟩,⟨(R u38 Z1943 38),Z6078,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6779,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4463 u96 96),(R Z7735 u28 28),(R u7 Z337 7)⟩,⟨Z1128,(R (R Z5528 u93 93) u117 117),Z1128,Z1128⟩,⟨Z2248,Z6240,Z2248,Z2248⟩,⟨Z3388,(R (R Z6881 u47 47) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z585 76),Z4668,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1386,Z5666,Z1386,Z1386⟩,⟨(R u104 Z2498 104),Z6408,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3616,(R Z7031 u47 47),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z716 7),(R Z5024 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R Z5839 u117 117),Z1754,Z1754⟩,⟨Z2735,(R Z6618 u47 47),Z2735,Z2735⟩,⟨Z3837,Z7299,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7393 u116 116),(R u1 Z12 1)⟩,⟨Z782,(R (R Z5222 u93 93) u96 96),Z782,Z782⟩,⟨(R Z1813 u107 107),Z5978,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 Z2839 63),(R Z6692 u47 47),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4362,(R Z7602 u47 47),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5445 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6124,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6809,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4560,(R Z7773 u47 47),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5572 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z6296,Z2295,Z2295⟩,⟨Z3470,Z6919,Z3470,Z3470⟩⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨Z1554,Z5700,Z1554,Z1554⟩,⟨(R Z2586 u58 58),Z6470,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3708,Z7074,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4086 u107 107),(R Z7466 u116 116),(R u65 Z28 65)⟩,⟨(R u1 Z828 1),Z5252,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1839 u40 40),Z6014,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2946 57),Z6723,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4399 u93 93),(R Z7645 u28 28),(R u7 Z302 7)⟩,⟨Z1076,(R (R Z5477 u107 107) u117 117),Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z6166,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6835,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,(R Z4598 u107 107),(R Z7801 u116 116),Z473⟩,⟨(R u121 Z1276 121),(R Z5610 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,(R Z6340 u47 47),Z2345,Z2345⟩,⟨Z3530,Z6940,Z3530,Z3530⟩⟩,⟨⟨Z663,(R Z4973 u93 93),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5774,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2637,Z6532,Z2637,Z2637⟩,⟨Z3741,(R Z7168 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4204 u96 96),Z7516,(R u1 Z44 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z5288 u117 117),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u38 Z1879 38),Z6048,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2962 121),Z6757,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4439 u96 96),Z7701,(R u71 Z325 71)⟩,⟨Z1112,(R (R (R Z5512 u93 93) u96 96) u107 107),Z1112,Z1112⟩,⟨Z2186,Z6206,Z2186,Z2186⟩,⟨Z3353,(R Z6860 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R Z545 u107 107),(R Z4636 u117 117),(R (R Z7840 u47 47) u116 116),(R Z545 u107 107)⟩,⟨Z1369,(R Z5632 u96 96),Z1369,Z1369⟩,⟨(R (R Z2453 u107 107) u127 127),Z6376,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3589,(R Z6992 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z695,(R Z4998 u117 117),Z695,Z695⟩,⟨Z1706,(R Z5809 u107 107),Z1706,Z1706⟩,⟨(R u20 Z2675 20),Z6574,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3799,(R (R Z7255 u28 28) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4316 u93 93),(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R Z5423 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z6092 u47 47),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u57 Z3034 57),Z6786,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4476,(R Z7740 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5545 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,Z6252,Z2256,Z2256⟩,⟨Z3415,Z6886,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z589 76),(R Z4680 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1390,(R Z5673 u107 107),Z1390,Z1390⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7050 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z736 71),(R Z5032 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1761 u102 102),(R Z5848 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2743 u61 61),Z6632,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3859,Z7314,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R Z7413 u28 28),(R u1 Z16 1)⟩,⟨(R u76 Z791 76),(R Z5230 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1817 u107 107),Z5986,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2857 120),(R (R Z6702 u47 47) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4374 u93 93),Z7612,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z5450 u117 117),Z1032,Z1032⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6134,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z3198 126),(R Z6815 u47 47),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4567,(R Z7780 u116 116),(R u65 Z427 65)⟩,⟨(R u20 Z1187 20),(R Z5579 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6308,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3501,Z6924,Z3501,Z3501⟩⟩,⟨⟨Z629,Z4956,Z629,Z629⟩,⟨(R u63 Z1560 63),(R Z5755 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2608 u116 116),(R Z6486 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3715,Z7081,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R Z7484 u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z5268 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1849 104),(R Z6022 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2950 121),(R Z6729 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4404 u93 93),Z7656,(R u7 Z308 7)⟩,⟨Z1088,Z5483,Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z6174,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,(R Z6844 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z484,(R Z4604 u107 107),(R (R Z7815 u47 47) u116 116),Z484⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5615 u96 96),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z6350,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,Z6953,Z3545,Z3545⟩⟩,⟨⟨Z679,(R Z4979 u96 96),Z679,Z679⟩,⟨(R u1 Z1663 1),Z5781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6542 u28 28),Z2658,Z2658⟩,⟨Z3760,(R Z7185 u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4219 u107 107),(R Z7524 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5294 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),Z6056,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4448 u96 96),Z7712,(R u71 Z329 71)⟩,⟨Z1118,(R (R Z5516 u93 93) u96 96),Z1118,Z1118⟩,⟨Z2204,(R Z6222 u47 47),Z2204,Z2204⟩,⟨Z3373,(R Z6866 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z576 76),Z4651,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1374,(R Z5638 u96 96),Z1374,Z1374⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R Z6390 u47 47),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3595,Z7003,Z3595,Z3595⟩⟩,⟨⟨Z701,Z5014,Z701,Z701⟩,⟨Z1726,Z5821,Z1726,Z1726⟩,⟨(R u20 Z2682 20),Z6588,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3809,(R Z7287 u47 47),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4322,(R Z7585 u47 47),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R Z5427 u93 93) u117 117),Z969,Z969⟩,⟨(R u7 Z1996 7),Z6100,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6793,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4490,(R (R Z7751 u28 28) u47 47),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R Z5553 u93 93) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2266 u12 12),Z6260,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3427,Z6890,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z593 76),(R Z4694 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),(R Z5678 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7058 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z5864 u117 117),Z1765,Z1765⟩,⟨(R u62 Z2777 62),(R Z6646 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,(R Z7333 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4055,(R Z7421 u116 116),(R u65 Z20 65)⟩,⟨(R u76 Z802 76),(R (R Z5238 u96 96) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1822,Z5994,Z1822,Z1822⟩,⟨(R u120 Z2908 120),(R Z6712 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z268,(R Z4384 u93 93),(R Z7621 u116 116),Z268⟩,⟨Z1046,Z5466,Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z6144,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),Z6822,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,Z4572,(R Z7791 u47 47),Z436⟩,⟨(R u120 Z1224 120),(R Z5590 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2323,Z6316,Z2323,Z2323⟩,⟨Z3512,(R Z6929 u47 47),Z3512,Z3512⟩⟩,⟨⟨Z647,Z4961,Z647,Z647⟩,⟨Z1574,Z5761,Z1574,Z1574⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,⟨Z3725,(R Z7105 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4107 u117 117),Z7495,(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z5273 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1857 104),Z6030,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2954 121),Z6735,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4408 u93 93) u117 117),(R Z7675 u47 47),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R Z5490 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6182,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,Z6849,Z3325,Z3325⟩⟩,⟨⟨(R Z515 u12 12),(R Z4616 u107 107),Z7822,(R Z515 u12 12)⟩,⟨Z1353,(R (R Z5620 u96 96) u107 107),Z1353,Z1353⟩,⟨(R u126 Z2393 126),Z6358,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,Z6964,Z3566,Z3566⟩⟩,⟨⟨Z684,(R Z4985 u96 96),Z684,Z684⟩,⟨(R u65 Z1692 65),(R Z5796 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),(R (R Z6558 u28 28) u47 47),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3775,Z7218,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4232,Z7538,(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5301,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z6068,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),Z6772,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4453 u96 96) u117 117),(R Z7727 u47 47),(R u71 Z333 71)⟩,⟨Z1124,(R (R Z5523 u93 93) u107 107),Z1124,Z1124⟩,⟨Z2243,Z6232,Z2243,Z2243⟩,⟨Z3382,(R Z6871 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z581 76),(R Z4659 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1378,(R Z5645 u96 96),Z1378,Z1378⟩,⟨Z2487,Z6398,Z2487,Z2487⟩,⟨Z3611,(R Z7020 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z705,Z5019,Z705,Z705⟩,⟨Z1741,(R Z5828 u117 117),Z1741,Z1741⟩,⟨Z2723,Z6600,Z2723,Z2723⟩,⟨Z3825,Z7294,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4342,(R Z7590 u28 28),(R Z163 u12 12)⟩,⟨(R u20 Z976 20),(R (R Z5434 u96 96) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6108,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6797,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4495,(R (R Z7757 u28 28) u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1158 71),(R Z5560 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2282,Z6272,Z2282,Z2282⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z597 76),Z4703,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1461,Z5687,Z1461,Z1461⟩,⟨Z2564,(R Z6442 u116 116),Z2564,Z2564⟩,⟨Z3651,Z7062,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),(R Z5047 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1782,Z5962,Z1782,Z1782⟩,⟨(R u62 Z2790 62),Z6658,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,(R Z7355 u28 28),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,Z7379,(R u1 Z5 1)⟩,⟨Z778,Z5210,Z778,Z778⟩,⟨Z1791,Z5972,Z1791,Z1791⟩,⟨Z2825,(R Z6668 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4351,(R Z7596 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z986 20),(R (R Z5439 u96 96) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2022 71),Z6118,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6806,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4508,(R (R Z7768 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5567 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2287 76),(R Z6288 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3456,Z6900,Z3456,Z3456⟩⟩,⟨⟨Z609,Z4925,Z609,Z609⟩,⟨(R u126 Z1546 126),(R Z5694 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2582 u58 58),(R Z6454 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3675,Z7070,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4074,(R (R Z7451 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z5245 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z6004,Z1833,Z1833⟩,⟨(R u57 Z2940 57),Z6718,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4391 u93 93),(R Z7631 u47 47),(R Z296 u102 102)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5474 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z6160 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3229 63),Z6830,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4592 u107 107),(R Z7796 u116 116),(R Z462 u12 12)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5596 u96 96),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2339,Z6328,Z2339,Z2339⟩,⟨Z3524,Z6937,Z3524,Z3524⟩⟩,⟨⟨Z653,(R (R Z4970 u93 93) u107 107),Z653,Z653⟩,⟨(R (R Z1604 u96 96) u127 127),Z5769,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2632,(R Z6524 u47 47),Z2632,Z2632⟩,⟨Z3737,(R Z7155 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4195,(R Z7509 u47 47),(R u1 Z41 1)⟩,⟨(R u26 (R u20 Z866 20) 26),(R Z5283 u107 107),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u38 Z1873 38),Z6042,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z2959 121),(R Z6745 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4424 u96 96),(R Z7691 u28 28),(R u71 Z321 71)⟩,⟨Z1105,Z5501,Z1105,Z1105⟩,⟨Z2180,(R Z6196 u28 28),Z2180,Z2180⟩,⟨Z3341,Z6855,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z522 76),Z4631,(R Z7831 u47 47),(R u76 Z522 76)⟩,⟨(R Z1364 u28 28),(R Z5627 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6368,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3574,(R Z6979 u47 47),Z3574,Z3574⟩⟩,⟨⟨Z691,(R Z4993 u107 107),Z691,Z691⟩,⟨(R u65 Z1701 65),(R (R Z5803 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,(R Z6568 u28 28),Z2669,Z2669⟩,⟨Z3787,(R Z7245 u47 47),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z88,Z4248,(R (R Z7564 u47 47) u116 116),Z88⟩,⟨Z954,(R Z5419 u93 93),Z954,Z954⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6080,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6780,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4464 u96 96),(R Z7737 u28 28),(R u7 Z339 7)⟩,⟨Z1129,(R Z5530 u93 93),Z1129,Z1129⟩,⟨Z2250,Z6242,Z2250,Z2250⟩,⟨Z3390,(R Z6883 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z586 76),Z4675,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1387,Z5667,Z1387,Z1387⟩,⟨(R Z2503 u128 128),(R Z6410 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3617,(R Z7032 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5025 u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z5841,Z1758,Z1758⟩,⟨Z2738,(R Z6620 u47 47),Z2738,Z2738⟩,⟨Z3840,Z7300,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,Z7398,(R u1 Z13 1)⟩,⟨(R Z783 u12 12),(R Z5223 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1814,Z5980,Z1814,Z1814⟩,⟨(R u63 Z2842 63),(R Z6694 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4364,(R Z7603 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),Z5447,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6126,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6811,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4562,(R Z7774 u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R (R Z5573 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2313,Z6298,Z2313,Z2313⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩,⟨⟨Z623,(R Z4952 u93 93),Z623,Z623⟩,⟨Z1555,(R Z5703 u117 117),Z1555,Z1555⟩,⟨Z2596,Z6472,Z2596,Z2596⟩,⟨Z3710,Z7075,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4088 u107 107),(R Z7471 u47 47),(R u65 Z29 65)⟩,⟨(R u1 Z830 1),Z5253,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1845 104),Z6016,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2947 57),Z6724,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4400 u93 93),(R Z7646 u28 28),(R u7 Z303 7)⟩,⟨Z1077,(R Z5479 u107 107),Z1077,Z1077⟩,⟨(R Z2131 u107 107),Z6168,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z6836 u47 47),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4600 u107 107),(R Z7806 u116 116),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R Z5611 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,(R Z6342 u116 116),Z2346,Z2346⟩,⟨Z3531,Z6942,Z3531,Z3531⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4974 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5775 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2652,(R Z6534 u28 28),Z2652,Z2652⟩,⟨Z3756,(R (R Z7170 u47 47) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R Z7520 u116 116),(R u1 Z45 1)⟩,⟨(R u26 Z882 26),Z5290,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1885,Z6050,Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z6758,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4442 u96 96),(R Z7703 u116 116),(R u71 Z326 71)⟩,⟨Z1113,(R (R Z5513 u93 93) u96 96),Z1113,Z1113⟩,⟨Z2187,Z6208,Z2187,Z2187⟩,⟨Z3355,(R Z6861 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z573 76),Z4642,(R Z7842 u116 116),(R u76 Z573 76)⟩,⟨Z1370,(R Z5633 u96 96),Z1370,Z1370⟩,⟨Z2454,Z6378,Z2454,Z2454⟩,⟨Z3591,(R Z6995 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z696,Z5000,Z696,Z696⟩,⟨Z1712,(R (R Z5812 u107 107) u117 117),Z1712,Z1712⟩,⟨(R u20 Z2676 20),Z6576,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3801,(R Z7262 u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4318 u96 96),Z7579,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5424 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z6094 u116 116),Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z6789,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u107 107),(R (R Z7745 u28 28) u47 47),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2259,(R Z6254 u28 28),Z2259,Z2259⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z590 76),Z4686,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1391,(R Z5674 u107 107),Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z6422,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z7054,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z739 71),Z5034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1762,(R Z5853 u117 117),Z1762,Z1762⟩,⟨(R Z2744 u61 61),Z6638,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3860,Z7320,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3939 u107 107),Z7414,(R u1 Z17 1)⟩,⟨(R u76 Z795 76),(R (R Z5231 u93 93) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1818,Z5988,Z1818,Z1818⟩,⟨(R u120 Z2858 120),(R (R Z6704 u47 47) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z247,(R Z4375 u93 93),Z7614,Z247⟩,⟨Z1038,Z5452,Z1038,Z1038⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6136,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3199 126),(R Z6816 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4568,Z7781,(R u65 Z428 65)⟩,⟨(R u20 Z1193 20),(R (R Z5582 u93 93) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6310 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z6925,Z3503,Z3503⟩⟩,⟨⟨Z632,(R Z4957 u107 107),Z632,Z632⟩,⟨(R u63 Z1562 63),(R Z5756 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2610 u116 116),(R Z6488 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3716,Z7096,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4102,Z7490,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z5270,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1851 104),(R Z6024 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2951 121),Z6731,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4405 u93 93) u117 117),(R Z7657 u47 47),(R u7 Z309 7)⟩,⟨Z1089,Z5486,Z1089,Z1089⟩,⟨(R (R Z2159 u46 46) u58 58),Z6176,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3322,(R (R Z6845 u28 28) u47 47),Z3322,Z3322⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4607 u107 107) u117 117),(R Z7817 u116 116),(R Z491 u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5617 u96 96) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2384 126),Z6352,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3550,(R Z6957 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z680,(R (R Z4982 u96 96) u107 107),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5784 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,(R Z6544 u28 28),Z2659,Z2659⟩,⟨Z3762,(R Z7199 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4223,(R (R Z7528 u28 28) u47 47),(R u65 Z65 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5296,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6060,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6764,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4450 u96 96),Z7714,(R u71 Z330 71)⟩,⟨Z1119,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1119,Z1119⟩,⟨(R Z2210 u47 47),(R Z6224 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3375,(R Z6867 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z577 76),Z4654,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1375,(R (R Z5639 u96 96) u117 117),Z1375,Z1375⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6392 u47 47),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3596,(R Z7007 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z702,Z5015,Z702,Z702⟩,⟨(R u38 Z1729 38),Z5823,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u20 Z2686 20),(R Z6592 u47 47),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3820,(R Z7288 u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4330,(R Z7586 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z971 20),(R Z5429 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6102,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3071,Z6794,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),Z4491,(R (R Z7752 u28 28) u116 116),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5554 u93 93) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,Z6262,Z2279,Z2279⟩,⟨Z3428,(R Z6891 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z594 76),(R Z4695 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5681,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2547 121),Z6434,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7059,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),Z5042,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z5954,Z1771,Z1771⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6648 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3864,Z7334,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4063,Z7435,(R u65 Z21 65)⟩,⟨(R Z808 u96 96),(R Z5240 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1826,Z5996,Z1826,Z1826⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6713,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z287,(R (R Z4386 u93 93) u107 107),Z7622,Z287⟩,⟨Z1047,Z5467,Z1047,Z1047⟩,⟨(R u57 Z2089 57),Z6146,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z6823,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R Z4575 u117 117),(R Z7792 u116 116),Z440⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5591 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2325,Z6318,Z2325,Z2325⟩,⟨Z3517,Z6932,Z3517,Z3517⟩⟩,⟨⟨(R Z649 u93 93),(R Z4962 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5762,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2619,Z6508,Z2619,Z2619⟩,⟨Z3729,(R Z7126 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u117 117),(R Z7498 u47 47),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z5275,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,Z6032,Z1859,Z1859⟩,⟨(R u121 Z2955 121),Z6737,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4414 u93 93),(R Z7676 u116 116),(R u7 Z317 7)⟩,⟨(R Z1098 u30 30),Z5492,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2164,Z6184,Z2164,Z2164⟩,⟨Z3326,Z6850,Z3326,Z3326⟩⟩,⟨⟨(R Z517 u12 12),Z4623,(R Z7827 u47 47),(R Z517 u12 12)⟩,⟨Z1355,(R (R (R Z5621 u96 96) u107 107) u117 117),Z1355,Z1355⟩,⟨(R Z2396 u102 102),Z6360,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3568,Z6965,Z3568,Z3568⟩⟩,⟨⟨Z686,(R Z4986 u96 96),Z686,Z686⟩,⟨(R u65 Z1694 65),(R Z5797 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),(R (R Z6560 u28 28) u47 47),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3776,Z7220,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4234,(R Z7544 u116 116),(R u65 Z69 65)⟩,⟨Z917,(R Z5303 u117 117),Z917,Z917⟩,⟨(R u38 Z1930 38),Z6070,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z3021 57),Z6775,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R (R Z4455 u96 96) u117 117),(R Z7728 u116 116),Z334⟩,⟨Z1125,(R Z5525 u93 93),Z1125,Z1125⟩,⟨Z2244,Z6234,Z2244,Z2244⟩,⟨Z3384,(R Z6872 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z582 76),(R Z4660 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1379,(R (R Z5648 u96 96) u117 117),Z1379,Z1379⟩,⟨(R u104 Z2489 104),Z6400,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3613,(R Z7024 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),(R Z5021 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z5830,Z1746,Z1746⟩,⟨Z2729,Z6602,Z2729,Z2729⟩,⟨Z3830,Z7295,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4343,(R Z7591 u28 28),(R u76 Z182 76)⟩,⟨(R u20 Z977 20),(R Z5435 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2016 71),Z6110,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6799,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4498 u117 117),(R (R Z7763 u28 28) u47 47),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1161 71),(R Z5561 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2283 76),Z6278,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z598 76),Z4704,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5688,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2567,(R Z6444 u116 116),Z2567,Z2567⟩,⟨Z3654,Z7064,Z3654,Z3654⟩⟩,⟨⟨Z754,Z5049,Z754,Z754⟩,⟨Z1787,Z5964,Z1787,Z1787⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6660,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3874,(R Z7356 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R Z7380 u47 47),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),Z5216,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1794,Z5974,Z1794,Z1794⟩,⟨(R u63 Z2836 63),Z6670,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4352,Z7598,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z989 20),(R Z5441 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2023 71),Z6120,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u128 128),Z6807,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4554 u107 107),Z7769,(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),(R (R Z5568 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2288 76),Z6292,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3458,Z6901,Z3458,Z3458⟩⟩,⟨⟨Z615,(R Z4928 u107 107),Z615,Z615⟩,⟨(R (R (R Z1547 u90 90) u93 93) u96 96),Z5696,(R (R (R Z1547 u90 90) u93 93) u96 96),(R (R (R Z1547 u90 90) u93 93) u96 96)⟩,⟨(R Z2584 u58 58),Z6460,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3677,(R Z7072 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4082,(R Z7459 u116 116),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z5248,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨(R u57 Z2941 57),Z6720,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4392 u93 93),Z7637,(R Z297 u102 102)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5475 u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z6162 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6832,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4594 u107 107),Z7799,(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),(R (R Z5608 u96 96) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2342,Z6334,Z2342,Z2342⟩,⟨Z3525,Z6938,Z3525,Z3525⟩⟩,⟨⟨Z654,(R Z4971 u93 93),Z654,Z654⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5770 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2634,(R Z6526 u116 116),Z2634,Z2634⟩,⟨Z3738,(R Z7156 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4199 u93 93),(R Z7512 u28 28),(R u1 Z42 1)⟩,⟨(R u26 (R u20 Z875 20) 26),Z5285,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u38 Z1874 38),Z6044,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z2960 121),(R Z6746 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4432 u96 96),(R (R Z7695 u28 28) u116 116),(R u71 Z322 71)⟩,⟨Z1107,(R (R Z5509 u93 93) u96 96),Z1107,Z1107⟩,⟨Z2183,Z6198,Z2183,Z2183⟩,⟨Z3351,Z6856,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z525 76),Z4632,(R Z7832 u116 116),(R u76 Z525 76)⟩,⟨(R Z1365 u28 28),(R (R Z5628 u96 96) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2451 u127 127),Z6370,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3575,Z6986,Z3575,Z3575⟩⟩,⟨⟨Z692,Z4996,Z692,Z692⟩,⟨(R u65 Z1703 65),(R Z5805 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2670 20),Z6570,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3789,(R Z7251 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4314 u93 93),(R Z7568 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5421 u93 93),Z958,Z958⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6086,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u57 Z3032 57),Z6782,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4473,(R (R Z7738 u28 28) u47 47),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5542 u93 93) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,⟨Z3412,Z6884,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z587 76),Z4676,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1388,(R Z5668 u117 117),Z1388,Z1388⟩,⟨Z2507,(R Z6412 u28 28),Z2507,Z2507⟩,⟨Z3618,(R Z7035 u47 47),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z722 7),(R Z5027 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u102 102),(R Z5843 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2740 u61 61),(R Z6622 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3854,Z7301,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R Z7409 u116 116),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),(R Z5227 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1815 u107 107),Z5982,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2843 63),(R Z6696 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4371 u93 93) u96 96),Z7604,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z5448,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6128,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z6812,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4564,Z7778,(R u65 Z422 65)⟩,⟨Z1177,(R Z5575 u93 93),Z1177,Z1177⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6300,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3472,(R Z6922 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z625,(R Z4953 u96 96),Z625,Z625⟩,⟨(R u63 Z1557 63),(R Z5753 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2605,Z6478,Z2605,Z2605⟩,⟨Z3712,Z7076,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R Z7472 u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z5254 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,(R Z6018 u47 47),Z1846,Z1846⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6727,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4402 u93 93),(R (R Z7649 u28 28) u47 47),(R u7 Z304 7)⟩,⟨Z1079,Z5481,Z1079,Z1079⟩,⟨Z2136,Z6170,Z2136,Z2136⟩,⟨Z3319,(R Z6837 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z479 76),(R Z4602 u107 107),(R Z7812 u47 47),(R u76 Z479 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5612 u96 96),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2347,(R Z6344 u116 116),Z2347,Z2347⟩,⟨Z3533,Z6946,Z3533,Z3533⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4975 u93 93) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5777,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2655,(R Z6536 u28 28),Z2655,Z2655⟩,⟨Z3758,Z7173,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4215,(R Z7522 u28 28),(R u65 Z62 65)⟩,⟨Z897,Z5292,Z897,Z897⟩,⟨Z1888,Z6052,Z1888,Z1888⟩,⟨(R u121 Z2964 121),Z6760,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4443 u96 96),Z7704,(R u71 Z327 71)⟩,⟨Z1114,(R (R Z5514 u93 93) u96 96),Z1114,Z1114⟩,⟨Z2188,Z6212,Z2188,Z2188⟩,⟨Z3359,Z6863,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z574 76),Z4644,(R (R Z7849 u47 47) u116 116),(R u76 Z574 76)⟩,⟨Z1372,(R (R Z5634 u96 96) u117 117),Z1372,Z1372⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z6380,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3593,(R Z6997 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z699,(R Z5012 u107 107),Z699,Z699⟩,⟨(R u38 Z1723 38),Z5817,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2680,Z6580,Z2680,Z2680⟩,⟨Z3806,(R Z7263 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4319 u96 96),Z7581,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R Z5425 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6096 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z6790 u47 47),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4484,(R (R Z7746 u28 28) u116 116),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5549 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2263,(R Z6256 u28 28),Z2263,Z2263⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z591 76),Z4687,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1392,(R Z5675 u107 107),Z1392,Z1392⟩,⟨(R u121 Z2535 121),Z6424,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z7055,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1763 u102 102),Z5855,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2745 u61 61),(R Z6642 u47 47),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3861,(R Z7322 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3966,Z7416,(R u1 Z18 1)⟩,⟨(R u76 Z797 76),(R Z5233 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1820,(R Z5990 u28 28),Z1820,Z1820⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6708 u47 47),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4376 u93 93),(R Z7615 u47 47),(R u38 Z265 38)⟩,⟨Z1041,(R Z5464 u107 107),Z1041,Z1041⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6138,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 Z3204 126),Z6817,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4570,Z7783,(R u65 Z430 65)⟩,⟨(R Z1206 u56 56),(R Z5588 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6312 u28 28),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩,⟨⟨Z638,Z4958,Z638,Z638⟩,⟨(R u63 Z1563 63),(R (R Z5757 u107 107) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2611,Z6492,Z2611,Z2611⟩,⟨Z3719,(R Z7097 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4103,(R Z7491 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z5271,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1853,Z6026,Z1853,Z1853⟩,⟨(R u121 Z2952 121),Z6732,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4406 u93 93) u117 117),(R Z7665 u116 116),(R u7 Z310 7)⟩,⟨Z1092,Z5488,Z1092,Z1092⟩,⟨(R Z2160 u58 58),Z6178,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3323,(R (R Z6846 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z493,(R (R Z4608 u107 107) u117 117),(R Z7820 u47 47),Z493⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5618 u96 96) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z6354,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,Z6960,Z3563,Z3563⟩⟩,⟨⟨Z681,(R Z4983 u96 96),Z681,Z681⟩,⟨(R u1 Z1672 1),(R Z5790 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),(R Z6548 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3763,(R Z7213 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4227,(R (R Z7529 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5298,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6062 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3018,Z6765,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4451 u96 96),(R Z7715 u47 47),(R u71 Z331 71)⟩,⟨Z1121,(R (R Z5519 u93 93) u96 96),Z1121,Z1121⟩,⟨(R Z2212 u47 47),(R Z6226 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3376,Z6868,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z578 76),Z4655,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1376,(R Z5641 u96 96),Z1376,Z1376⟩,⟨(R u104 Z2482 104),(R Z6394 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3609,Z7018,Z3609,Z3609⟩⟩,⟨⟨Z703,Z5016,Z703,Z703⟩,⟨Z1736,(R Z5824 u117 117),Z1736,Z1736⟩,⟨(R Z2687 u56 56),(R Z6594 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3823,(R (R Z7290 u47 47) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,Z4331,(R Z7588 u28 28),Z141⟩,⟨(R u20 Z973 20),(R Z5431 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6104,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3079,Z6795,Z3079,Z3079⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4492,(R Z7753 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1148 7),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,Z6264,Z2280,Z2280⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z595 76),(R Z4696 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1458,Z5682,Z1458,Z1458⟩,⟨(R u121 Z2548 121),Z6436,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7060,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),(R Z5043 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,Z5956,Z1773,Z1773⟩,⟨(R u62 Z2781 62),Z6650,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,Z7337,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4067 u93 93),(R Z7442 u116 116),(R u65 Z22 65)⟩,⟨Z811,(R Z5241 u96 96),Z811,Z811⟩,⟨Z1827,Z5998,Z1827,Z1827⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6715,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z290,(R (R Z4387 u93 93) u107 107),(R Z7627 u47 47),Z290⟩,⟨Z1049,Z5468,Z1049,Z1049⟩,⟨(R u57 Z2095 57),Z6148,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),(R Z6826 u47 47),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4576 u117 117),Z7793,(R u26 Z450 26)⟩,⟨Z1235,(R Z5592 u96 96),Z1235,Z1235⟩,⟨Z2332,Z6322,Z2332,Z2332⟩,⟨Z3519,Z6933,Z3519,Z3519⟩⟩,⟨⟨(R Z650 u93 93),Z4964,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5764 u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2620,Z6512,Z2620,Z2620⟩,⟨Z3732,(R (R Z7135 u28 28) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R Z7499 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z5278 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1862 104),Z6034,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2956 121),(R Z6738 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4415 u93 93),(R Z7683 u116 116),(R u71 Z318 71)⟩,⟨(R Z1101 u30 30),Z5494,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2171,Z6188,Z2171,Z2171⟩,⟨Z3333,Z6852,Z3333,Z3333⟩⟩,⟨⟨(R Z518 u12 12),Z4624,(R Z7828 u116 116),(R Z518 u12 12)⟩,⟨Z1358,(R (R Z5623 u96 96) u107 107),Z1358,Z1358⟩,⟨Z2431,(R Z6362 u28 28),Z2431,Z2431⟩,⟨Z3569,(R Z6968 u47 47),Z3569,Z3569⟩⟩,⟨⟨Z687,(R (R Z4987 u96 96) u117 117),Z687,Z687⟩,⟨(R u65 Z1695 65),(R (R Z5798 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3778,(R Z7224 u47 47),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4235,(R Z7550 u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z921 20),Z5305,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u38 Z1931 38),Z6074,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3022 57),(R Z6776 u47 47),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4456 u96 96) u117 117),(R Z7733 u28 28),(R u7 Z335 7)⟩,⟨Z1126,(R Z5526 u93 93),Z1126,Z1126⟩,⟨Z2245,Z6236,Z2245,Z2245⟩,⟨Z3385,(R Z6878 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z583 76),Z4666,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1381,(R Z5663 u107 107),Z1381,Z1381⟩,⟨(R u104 Z2491 104),Z6404,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3614,(R Z7025 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z710 7),(R Z5022 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R Z5833 u117 117),Z1752,Z1752⟩,⟨Z2731,Z6608,Z2731,Z2731⟩,⟨Z3833,(R Z7297 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4347,(R Z7593 u28 28),(R u76 Z185 76)⟩,⟨(R u20 Z980 20),(R Z5436 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2018 71),Z6112,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6800,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4499 u117 117),(R (R Z7764 u28 28) u116 116),Z387⟩,⟨(R u71 Z1163 71),(R (R Z5562 u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2284 76),Z6280,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3446,Z6897,Z3446,Z3446⟩⟩,⟨⟨Z599,(R Z4715 u117 117),Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5689 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2576,Z6446,Z2576,Z2576⟩,⟨Z3656,Z7067,Z3656,Z3656⟩⟩,⟨⟨Z758,(R Z5052 u117 117),Z758,Z758⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6662 u47 47),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3875,(R (R Z7360 u28 28) u116 116),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R Z7381 u116 116),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),Z5217,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1797,Z5976,Z1797,Z1797⟩,⟨Z2837,Z6672,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4356 u117 117),Z7601,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u20 Z991 20) u28 28),Z5444,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u104 Z2061 104),Z6122,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3121 u116 116),(R Z6808 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4556 u107 107),Z7772,(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5570 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2289 u107 107),Z6294,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3469,Z6918,Z3469,Z3469⟩⟩,⟨⟨Z620,Z4931,Z620,Z620⟩,⟨Z1553,(R Z5698 u117 117),Z1553,Z1553⟩,⟨(R Z2585 u58 58),Z6468,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3707,Z7073,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4084,Z7461,(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R Z5249 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1838,Z6008,Z1838,Z1838⟩,⟨(R u57 Z2945 57),Z6722,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4396 u93 93),(R Z7643 u28 28),(R Z298 u102 102)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5476 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),(R Z6164 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6833,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4596 u107 107),(R Z7800 u47 47),(R u76 Z470 76)⟩,⟨(R u57 Z1254 57),(R Z5609 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2344,(R Z6338 u47 47),Z2344,Z2344⟩,⟨Z3527,Z6939,Z3527,Z3527⟩⟩,⟨⟨Z657,(R Z4972 u93 93),Z657,Z657⟩,⟨Z1614,Z5772,Z1614,Z1614⟩,⟨Z2635,(R Z6528 u116 116),Z2635,Z2635⟩,⟨Z3739,(R Z7167 u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4203 u96 96),Z7515,(R u1 Z43 1)⟩,⟨(R u20 Z877 20),Z5287,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u38 Z1876 38),Z6046,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2961 121),Z6755,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4434 u96 96) u107 107),Z7698,(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5511 u93 93) u96 96),Z1108,Z1108⟩,⟨Z2185,Z6200,Z2185,Z2185⟩,⟨Z3352,Z6859,Z3352,Z3352⟩⟩,⟨⟨Z531,(R Z4635 u117 117),(R Z7837 u47 47),Z531⟩,⟨Z1368,(R Z5630 u96 96),Z1368,Z1368⟩,⟨(R (R Z2452 u107 107) u127 127),Z6374,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3579,(R Z6990 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z693,Z4997,Z693,Z693⟩,⟨(R u65 Z1704 65),(R (R Z5807 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z6572,Z2674,Z2674⟩,⟨Z3792,(R (R Z7254 u28 28) u47 47),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4315 u93 93),(R Z7575 u47 47),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R (R Z5422 u93 93) u107 107),Z961,Z961⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6090 u47 47),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z3033 57),Z6785,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4474,(R (R Z7739 u28 28) u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5544 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,Z6248,Z2254,Z2254⟩,⟨Z3413,Z6885,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z588 76),(R Z4679 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1389,Z5670,Z1389,Z1389⟩,⟨(R u57 Z2509 57),Z6416,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7037,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z733 71),Z5030,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1760 u102 102),Z5845,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2741 u61 61),Z6626,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3858,Z7303,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,Z7412,(R u1 Z15 1)⟩,⟨Z788,(R Z5228 u93 93),Z788,Z788⟩,⟨(R Z1816 u107 107),Z5984,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2848 u56 56),Z6698,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4372 u93 93) u96 96),Z7605,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5449,Z1023,Z1023⟩,⟨(R u104 Z2074 104),(R Z6130 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3197 126),Z6814,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4566,(R Z7779 u47 47),(R u65 Z424 65)⟩,⟨Z1182,(R (R Z5577 u93 93) u117 117),Z1182,Z1182⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6304,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3500,Z6923,Z3500,Z3500⟩⟩,⟨⟨Z626,Z4954,Z626,Z626⟩,⟨Z1558,(R Z5754 u107 107),Z1558,Z1558⟩,⟨(R Z2607 u116 116),(R Z6484 u47 47),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3713,Z7078,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4099,(R Z7483 u47 47),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z5256,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,(R Z6020 u47 47),Z1848,Z1848⟩,⟨(R u121 Z2949 121),(R Z6728 u47 47),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4403 u93 93),(R (R Z7650 u28 28) u116 116),(R u7 Z305 7)⟩,⟨Z1082,Z5482,Z1082,Z1082⟩,⟨Z2151,Z6172,Z2151,Z2151⟩,⟨Z3320,(R Z6839 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z481 76),(R Z4603 u107 107),(R Z7813 u116 116),(R u76 Z481 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5613 u96 96) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),Z6348,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3534,Z6947,Z3534,Z3534⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4977 u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,(R Z5779 u117 117),Z1659,Z1659⟩,⟨Z2657,(R Z6538 u28 28),Z2657,Z2657⟩,⟨Z3759,Z7176,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4218 u107 107),(R Z7523 u28 28),(R u65 Z63 65)⟩,⟨Z909,Z5293,Z909,Z909⟩,⟨Z1897,Z6054,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6761 u47 47),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4447 u96 96),Z7705,(R u71 Z328 71)⟩,⟨Z1116,(R (R Z5515 u93 93) u96 96),Z1116,Z1116⟩,⟨Z2198,Z6218,Z2198,Z2198⟩,⟨Z3372,Z6865,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z575 76),Z4650,(R (R Z7852 u47 47) u116 116),(R u76 Z575 76)⟩,⟨Z1373,(R Z5636 u96 96),Z1373,Z1373⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6386,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3594,(R (R Z6999 u28 28) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z700,Z5013,Z700,Z700⟩,⟨(R u38 Z1724 38),(R Z5819 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u20 Z2681 20),Z6586,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3808,(R Z7275 u47 47),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4320 u96 96),Z7582,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R Z5426 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z6098,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z6791 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4486,(R Z7748 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1143 7),(R (R Z5552 u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2264 u12 12),Z6258,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z592 76),Z4688,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1393,(R (R Z5676 u107 107) u117 117),Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z6426,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7056,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R Z5038 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u102 102),(R Z5858 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2772,(R Z6644 u47 47),Z2772,Z2772⟩,⟨Z3862,(R Z7329 u47 47),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R Z7420 u47 47),(R u65 Z19 65)⟩,⟨Z799,(R Z5235 u96 96),Z799,Z799⟩,⟨Z1821,(R Z5992 u28 28),Z1821,Z1821⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6710 u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4383 u93 93),(R Z7616 u116 116),(R u38 Z267 38)⟩,⟨Z1044,Z5465,Z1044,Z1044⟩,⟨Z2083,Z6142,Z2083,Z2083⟩,⟨(R u126 Z3205 126),Z6820,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4571,(R Z7785 u116 116),(R u65 Z431 65)⟩,⟨(R u120 Z1212 120),(R (R Z5589 u96 96) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2322,Z6314,Z2322,Z2322⟩,⟨Z3509,Z6928,Z3509,Z3509⟩⟩,⟨⟨(R Z646 u93 93),Z4960,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 Z1566 63),(R Z5759 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2612 u116 116),(R Z6494 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3722,(R Z7104 u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,Z4104,Z7494,Z35⟩,⟨(R u65 Z851 65),Z5272,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1855 104),Z6028,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2953 121),Z6733,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4407 u93 93) u117 117),(R Z7671 u116 116),(R u7 Z315 7)⟩,⟨Z1095,Z5489,Z1095,Z1095⟩,⟨(R (R Z2161 u46 46) u58 58),Z6180,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3324,Z6848,Z3324,Z3324⟩⟩,⟨⟨(R Z514 u12 12),(R Z4614 u107 107),(R Z7821 u116 116),(R Z514 u12 12)⟩,⟨Z1341,(R (R Z5619 u96 96) u107 107),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z6356,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,(R Z6961 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z683,(R Z4984 u96 96),Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5794 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),(R Z6554 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3764,(R Z7217 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4231,(R Z7537 u116 116),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R Z5299 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6066,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6770,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4452 u96 96),(R Z7716 u116 116),(R u71 Z332 71)⟩,⟨Z1123,(R Z5522 u93 93),Z1123,Z1123⟩,⟨Z2242,(R Z6228 u116 116),Z2242,Z2242⟩,⟨Z3378,Z6870,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z580 76),(R Z4658 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1377,(R (R Z5643 u96 96) u117 117),Z1377,Z1377⟩,⟨(R u104 Z2485 104),(R Z6396 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3610,(R Z7019 u47 47),Z3610,Z3610⟩⟩,⟨⟨Z704,(R Z5017 u117 117),Z704,Z704⟩,⟨Z1740,Z5826,Z1740,Z1740⟩,⟨Z2722,(R Z6596 u116 116),Z2722,Z2722⟩,⟨Z3824,Z7293,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4334 u107 107),(R Z7589 u28 28),(R u20 Z160 20)⟩,⟨(R u20 Z974 20),(R Z5433 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6106,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6796 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4494,(R (R Z7756 u28 28) u47 47),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R (R Z5557 u93 93) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2281 76),Z6268,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z596 76),Z4702,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1459,Z5685,Z1459,Z1459⟩,⟨Z2560,(R Z6440 u47 47),Z2560,Z2560⟩,⟨Z3649,Z7061,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),Z5045,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,Z5958,Z1779,Z1779⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6652,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3868,(R Z7340 u47 47),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4068 u93 93),(R Z7445 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z5242 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z6000,Z1828,Z1828⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6716,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z294,(R (R Z4388 u93 93) u107 107),(R Z7628 u116 116),Z294⟩,⟨Z1050,(R Z5469 u117 117),Z1050,Z1050⟩,⟨(R u57 Z2099 57),Z6154,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3209 126),(R Z6827 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z459 26),Z4582,(R (R Z7794 u47 47) u116 116),(R u26 Z459 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5593 u96 96),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2334,Z6324,Z2334,Z2334⟩,⟨Z3521,Z6934,Z3521,Z3521⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4966 u93 93) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5766,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2623,Z6518,Z2623,Z2623⟩,⟨Z3733,(R Z7143 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4115,Z7501,(R u1 Z39 1)⟩,⟨Z859,(R Z5279 u107 107),Z859,Z859⟩,⟨(R Z1868 u116 116),Z6036,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2957 121),Z6741,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4416 u93 93),(R (R Z7685 u47 47) u116 116),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),(R Z5495 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2173,Z6192,Z2173,Z2173⟩,⟨Z3337,(R Z6853 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z519,Z4628,Z7829,Z519⟩,⟨Z1360,(R Z5625 u96 96),Z1360,Z1360⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6364 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3570,(R Z6969 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z689,(R Z4989 u96 96),Z689,Z689⟩,⟨(R u65 Z1698 65),(R Z5800 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z6564 u28 28) u116 116),Z2665,Z2665⟩,⟨Z3780,(R Z7225 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4239 u117 117),(R Z7561 u47 47),(R u65 Z71 65)⟩,⟨(R u20 Z926 20),(R Z5308 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u38 Z1934 38),Z6076,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6777 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4462 u96 96),(R Z7734 u28 28),(R u7 Z336 7)⟩,⟨Z1127,(R Z5527 u93 93),Z1127,Z1127⟩,⟨Z2247,Z6238,Z2247,Z2247⟩,⟨Z3386,(R Z6879 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z584 76),Z4667,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1384,Z5665,Z1384,Z1384⟩,⟨(R u104 Z2495 104),Z6406,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3615,Z7026,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z713 7),(R Z5023 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,Z5838,Z1753,Z1753⟩,⟨Z2732,Z6614,Z2732,Z2732⟩,⟨Z3835,Z7298,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4348,(R (R Z7594 u28 28) u47 47),(R Z190 u84 84)⟩,⟨(R u20 Z982 20),(R Z5437 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2019 71),Z6114,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3107,(R Z6803 u47 47),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),(R Z4500 u117 117),(R (R (R Z7766 u28 28) u47 47) u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5564 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2285,(R Z6284 u47 47),Z2285,Z2285⟩,⟨Z3447,(R Z6898 u47 47),Z3447,Z3447⟩⟩,⟨⟨Z605,(R Z4716 u117 117),Z605,Z605⟩,⟨(R (R Z1471 u30 30) u61 61),Z5691,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2579,Z6448,Z2579,Z2579⟩,⟨Z3663,Z7068,Z3663,Z3663⟩⟩,⟨⟨Z768,(R Z5208 u93 93),Z768,Z768⟩,⟨Z1789,Z5968,Z1789,Z1789⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6664 u47 47),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3876,Z7364,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37817 ok37817)
