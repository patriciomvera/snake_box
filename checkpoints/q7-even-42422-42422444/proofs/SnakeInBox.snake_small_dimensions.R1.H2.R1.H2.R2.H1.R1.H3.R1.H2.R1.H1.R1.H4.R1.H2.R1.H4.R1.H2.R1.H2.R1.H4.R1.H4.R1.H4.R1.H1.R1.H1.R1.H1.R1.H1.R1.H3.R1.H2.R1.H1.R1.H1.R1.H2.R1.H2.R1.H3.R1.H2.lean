import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s30348 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7114014731) (lf 855785094605422618) (lf 90117)) (node (lf 126456052375686) (lf 136347495383092) (lf 126456052375686) (lf 126456052375686)) (node (lf 1843401) (lf 123159530176596) (lf 1843401) (lf 1843401)) (node (lf 8523800639) (lf 138001058676774) (lf 8523800639) (lf 8523800639))) (node (node (lf 614411) (lf 123151745466379) (lf 8781623061066245931070) (lf 614411)) (node (lf 4362477585) (lf 7379562420672666271798) (lf 4362477585) (lf 4362477585)) (node (lf 6107586635) (lf 1117015860944044118) (lf 6107586635) (lf 6107586635)) (node (lf 3506477) (lf 5682227753418909384712) (lf 3506477) (lf 3506477))) (node (node (lf 10537312403) (lf 7084369465202851627036) (lf 10537312403) (lf 10537312403)) (node (lf 69823350956091) (lf 1116998268757737530) (lf 69823350956091) (lf 69823350956091)) (node (lf 6912794663) (lf 134702523547656) (lf 6912794663) (lf 6912794663)) (node (lf 3457387) (lf 7453277314084833198088) (lf 3457387) (lf 3457387))) (node (node (lf 121506572181645) (lf 1116978477951549468) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 8486457142587358347328) (lf 47834058006599) (lf 47834058006599)) (node (lf 679987) (lf 1130511268676403222) (lf 679987) (lf 679987)) (node (lf 94563771711499) (lf 7010555458514021908492) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 1204359) (lf 105560230330375) (lf 828755800930730020) (lf 1204359)) (node (lf 58827831861283) (lf 1117002666804314164) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933972254741) (lf 136354072559706) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 1130511270018580522) (lf 3383707) (lf 3383707))) (node (node (lf 139275) (lf 119853881704455) (lf 139275) (lf 139275)) (node (lf 1387172460461703188) (lf 900819989488533558) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820701) (lf 1035947768177016922) (lf 6241820701) (lf 6241820701)) (node (lf 3440955) (lf 675614713043927048) (lf 3440955) (lf 3440955))) (node (node (lf 819742003734659206) (lf 85769020981276) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935550622) (lf 16643981370) (lf 105565935550622) (lf 105565935550622)) (node (lf 843849) (lf 1130485979237498892) (lf 843849) (lf 843849)) (node (lf 3506553) (lf 7969903241739952013320) (lf 3506553) (lf 3506553))) (node (node (lf 253975) (lf 94565114003500) (lf 253975) (lf 253975)) (node (lf 4899528773) (lf 1008911876761583680) (lf 4899528773) (lf 4899528773)) (node (lf 1728691) (lf 1130507970409906202) (lf 1728691) (lf 1728691)) (node (lf 1105972) (lf 7969687075554907602964) (lf 1105972) (lf 1105972)))) (node (node (node (lf 4630618117) (lf 1138774) (lf 882806693175001126) (lf 4630618117)) (node (lf 11068262641749675245580) (lf 119852807929908) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5973401623) (lf 16644030584) (lf 5973401623) (lf 5973401623)) (node (lf 3195157) (lf 138001461477438) (lf 3195157) (lf 3195157))) (node (node (lf 1695903) (lf 125353386295396) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 1035927976699150390) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 1035953267077333092) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 7453178234893030866952) (lf 3342661) (lf 3342661))) (node (node (lf 118759605043336) (lf 10469687324) (lf 118759605043336) (lf 118759605043336)) (node (lf 5033730115) (lf 119853881704506) (lf 5033730115) (lf 5033730115)) (node (lf 109412288167125515646877738) (lf 1103500665357533196) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 1105931) (lf 6272568601973985820684) (lf 1105931) (lf 1105931))) (node (node (lf 2885984291) (lf 126455380754476) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 13422641224) (lf 13490495625) (lf 13490495625)) (node (lf 7986798679) (lf 134703328296992) (lf 7986798679) (lf 7986798679)) (node (lf 12214951990) (lf 693636808134836246) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 188423) (lf 1032203) (lf 7969849217236121141290) (lf 188423)) (node (lf 8707709976289488486540) (lf 125352782102580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12691792317210438565960) (lf 8486529211176512684116) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178785) (lf 1103490773510832196) (lf 3178785) (lf 3178785))) (node (node (lf 1543675923) (lf 774704901304713244) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 1026920779055136822) (lf 16711688377) (lf 16711688377)) (node (lf 7315693667) (lf 1130480481410842632) (lf 7315693667) (lf 7315693667)) (node (lf 3178841) (lf 6494001586253917896712) (lf 3178841) (lf 3178841))) (node (node (lf 981871590655615114) (lf 8412697168098940895260) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11953868501719538221060) (lf 8265042170506912530496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503516619794991923246) (lf 1130514567077117972) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1026906486276390940) (lf 855760899175350284) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 6778429477) (lf 8486529189186280128556) (lf 6778429477) (lf 6778429477)) (node (lf 1695823) (lf 9150566955237920948296) (lf 1695823) (lf 1695823)) (node (lf 1007707) (lf 138001058660388) (lf 1007707) (lf 1007707)) (node (lf 100064618856502) (lf 738675003700281370) (lf 100064618856502) (lf 100064618856502))))) (node (node (node (node (lf 286731) (lf 9060728890) (lf 792724797103849504) (lf 286731)) (node (lf 3288653833) (lf 954868679756480564) (lf 3288653833) (lf 3288653833)) (node (lf 123159128375440) (lf 136353669906516) (lf 123159128375440) (lf 123159128375440)) (node (lf 3187075) (lf 1103490771497566246) (lf 3187075) (lf 3187075))) (node (node (lf 1663115) (lf 126450683002891) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 8043645207327418089526) (lf 11879686289) (lf 11879686289)) (node (lf 104576584816600607743361050) (lf 1117018059967332438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375413) (lf 6493884492663606050824) (lf 3375413) (lf 3375413))) (node (node (lf 14295474325) (lf 8264961085922410414108) (lf 14295474325) (lf 14295474325)) (node (lf 34638576148527) (lf 1026930672914726970) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941351) (lf 1103489669972656136) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 972878683709308936) (lf 3285391) (lf 3285391))) (node (node (lf 990895282651873420) (lf 981879282806980652) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821732469624815622) (lf 1026926274868330560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007267) (lf 1103500666028621846) (lf 2007267) (lf 2007267)) (node (lf 1026915279751708683) (lf 7453376395475658784780) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1335435) (lf 105561572507659) (lf 855785095276511268) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 14630469684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726246480931749908) (lf 15033253984) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260681) (lf 1130522265135022122) (lf 3260681) (lf 3260681))) (node (node (lf 253963) (lf 119856096591962) (lf 253963) (lf 253963)) (node (lf 34638307680295) (lf 125356540198966) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305045) (lf 119855224012890) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 6493929528659879837704) (lf 3244351) (lf 3244351))) (node (node (lf 12416376969) (lf 8043645193033766928412) (lf 12416376969) (lf 12416376969)) (node (lf 175926223028272) (lf 1026937269984591930) (lf 175926223028272) (lf 175926223028272)) (node (lf 991305) (lf 1103472078054785036) (lf 991305) (lf 991305)) (node (lf 3375485) (lf 6051198665889813790732) (lf 3375485) (lf 3375485))) (node (node (lf 12819095703) (lf 8043645201829859950636) (lf 12819095703) (lf 12819095703)) (node (lf 4899528713) (lf 1026926275271098432) (lf 4899528713) (lf 4899528713)) (node (lf 958549) (lf 1130522264061280282) (lf 958549) (lf 958549)) (node (lf 5771788299) (lf 101165002129428) (lf 5771788299) (lf 5771788299)))) (node (node (node (lf 9463472261) (lf 15033524320) (lf 1071957877524906022) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 7114244148) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839052823) (lf 1035944469373567060) (lf 5839052823) (lf 5839052823)) (node (lf 3227927) (lf 134703731900490) (lf 3227927) (lf 3227927))) (node (node (lf 2214731789) (lf 1117019160754192486) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 8265123229802647207990) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401323098144) (lf 1117019159881777254) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260743) (lf 792708304429383688) (lf 3260743) (lf 3260743))) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1117015860944044090) (lf 13356277955) (lf 13356277955)) (node (lf 7315742765) (lf 137998641659924) (lf 7315742765) (lf 7315742765)) (node (lf 819740903416971292) (lf 6272586616372495335436) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 12013838499) (lf 954857684774584364) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 134703730999328) (lf 16712130743) (lf 16712130743)) (node (lf 100061329932299) (lf 891795194289324054) (lf 100061329932299) (lf 100061329932299)))) (node (node (node (lf 1237127) (lf 981901276328181844) (lf 882809992917844030) (lf 1237127)) (node (lf 3288719399) (lf 136347898544180) (lf 3288719399) (lf 3288719399)) (node (lf 15101272277) (lf 1035944470984310868) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 1130514570432561222) (lf 3211559) (lf 3211559))) (node (node (lf 10134659219) (lf 8412490002516081475612) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1116992771199942710) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778560549) (lf 1130485978969063432) (lf 6778560549) (lf 6778560549)) (node (lf 3490139) (lf 7305658325498614562824) (lf 3490139) (lf 3490139))) (node (node (lf 18143888236565) (lf 8412724189696705167388) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 9150485886046581620800) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040902862) (lf 134700240994326) (lf 16040902862) (lf 16040902862)) (node (lf 1116978478555529244) (lf 972854491231813644) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 94569074278532) (lf 1116987273641803820) (lf 94569074278532) (lf 94569074278532)) (node (lf 647239) (lf 9150593976835685220424) (lf 647239) (lf 647239)) (node (lf 1711434936395595868) (lf 1130511269615927332) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 475147) (lf 855768595756744730) (lf 475147) (lf 475147))))) (node (node (node (node (lf 548899) (lf 12886040640) (lf 101166478606368) (lf 548899)) (node (lf 401445) (lf 105561572507700) (lf 401445) (lf 401445)) (node (lf 6107619411) (lf 15435874390) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 1103500667102363686) (lf 3252619) (lf 3252619))) (node (node (lf 9887580933094851559428) (lf 9060728918) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3691421747) (lf 864791191127326774) (lf 3691421747) (lf 3691421747)) (node (lf 9224362949183415074970) (lf 126452293746774) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506485) (lf 5682263782215928414216) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 9150404801462079504412) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 109959619084346) (lf 69823216705567) (lf 69823216705567)) (node (lf 1071983720075411622) (lf 1103492968507588616) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359091) (lf 7453340364479616499720) (lf 3359091) (lf 3359091))) (node (node (lf 2214846491) (lf 8412535047308448284716) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 8265123235300205346880) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023651) (lf 1103472078994309146) (lf 2023651) (lf 2023651)) (node (lf 94567060717612) (lf 6051225691885624573972) (lf 94567060717612) (lf 94567060717612)))) (node (node (node (lf 1597603) (lf 1026930672914726923) (lf 828755801064947750) (lf 1597603)) (node (lf 1417261) (lf 868404) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 15301689444) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 1130507971886301232) (lf 3244301) (lf 3244301))) (node (node (lf 1187979) (lf 1117015860944044043) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 954863182332723254) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510305367) (lf 9150612004428334268512) (lf 6510305367) (lf 6510305367)) (node (lf 3408193) (lf 7453160220494521352200) (lf 3408193) (lf 3408193))) (node (node (lf 14563844233) (lf 864776898818342940) (lf 14563844233) (lf 14563844233)) (node (lf 106115557171377) (lf 123151745466426) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930564976683) (lf 1130496974353940492) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473789) (lf 828743704692031500) (lf 3473789) (lf 3473789))) (node (node (lf 53330676293661) (lf 8486403088396713525292) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973286921) (lf 105561572851776) (lf 5973286921) (lf 5973286921)) (node (lf 2007253) (lf 134701314785312) (lf 2007253) (lf 2007253)) (node (lf 126453166161972) (lf 909808493555613716) (lf 126453166161972) (lf 126453166161972)))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 8781505954281794551846) (lf 10000375941)) (node (lf 103915728511141) (lf 1035947767908483124) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426882133) (lf 8412697198885266473044) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 138004682702958) (lf 3162395) (lf 3162395))) (node (node (lf 3288604689) (lf 136347495776267) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 981884782781349942) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181475939) (lf 137999045009434) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 6125057697579801018376) (lf 3244363) (lf 3244363))) (node (node (lf 85232590957989897477251082) (lf 8412670146501176623132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 126450951569466) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 1130494775867523092) (lf 15906676909) (lf 15906676909)) (node (lf 10469212171) (lf 7305604284502109274124) (lf 10469212171) (lf 10469212171))) (node (node (lf 15235080355) (lf 1008900880974135340) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 954873080621727816) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1693419988264583256) (lf 134706147213344) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 1008906381418037302) (lf 7305658333195195957270) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 4899086345) (lf 1035944471856726100) (lf 1071961177267748926) (lf 4899086345)) (node (lf 4228243499) (lf 100061329965110) (lf 4228243499) (lf 4228243499)) (node (lf 15101272265) (lf 1026940568519524438) (lf 15101272265) (lf 15101272265)) (node (lf 3195179) (lf 1130534361642156102) (lf 3195179) (lf 3195179))) (node (node (lf 10403111059) (lf 819740897712701468) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 12885426234) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1099008066820260036) (lf 137997836353544) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490145) (lf 6494019600652427411464) (lf 3490145) (lf 3490145))) (node (node (lf 10478164982626875817996) (lf 1026906484061798428) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125908377182341) (lf 119859653066816) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973843120) (lf 1103473178237517846) (lf 15973843120) (lf 15973843120)) (node (lf 85771236130844) (lf 7010510422517748121612) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 125355869642884) (lf 100061329932340) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695943) (lf 1026930674659786824) (lf 1695943) (lf 1695943)) (node (lf 2007277) (lf 1130514568150859812) (lf 2007277) (lf 2007277)) (node (lf 9060401210) (lf 972862187813208090) (lf 9060401210) (lf 9060401210))))) (node (node (node (node (lf 1204357) (lf 1008911876090232843) (lf 6494001601647080685604) (lf 1204357)) (node (lf 32438747504683) (lf 1008916274136809524) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569923) (lf 123159932829786) (lf 14698569923) (lf 14698569923)) (node (lf 3416479) (lf 1130500274902138922) (lf 3416479) (lf 3416479))) (node (node (lf 6346382602072256233604) (lf 1008926172627337306) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 8265042165009354391606) (lf 12282388643) (lf 12282388643)) (node (lf 6241869909) (lf 8486511200076538052698) (lf 6241869909) (lf 6241869909)) (node (lf 3424567) (lf 7231790284410349322248) (lf 3424567) (lf 3424567))) (node (node (lf 84023517546408279781031942) (lf 954848888547131420) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 15033172026) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040457) (lf 1103512759717183496) (lf 6913040457) (lf 6913040457)) (node (lf 3375481) (lf 7969876220142187741192) (lf 3375481) (lf 3375481))) (node (node (lf 2080595991) (lf 11543199788) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177416278150) (lf 9150566950839874437184) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056403) (lf 1130496975293464602) (lf 2056403) (lf 2056403)) (node (lf 100064886702132) (lf 7010456383720266088468) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 2483101701) (lf 109959619084299) (lf 7010555472807673069606) (lf 2483101701)) (node (lf 59926403964965) (lf 1008922871206674484) (lf 59926403964965) (lf 59926403964965)) (node (lf 9002984002601856041108) (lf 136354877866086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 1130514568956166192) (lf 3244303) (lf 3244303))) (node (node (lf 1302667) (lf 125351439925259) (lf 1302667) (lf 1302667)) (node (lf 105015777091763) (lf 954863185017077814) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107619407) (lf 1117015860944126048) (lf 6107619407) (lf 6107619407)) (node (lf 3522881) (lf 6272586614173472079880) (lf 3522881) (lf 3522881))) (node (node (lf 118757323341960) (lf 8486403079600620503068) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115624272048) (lf 8456421434) (lf 106115624272048) (lf 106115624272048)) (node (lf 58830516477995) (lf 1130507969470382092) (lf 58830516477995) (lf 58830516477995)) (node (lf 3383707) (lf 7453151215494289850380) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919820304) (lf 11543429164) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564270279) (lf 119860189937736) (lf 14564270279) (lf 14564270279)) (node (lf 8121147479) (lf 138000520839200) (lf 8121147479) (lf 8121147479)) (node (lf 9060728884) (lf 7453340371076686266388) (lf 9060728884) (lf 9060728884)))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 8781559997477323096102) (lf 13221666949)) (node (lf 130303739076749) (lf 1026943867054456884) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332425) (lf 8412724220483030745172) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 1130514569895690302) (lf 3375389) (lf 3375389))) (node (node (lf 11879456905) (lf 8456585227) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 138000118751274) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 7010501413119470108680) (lf 3391829) (lf 3391829))) (node (node (lf 120407060603027) (lf 1026906483659030556) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 136347898544186) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324303) (lf 134702523645972) (lf 69826438324303) (lf 69826438324303)) (node (lf 85771235803164) (lf 738667307118886924) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 1351717) (lf 9150566939844758159404) (lf 1351717) (lf 1351717)) (node (lf 113263322349706) (lf 1035937872303800392) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905573990584) (lf 1103475378200330276) (lf 136905573990584) (lf 136905573990584)) (node (lf 100064618692662) (lf 909828289865531414) (lf 100064618692662) (lf 100064618692662)))) (node (node (node (lf 1138699) (lf 116556688949259) (lf 7969876249829001691198) (lf 1138699)) (node (lf 7449600047) (lf 1035927976698921014) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 119855223881814) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 1103512765085892696) (lf 3326251) (lf 3326251))) (node (node (lf 7748434236364146507923) (lf 85769020932124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 1008911876090232890) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820014244) (lf 1130494775062216712) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457381) (lf 828759097586614280) (lf 3457381) (lf 3457381))) (node (node (lf 121506572230805) (lf 9150620974244193681436) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670170696942895236) (lf 12885770304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974931) (lf 1130500273559961622) (lf 974931) (lf 974931)) (node (lf 819749699509993516) (lf 7010528436916257636364) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 127005875298467) (lf 475188) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 109959619362888) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 1103475378334548006) (lf 1941693) (lf 1941693)) (node (lf 123154362794042) (lf 7010510430214329516058) (lf 123154362794042) (lf 123154362794042)))))) (node (node (node (node (node (lf 155653) (lf 9329000506) (lf 909828290133966874) (lf 155653)) (node (lf 3288653861) (lf 8456192052) (lf 3288653861) (lf 3288653861)) (node (lf 15101141137) (lf 125358553464916) (lf 15101141137) (lf 15101141137)) (node (lf 8523735103) (lf 1130507971215212582) (lf 8523735103) (lf 8523735103))) (node (node (lf 1155211) (lf 123154631229526) (lf 7969885260326791331908) (lf 1155211)) (node (lf 11215908654132681342992) (lf 105565330604086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586587) (lf 123153758814294) (lf 6107586587) (lf 6107586587)) (node (lf 3522861) (lf 630578716770140168) (lf 3522861) (lf 3522861))) (node (node (lf 14295408787) (lf 100066027552796) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211759) (lf 105561572507706) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808136231) (lf 138001058430984) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539307) (lf 855785093397463048) (lf 3539307) (lf 3539307))) (node (node (lf 846763051944411276) (lf 819749693805723692) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687899719) (lf 954868681233039424) (lf 56630687899719) (lf 56630687899719)) (node (lf 111830139851395718072385586) (lf 1103490770423824406) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 981879286095626284) (lf 972878683977744396) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1335431) (lf 105560230330379) (lf 7010528450110397169700) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 109959619084340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132995510293) (lf 14630764634) (lf 51132995510293) (lf 51132995510293)) (node (lf 3178761) (lf 1130512369530224682) (lf 3178761) (lf 3178761))) (node (node (lf 253969) (lf 119856096428122) (lf 253969) (lf 253969)) (node (lf 11363716796102272647188) (lf 116560447045686) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305051) (lf 9150621008329054142554) (lf 15101305051) (lf 15101305051)) (node (lf 3473723) (lf 6051207670890045292552) (lf 3473723) (lf 3473723))) (node (node (lf 10134659209) (lf 85770363158556) (lf 10134659209) (lf 10134659209)) (node (lf 12819284126) (lf 1032250) (lf 12819284126) (lf 12819284126)) (node (lf 8121000009) (lf 1130488178260787212) (lf 8121000009) (lf 8121000009)) (node (lf 3539321) (lf 5534689831825006821388) (lf 3539321) (lf 3539321))) (node (node (lf 516127) (lf 1116987273641410604) (lf 516127) (lf 516127)) (node (lf 40136939708425) (lf 9150593972437638709312) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224480056518695862450) (lf 1130511268944838682) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 425995) (lf 738671705165398036) (lf 425995) (lf 425995)))) (node (node (node (lf 2483200005) (lf 14630469643) (lf 891813892429758502) (lf 2483200005)) (node (lf 11068532859376786292772) (lf 123151745466420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106488855) (lf 981901273039814740) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 134703329247300) (lf 3227925) (lf 3227925))) (node (node (lf 927828394321723526) (lf 125352782102539) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107859607) (lf 100062672371766) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321753) (lf 1117018059967381604) (lf 6510321753) (lf 6510321753)) (node (lf 3162439) (lf 7969687068957837836296) (lf 3162439) (lf 3162439))) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1117012562409111610) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176132714901618730) (lf 1130534357749841932) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 774704900767711243) (lf 7453160222693544607756) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 2886000675) (lf 11543593004) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 136352864600136) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798647) (lf 138001863180320) (lf 7986798647) (lf 7986798647)) (node (lf 954863182198259723) (lf 6125012669280108625942) (lf 954863182198259723) (lf 954863182198259723)))) (node (node (node (lf 319495) (lf 1138814) (lf 855785096081817648) (lf 319495)) (node (lf 8707709974640019669132) (lf 126452293746740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12691900407449987498056) (lf 1026937270387376212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211553) (lf 1130514570298343492) (lf 3211553) (lf 3211553))) (node (node (lf 1812111379) (lf 774704901707366428) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 1035927976967716918) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806341) (lf 1103463281693196296) (lf 6778806341) (lf 6778806341)) (node (lf 3227993) (lf 828753600028393480) (lf 3227993) (lf 3227993))) (node (node (lf 981870491076804746) (lf 8486484144393913319452) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11953940559313576148996) (lf 8412616123096857378880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503584176538449985582) (lf 1103500665894404116) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 1035913685531148316) (lf 882782497342226444) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 981894678385999944) (lf 5302214727) (lf 5302214727)) (node (lf 1007675) (lf 1103486373316771876) (lf 1007675) (lf 1007675)) (node (lf 100064014286859) (lf 747682203089240090) (lf 100064014286859) (lf 100064014286859))))) (node (node (node (node (lf 548875) (lf 8456192011) (lf 101166210138144) (lf 548875)) (node (lf 401447) (lf 105558888153140) (lf 401447) (lf 401447)) (node (lf 1728595) (lf 14228111444) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 1130512369261789222) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 7114244107) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 8265006136212335362102) (lf 12953460881) (lf 12953460881)) (node (lf 1126020867820241098) (lf 125352782102614) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3391797) (lf 7010393326728413020168) (lf 3391797) (lf 3391797))) (node (node (lf 14295408773) (lf 8412535038512355262492) (lf 14295408773) (lf 14295408773)) (node (lf 34638576148511) (lf 1035937872303685690) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407143297191) (lf 1130511267736879112) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309935) (lf 1071957875511640072) (lf 3309935) (lf 3309935))) (node (node (lf 8117414155484147122316) (lf 1008900880973856812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848774) (lf 1035933474257289280) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007251) (lf 1130522263792844822) (lf 2007251) (lf 2007251)) (node (lf 1026915282369413164) (lf 7969903243938975268876) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1597579) (lf 13422878792) (lf 882806693040783396) (lf 1597579)) (node (lf 11544125578) (lf 15033172020) (lf 11544125578) (lf 11544125578)) (node (lf 102762974726248130400518164) (lf 136354475212896) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326217) (lf 1130534359763107882) (lf 3326217) (lf 3326217))) (node (node (lf 385035) (lf 1026943867054456843) (lf 385035) (lf 385035)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 1117012562812010586) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 7010438362724686807048) (lf 3277119) (lf 3277119))) (node (node (lf 14563860617) (lf 8265006121918684200988) (lf 14563860617) (lf 14563860617)) (node (lf 175926223028256) (lf 116555346772026) (lf 175926223028256) (lf 175926223028256)) (node (lf 1621361843396968520) (lf 1130493675819008012) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3391869) (lf 6124985642184786214924) (lf 3391869) (lf 3391869))) (node (node (lf 104464276209814) (lf 864785693569187884) (lf 104464276209814) (lf 104464276209814)) (node (lf 5973286981) (lf 1026926276613275712) (lf 5973286981) (lf 5973286981)) (node (lf 958517) (lf 1130534358689366042) (lf 958517) (lf 958517)) (node (lf 119856096297012) (lf 855765297221861396) (lf 119856096297012) (lf 119856096297012)))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 7305766428382346068006) (lf 10000343173)) (node (lf 97318390292645) (lf 136347495612468) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 1117009263874195540) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 138002266783818) (lf 3277079) (lf 3277079))) (node (node (lf 3288473613) (lf 126452897923174) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 8412697182392592056374) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305049) (lf 136347898544234) (lf 15101305049) (lf 15101305049)) (node (lf 3342663) (lf 882780298318970888) (lf 3342663) (lf 3342663))) (node (node (lf 50031738707987) (lf 10469851164) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 123153758814266) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 1103472078591655956) (lf 7315693613) (lf 7315693613)) (node (lf 85765799510027) (lf 828747003226963980) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 15235063971) (lf 8265096202707324796972) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 8412670170690432434248) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 138002265882656) (lf 16577781943) (lf 16577781943)) (node (lf 100064886964278) (lf 6272631657866327261206) (lf 100064886964278) (lf 100064886964278)))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 891817192172601406) (lf 1368199)) (node (lf 4228259887) (lf 900819985864540214) (lf 4228259887) (lf 4228259887)) (node (lf 136903762026697) (lf 116556689129556) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227943) (lf 1103500669249847366) (lf 3227943) (lf 3227943))) (node (node (lf 10403094675) (lf 774704904928591900) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 100064014712886) (lf 32439015923739) (lf 32439015923739)) (node (lf 107598678076771388835266596) (lf 1103466580228128776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539291) (lf 7453232278088559411208) (lf 3539291) (lf 3539291))) (node (node (lf 18143888236557) (lf 9150593952646429409308) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 900825487046672448) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958125) (lf 137998775877654) (lf 1958125) (lf 1958125)) (node (lf 1116978478823964700) (lf 6272631652368769122316) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 125355869642914) (lf 94566456573996) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 1008916276150272072) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 1103490771363348516) (lf 2056429) (lf 2056429)) (node (lf 1138746) (lf 882790193923620890) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176667712) (lf 855780690384781344) (lf 77978150488493595035746308)) (node (lf 303113) (lf 13422362676) (lf 303113) (lf 303113)) (node (lf 14698586323) (lf 868438) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 1130522264866586662) (lf 3260675) (lf 3260675))) (node (node (lf 9887652990688889487364) (lf 8456421387) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 9150449851752004452406) (lf 3959857203) (lf 3959857203)) (node (lf 1126020317460381850) (lf 136347495776342) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522869) (lf 666607513789169672) (lf 3522869) (lf 3522869))) (node (node (lf 10256632915856606773254) (lf 819740902544556060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 14227767354) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108012517094375590) (lf 1130514566271811592) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391859) (lf 8781505937789120135176) (lf 3391859) (lf 3391859))) (node (node (lf 2214846487) (lf 8486322023603420708908) (lf 2214846487) (lf 2214846487)) (node (lf 927851487757353094) (lf 8412697187890150195264) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023635) (lf 1130493676758532122) (lf 2023635) (lf 2023635)) (node (lf 94566456066059) (lf 6125012668180596998164) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 7158066364012550996100) (lf 109960491778120) (lf 7010528451209908797478) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 16643981364) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 136354743648356) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260685) (lf 1103489672657010736) (lf 3260685) (lf 3260685))) (node (node (lf 1187975) (lf 123154363039840) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 8043735279319965663286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8523620443) (lf 1026943868799320160) (lf 8523620443) (lf 8523620443)) (node (lf 3440961) (lf 693629111553441800) (lf 3440961) (lf 3440961))) (node (node (lf 14564139157) (lf 109961632350236) (lf 14564139157) (lf 14564139157)) (node (lf 869299194305118384) (lf 125351037157434) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801099) (lf 1130500272888872972) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506557) (lf 7010429357724455305228) (lf 3506557) (lf 3506557))) (node (node (lf 53330676293649) (lf 9150485875051465343020) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512069) (lf 1116998269160849472) (lf 13490512069) (lf 13490512069)) (node (lf 2023543) (lf 137999849668640) (lf 2023543) (lf 2023543)) (node (lf 9329000500) (lf 972858889278324756) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 11074117765) (lf 15436177510) (lf 7453376409769309945894) (lf 11074117765)) (node (lf 97318390243469) (lf 119853881704500) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 8486484175180238897236) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 1130511271360757822) (lf 3195163) (lf 3195163))) (node (node (lf 9731940489) (lf 136348770959466) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8412724203990356328502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 16845283360) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 6272631650169745866760) (lf 3260747) (lf 3260747))) (node (node (lf 85232590957989897410068490) (lf 9150539909450900865052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 126452293746746) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 1130496974890811412) (lf 1957999) (lf 1957999)) (node (lf 10470121500) (lf 7453178237092054122508) (lf 10470121500) (lf 10470121500))) (node (node (lf 12013887651) (lf 1035922479141011500) (lf 12013887651) (lf 12013887651)) (node (lf 12175328519692063694858) (lf 981894675970048072) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905708437720) (lf 138004682096672) (lf 136905708437720) (lf 136905708437720)) (node (lf 1026920779927552054) (lf 7969741119849947774998) (lf 1026920779927552054) (lf 1026920779927552054)))) (node (node (node (lf 9740205138888510980100) (lf 116557561544788) (lf 891820490707484740) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 981884780365168694) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 1035947767908483158) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 1103500669518282826) (lf 3244331) (lf 3244331))) (node (node (lf 12013723795) (lf 10469408796) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 954868679756480570) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1099008066820260004) (lf 1103472077786349576) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3514795) (lf 7010528434717234380808) (lf 3514795) (lf 3514795))) (node (node (lf 10478164980977407000588) (lf 9150611967044938924060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276696404162) (lf 123158187999296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 974965) (lf 1130494776001740822) (lf 974965) (lf 974965)) (node (lf 94561490010123) (lf 7305658327697637818380) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 1368103) (lf 1026920777309929524) (lf 1368103) (lf 1368103)) (node (lf 1958095) (lf 9150620998433449492552) (lf 1958095) (lf 1958095)) (node (lf 2007261) (lf 1103500666968145956) (lf 2007261) (lf 2007261)) (node (lf 5771837451) (lf 6272631660065350516762) (lf 5771837451) (lf 5771837451))))) (node (node (node (node (lf 1335429) (lf 1026926274868150283) (lf 828753601907441700) (lf 1335429)) (node (lf 58827026571307) (lf 1026930672914726964) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569875) (lf 125358956118106) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 134702523826218) (lf 3449251) (lf 3449251))) (node (node (lf 702640716170477700) (lf 1026940571136852058) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 8486403093894271664182) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 1008926170412744794) (lf 6241869853) (lf 6241869853)) (node (lf 3522871) (lf 7305577260705321746440) (lf 3522871) (lf 3522871))) (node (node (lf 10671546515) (lf 981870486714007580) (lf 10671546515) (lf 10671546515)) (node (lf 105565935550622) (lf 15301640250) (lf 105565935550622) (lf 105565935550622)) (node (lf 843877) (lf 1130534357481406472) (lf 843877) (lf 843877)) (node (lf 3408249) (lf 7453376393276635529224) (lf 3408249) (lf 3408249))) (node (node (lf 4228112411) (lf 981879282807029804) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 981890280339488832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056371) (lf 1130500273828397082) (lf 2056371) (lf 2056371)) (node (lf 3892740107) (lf 7231817312605183361044) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 7305703377987562766374) (lf 4630585349)) (node (lf 59926403964941) (lf 1026937269984591924) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002017000365523092) (lf 15436071014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 1103500667773452336) (lf 3260687) (lf 3260687))) (node (node (lf 1695883) (lf 125353654567012) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 981884780365398070) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523571287) (lf 123153758896224) (lf 8523571287) (lf 8523571287)) (node (lf 3547567) (lf 6493947543058389352456) (lf 3547567) (lf 3547567))) (node (node (lf 118759605059732) (lf 9150485866255372320796) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115490054320) (lf 1008926169741606970) (lf 106115490054320) (lf 106115490054320)) (node (lf 109412288176133265261609034) (lf 1103489670241091596) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408255) (lf 7969660049559096819724) (lf 3408255) (lf 3408255))) (node (node (lf 10625756967207516225552) (lf 119858310889516) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490512009) (lf 123158724870216) (lf 13490512009) (lf 13490512009)) (node (lf 8121147447) (lf 16443179040) (lf 8121147447) (lf 8121147447)) (node (lf 8456142859) (lf 7305793440084505690132) (lf 8456142859) (lf 8456142859)))) (node (node (node (lf 13221798021) (lf 16643981323) (lf 7010555475006696325162) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 1117015860944044084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769429) (lf 8486511196778003169364) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 1103500668712976446) (lf 3440925) (lf 3440925))) (node (node (lf 1187977) (lf 9329164394) (lf 1187977) (lf 1187977)) (node (lf 12953526455) (lf 1008906380545622070) (lf 12953526455) (lf 12953526455)) (node (lf 15504007363) (lf 138001460928574) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 7305649318299359805448) (lf 3424597) (lf 3424597))) (node (node (lf 120407194820755) (lf 85769021210652) (lf 120407194820755) (lf 120407194820755)) (node (lf 8338874188302428700867) (lf 109964048269376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438324271) (lf 138001058529300) (lf 69826438324271) (lf 69826438324271)) (node (lf 981870490002604060) (lf 747674506507845644) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 3557072931) (lf 8412724198492798189612) (lf 3557072931) (lf 3557072931)) (node (lf 119860593516682) (lf 1117002666804428872) (lf 119860593516682) (lf 119860593516682)) (node (lf 2056315) (lf 1130496975964553252) (lf 2056315) (lf 2056315)) (node (lf 100062672109579) (lf 972878684648833046) (lf 100062672109579) (lf 100062672109579)))) (node (node (node (lf 106507) (lf 119855827861590) (lf 7969885257028256448574) (lf 106507)) (node (lf 1450033) (lf 100062672142390) (lf 1450033) (lf 1450033)) (node (lf 6241869899) (lf 1026943867054456918) (lf 6241869899) (lf 6241869899)) (node (lf 3375405) (lf 1130534362850115672) (lf 3375405) (lf 3375405))) (node (node (lf 1220629) (lf 1116978477548339228) (lf 1220629) (lf 1220629)) (node (lf 105565801250972) (lf 1026926274868150330) (lf 105565801250972) (lf 105565801250972)) (node (lf 1892455) (lf 1103475376321282056) (lf 1892455) (lf 1892455)) (node (lf 3309929) (lf 7010555456314998652936) (lf 3309929) (lf 3309929))) (node (node (lf 103914386186381) (lf 1035913684658733084) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276495052932) (lf 136352327729216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974899) (lf 134702523662358) (lf 974899) (lf 974899)) (node (lf 11543085067) (lf 7305676342096147333132) (lf 11543085067) (lf 11543085067))) (node (node (lf 100066766635142) (lf 5771837492) (lf 100066766635142) (lf 100066766635142)) (node (lf 15101190345) (lf 1117002667207360584) (lf 15101190345) (lf 15101190345)) (node (lf 1810621) (lf 1130496976098770982) (lf 1810621) (lf 1810621)) (node (lf 125351036928011) (lf 7305658335394219212826) (lf 125351036928011) (lf 125351036928011)))))) (node (node (node (node (node (lf 548869) (lf 136347495383051) (lf 7453340374375221149722) (lf 548869)) (node (lf 2617548809) (lf 900825483422728244) (lf 2617548809) (lf 2617548809)) (node (lf 1646737) (lf 126458065109076) (lf 1646737) (lf 1646737)) (node (lf 14093884496544902529086) (lf 1103489671985922086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269899) (lf 125353654517846) (lf 8781560015069509140550) (lf 1269899)) (node (lf 106114751766673) (lf 7822284278442500816950) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107521051) (lf 1035953265466703958) (lf 6107521051) (lf 6107521051)) (node (lf 3178801) (lf 6124949611188743929864) (lf 3178801) (lf 3178801))) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 13422362682) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526567) (lf 1103486371437723656) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244399) (lf 882806691161735176) (lf 3244399) (lf 3244399))) (node (node (lf 990878240020267148) (lf 900814488306352172) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 954868682575216704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023669) (lf 1130512368188047382) (lf 2023669) (lf 2023669)) (node (lf 1008900880973791243) (lf 7453340366678639755276) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1597575) (lf 1116998270033264704) (lf 828759099465662500) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 14227767348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632900) (lf 125359358771296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3211529) (lf 1130514568553513002) (lf 3211529) (lf 3211529))) (node (node (lf 385041) (lf 119855828156506) (lf 385041) (lf 385041)) (node (lf 1387172460461588500) (lf 119858981978166) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853205) (lf 1035947769519194202) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 6124994647185017716744) (lf 3506491) (lf 3506491))) (node (node (lf 12416376981) (lf 105563585773596) (lf 12416376981) (lf 12416376981)) (node (lf 1581121) (lf 116554004594746) (lf 1581121) (lf 1581121)) (node (lf 991333) (lf 134699569905676) (lf 991333) (lf 991333)) (node (lf 3187075) (lf 5682263784414951669772) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 105564659515436) (lf 10671579287) (lf 10671579287)) (node (lf 5973286983) (lf 1008911878103760960) (lf 5973286983) (lf 5973286983)) (node (lf 991349) (lf 1130512368456482842) (lf 991349) (lf 991349)) (node (lf 1138740) (lf 747678904554356756) (lf 1138740) (lf 1138740)))) (node (node (node (lf 4630683653) (lf 14630871130) (lf 909828290939273254) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 125351037157428) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839151175) (lf 1008922871206690900) (lf 5839151175) (lf 5839151175)) (node (lf 3162391) (lf 134703463465030) (lf 3162391) (lf 3162391))) (node (node (lf 1187857) (lf 125353654730852) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1116992771199778870) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321697) (lf 125352782151780) (lf 6510321697) (lf 6510321697)) (node (lf 3211591) (lf 747672307484590088) (lf 3211591) (lf 3211591))) (node (node (lf 32437539397651) (lf 123155772080156) (lf 32437539397651) (lf 32437539397651)) (node (lf 5570650179) (lf 119855223881786) (lf 5570650179) (lf 5570650179)) (node (lf 1941613) (lf 1130485979774369812) (lf 1941613) (lf 1941613)) (node (lf 85765396856843) (lf 6051225687487578062860) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 14564270217) (lf 13422805064) (lf 14564270217) (lf 14564270217)) (node (lf 7986667575) (lf 134703462531104) (lf 7986667575) (lf 7986667575)) (node (lf 954863185889493046) (lf 828747003898052630) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 581639) (lf 116557292945492) (lf 7969885249331675054128) (lf 581639)) (node (lf 8707709976289488437388) (lf 136347495776308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709622493385) (lf 9150611997831264501844) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244321) (lf 1103500669115629636) (lf 3244321) (lf 3244321))) (node (node (lf 1812127763) (lf 8043555121041219354652) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115755) (lf 9150620988537844842550) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315693637) (lf 1130484879457419272) (lf 7315693637) (lf 7315693637)) (node (lf 3277145) (lf 7010510420318724866056) (lf 3277145) (lf 3277145))) (node (node (lf 981871590588432522) (lf 981870487788011548) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 8486403099391829803072) (lf 117111478853827) (lf 117111478853827)) (node (lf 13503584176538181550126) (lf 1130534358286712852) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 85769020735499) (lf 891789696731185164) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 125905692565667) (lf 1026915281496997932) (lf 125905692565667) (lf 125905692565667)) (node (lf 647243) (lf 8412724213885960978504) (lf 647243) (lf 647243)) (node (lf 2056411) (lf 1130507971080994852) (lf 2056411) (lf 2056411)) (node (lf 100064887291958) (lf 765696601867157530) (lf 100064887291958) (lf 100064887291958))))) (node (node (node (node (lf 286739) (lf 9329164346) (lf 855775192826560544) (lf 286739)) (node (lf 319497) (lf 1035933474257109044) (lf 319497) (lf 319497)) (node (lf 5839167571) (lf 14630469718) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 1103492970520854566) (lf 3219847) (lf 3219847))) (node (node (lf 24740957921293) (lf 9329000534) (lf 24740957921293) (lf 24740957921293)) (node (lf 105564995944592) (lf 8412580088802280210486) (lf 105564995944592) (lf 105564995944592)) (node (lf 1126020867820241050) (lf 126450951569494) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3424565) (lf 7305541231908302716936) (lf 3424565) (lf 3424565))) (node (node (lf 117108525670533) (lf 8486322014807327686684) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705591) (lf 109958276907066) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365720846534) (lf 1103490769484300296) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342703) (lf 7231979435594699227144) (lf 3342703) (lf 3342703))) (node (node (lf 990895282651824268) (lf 1116987273641361452) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768159698950) (lf 1116998268757917760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 1130534358420930582) (lf 2007219) (lf 2007219)) (node (lf 1035922481624170540) (lf 8781559983183671934988) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1335443) (lf 109960223178824) (lf 891813892295540772) (lf 1335443)) (node (lf 94569476931722) (lf 15301640244) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311307530437) (lf 15033417824) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 134702523875376) (lf 3178765) (lf 3178765))) (node (node (lf 647199) (lf 123152416636939) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 12214681654) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832803997) (lf 8486529217773582450784) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7231799291609604079624) (lf 3350935) (lf 3350935))) (node (node (lf 14564139159) (lf 8486367050803601473564) (lf 14564139159) (lf 14564139159)) (node (lf 175926222913568) (lf 116556688949306) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030211084363) (lf 1103473177566429196) (lf 61030211084363) (lf 61030211084363)) (node (lf 3416479) (lf 6272559594774731063308) (lf 3416479) (lf 3416479))) (node (node (lf 53330676293663) (lf 864785694911365164) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933166948361) (lf 1035933475868033088) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040053) (lf 134701180551200) (lf 2040053) (lf 2040053)) (node (lf 125351036878859) (lf 882786895388737556) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 11074084997) (lf 15301640203) (lf 7453340380972290916390) (lf 11074084997)) (node (lf 97318390292621) (lf 8456421428) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 116556688965716) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 134704671424600) (lf 3293463) (lf 3293463))) (node (node (lf 2214731785) (lf 126452293746699) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 8486484158687564480566) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101296856) (lf 137997837049864) (lf 15101296856) (lf 15101296856)) (node (lf 3162443) (lf 891787497707929608) (lf 3162443) (lf 3162443))) (node (node (lf 85231410240267290920763402) (lf 136349911810076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1117018059967332410) (lf 14161584323) (lf 14161584323)) (node (lf 1941733) (lf 1130493676355878932) (lf 1941733) (lf 1941733)) (node (lf 864776894657298443) (lf 7010456379322219577356) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 11476983971) (lf 9150539918246993887276) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 8486457146985404858440) (lf 58829979607107) (lf 58829979607107)) (node (lf 136356019617974) (lf 134704670638112) (lf 136356019617974) (lf 136356019617974)) (node (lf 981884783653765174) (lf 828753600967917590) (lf 981884783653765174) (lf 981884783653765174)))) (node (node (node (lf 1630343) (lf 1026937269984591883) (lf 909831590682116158) (lf 1630343)) (node (lf 7449485359) (lf 12214288438) (lf 7449485359) (lf 7449485359)) (node (lf 14564368585) (lf 1117009264277127252) (lf 14564368585) (lf 14564368585)) (node (lf 3260711) (lf 1130522267014070342) (lf 3260711) (lf 3260711))) (node (node (lf 12013707411) (lf 9150359765465805717532) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 1116992771602710582) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 125909316706469) (lf 1130488177992351752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277151) (lf 7969741112153366380552) (lf 3277151) (lf 3277151))) (node (node (lf 15944730714125) (lf 1008892086894460956) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 116561118134336) (lf 117111478853765) (lf 117111478853765)) (node (lf 1958065) (lf 1103472078725873686) (lf 1958065) (lf 1958065)) (node (lf 85770967695388) (lf 6494001588452941152268) (lf 85770967695388) (lf 85770967695388))) (node (node (lf 1026915284114751620) (lf 1116987274044571692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 909391) (lf 8486529204579442917448) (lf 909391) (lf 909391)) (node (lf 2056413) (lf 1130512369127571492) (lf 2056413) (lf 2056413)) (node (lf 116557292929082) (lf 891797393312579610) (lf 116557292929082) (lf 116557292929082))))) (node (node (node (node (lf 1106053) (lf 105558888153099) (lf 909831583300042784) (lf 1106053)) (node (lf 401417) (lf 954873077803057204) (lf 401417) (lf 401417)) (node (lf 14295916739) (lf 16643981398) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 1103512761730449446) (lf 3318163) (lf 3318163))) (node (node (lf 9887652997286160605194) (lf 9329164374) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3557187603) (lf 109963377180726) (lf 3557187603) (lf 3557187603)) (node (lf 1810525) (lf 8456585302) (lf 1810525) (lf 1810525)) (node (lf 3359031) (lf 6124985639985762959368) (lf 3359031) (lf 3359031))) (node (node (lf 10256777031044682629126) (lf 864776894657544220) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 96114251527134608856825886) (lf 704570) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1108016365720617126) (lf 1103500665089097736) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506547) (lf 7305793433487435923464) (lf 3506547) (lf 3506547))) (node (node (lf 4228128799) (lf 9150404810258172526636) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 8486484164185122619456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023603) (lf 1130494776270176282) (lf 2023603) (lf 2023603)) (node (lf 94567329153068) (lf 6272586620770541846548) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 872488965) (lf 1117002667811340360) (lf 7453250308979743342630) (lf 872488965)) (node (lf 26941055131661) (lf 1032244) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 15301853284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 1103490772168654896) (lf 3162383) (lf 3162383))) (node (node (lf 1302673) (lf 123153758814219) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 8265096208204882935862) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523620439) (lf 9150621011627589025888) (lf 8523620439) (lf 8523620439)) (node (lf 3473729) (lf 6051225685288554807304) (lf 3473729) (lf 3473729))) (node (node (lf 14564139145) (lf 8043681221830785957916) (lf 14564139145) (lf 14564139145)) (node (lf 106115624304824) (lf 7114244154) (lf 106115624304824) (lf 106115624304824)) (node (lf 61030076801067) (lf 134702523580428) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539325) (lf 7231790286609372577804) (lf 3539325) (lf 3539325))) (node (node (lf 10625612834976808796176) (lf 900814491930394668) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502125765) (lf 116561655005256) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523817079) (lf 134701583253536) (lf 8523817079) (lf 8523817079)) (node (lf 136347495333899) (lf 6494001592850987663380) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 13221601413) (lf 868363) (lf 7969885243834116915238) (lf 13221601413)) (node (lf 103915728511117) (lf 1117012562409111604) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526963769431) (lf 9150566961834990714964) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 1130512370872401982) (lf 3244315) (lf 3244315))) (node (node (lf 11879456909) (lf 8456585223) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 8486511180285328752694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 134701181263908) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 6493992579054663139336) (lf 3293515) (lf 3293515))) (node (node (lf 87421711769747) (lf 981870486714236956) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235342531) (lf 136347495776314) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 1103478675661520916) (lf 69826438324327) (lf 69826438324327)) (node (lf 954848892238331932) (lf 7969687071156861091852) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 15235113123) (lf 1116987273641639980) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1008916274136924232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905708437688) (lf 1103473179177041956) (lf 136905708437688) (lf 136905708437688)) (node (lf 1035927979182309430) (lf 828755799991205910) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 13490004101) (lf 1117009265149542484) (lf 1071965575314260038) (lf 13490004101)) (node (lf 4228243495) (lf 1008906378532044854) (lf 4228243495) (lf 4228243495)) (node (lf 16711885001) (lf 119853881704534) (lf 16711885001) (lf 16711885001)) (node (lf 3260715) (lf 1130522267282505802) (lf 3260715) (lf 3260715))) (node (node (lf 14161207443) (lf 85767678754844) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 105558888153146) (lf 12953559213) (lf 12953559213)) (node (lf 1099004218327990436) (lf 1130493675550572552) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391845) (lf 7305676339897124077576) (lf 3391845) (lf 3391845))) (node (node (lf 86322065875085) (lf 1026906485403975708) (lf 86322065875085) (lf 86322065875085)) (node (lf 954873085387358340) (lf 125357211287616) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 958563) (lf 1130496975025029142) (lf 958563) (lf 958563)) (node (lf 94567328546860) (lf 7453232280287582666764) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 6912663591) (lf 100062672109620) (lf 6912663591) (lf 6912663591)) (node (lf 13893198023) (lf 1035937873914544200) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 1103512761596231716) (lf 2007229) (lf 2007229)) (node (lf 119855827861562) (lf 6272640667264605274138) (lf 119855827861562) (lf 119855827861562))))) (node (node (node (node (lf 1597573) (lf 1026926277485690944) (lf 7305658340891777351716) (lf 1597573)) (node (lf 58827831877675) (lf 1035937872303685684) (lf 58827831877675) (lf 58827831877675)) (node (lf 981901281160872082) (lf 126458467762266) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3514795) (lf 138001058709546) (lf 3514795) (lf 3514795))) (node (node (lf 774698310208405636) (lf 1035947770123173978) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100067571941522) (lf 900819988146356278) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510321749) (lf 9150593986731289870426) (lf 6510321749) (lf 6510321749)) (node (lf 3359035) (lf 7969660047360073564168) (lf 3359035) (lf 3359035))) (node (node (lf 12282159251) (lf 1008892084880883740) (lf 12282159251) (lf 12282159251)) (node (lf 12886466742) (lf 15435874362) (lf 12886466742) (lf 12886466742)) (node (lf 8121016393) (lf 1103463281961631756) (lf 8121016393) (lf 8121016393)) (node (lf 3424633) (lf 7969885227341442498568) (lf 3424633) (lf 3424633))) (node (node (lf 253979) (lf 1026915279751823404) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 1859795) (lf 134702523695130) (lf 1859795) (lf 1859795)) (node (lf 9328607284) (lf 7305604288900155785236) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 1409392645) (lf 14228217940) (lf 7969786164642314584102) (lf 1409392645)) (node (lf 26941055082509) (lf 1117009263874179124) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834291348) (lf 16643981418) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 1130522265537675312) (lf 3293455) (lf 3293455))) (node (node (lf 1302663) (lf 1117018059967332363) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 1008906378532274230) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913288357932333383710) (lf 1117015861346893920) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3178821) (lf 7010456377123196321800) (lf 3178821) (lf 3178821))) (node (node (lf 972878684649324680) (lf 900805695837372444) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1597507) (lf 1026940568519524410) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609002) (lf 1103490769752735756) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441023) (lf 8781316788803793485836) (lf 3441023) (lf 3441023))) (node (node (lf 1335331) (lf 123156845821996) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 125357748158536) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523800679) (lf 16845832224) (lf 8523800679) (lf 8523800679)) (node (lf 9329164340) (lf 7969876226739257507860) (lf 9329164340) (lf 9329164340)))) (node (node (node (lf 1105927) (lf 16644137080) (lf 855785095679164458) (lf 1105927)) (node (lf 8707709976289488486564) (lf 1035953265466703924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426865737) (lf 9150593983432754987092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 1130522266477199422) (lf 3490077) (lf 3490077))) (node (node (lf 1450129) (lf 136348502573176) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 8486529194683838267446) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 138002266234954) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 7453223270889304653832) (lf 3490133) (lf 3490133))) (node (node (lf 711654513434574986) (lf 1116978477548617756) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 69826438291535) (lf 1130507970007253012) (lf 69826438291535) (lf 69826438291535)) (node (lf 1008892084880637963) (lf 765688905285763084) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 3557138469) (lf 8486511174787770613804) (lf 3557138469) (lf 3557138469)) (node (lf 119860392116362) (lf 109959619199048) (lf 119860392116362) (lf 119860392116362)) (node (lf 1040507) (lf 1130500274499485732) (lf 1040507) (lf 1040507)) (node (lf 100064887128118) (lf 7305766419586253045782) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 221195) (lf 119856096297046) (lf 8781541996272953114686) (lf 221195)) (node (lf 4362477615) (lf 1116992771199549494) (lf 4362477615) (lf 4362477615)) (node (lf 6241869851) (lf 1035951066443415638) (lf 6241869851) (lf 6241869851)) (node (lf 3391789) (lf 5460866824533992112136) (lf 3391789) (lf 3391789))) (node (node (lf 46732801187861) (lf 85770363109404) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 1035933474257109050) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 1130496974085505032) (lf 7449927751) (lf 7449927751)) (node (lf 3359083) (lf 7231916385199915925512) (lf 3359083) (lf 3359083))) (node (node (lf 121506572230797) (lf 1116978477548781596) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696404100) (lf 954868679890862144) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007699) (lf 138001058545686) (lf 1007699) (lf 1007699)) (node (lf 11543863340) (lf 7453250294686092181516) (lf 11543863340) (lf 11543863340))) (node (node (lf 126455045701766) (lf 125351036928052) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695945) (lf 14227783764) (lf 1695945) (lf 1695945)) (node (lf 1126034063100707004) (lf 1130500274633703462) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 125353654517818) (lf 7453232287984164061210) (lf 125353654517818) (lf 125353654517818)))))) (node (node (node (node (node (lf 155659) (lf 136348770959418) (lf 765702099425329184) (lf 155659)) (node (lf 319525) (lf 12885426228) (lf 319525) (lf 319525)) (node (lf 1843345) (lf 14227947604) (lf 1843345) (lf 1843345)) (node (lf 3162371) (lf 1130511269750145062) (lf 3162371) (lf 3162371))) (node (node (lf 1400971) (lf 126452897726550) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 864791189785149494) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 125351439925334) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309873) (lf 6272523563778688778248) (lf 3309873) (lf 3309873))) (node (node (lf 10537312389) (lf 8043600157037493141532) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956063) (lf 981894675969933370) (lf 69823350956063) (lf 69823350956063)) (node (lf 127008828350631) (lf 1130507969201946632) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260783) (lf 891813890416492552) (lf 3260783) (lf 3260783))) (node (node (lf 990895282651873428) (lf 11543150636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217785703672605851654) (lf 1008911876090413120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056437) (lf 1130514567211335702) (lf 2056437) (lf 2056437)) (node (lf 1026915279751708679) (lf 7305793435686459179020) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 1204363) (lf 105562176995392) (lf 7305703376888051138596) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 704564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400632852) (lf 126458870415456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227913) (lf 1103500667370799146) (lf 3227913) (lf 3227913))) (node (node (lf 647185) (lf 119855223881739) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 1117012562409242714) (lf 14832853149) (lf 14832853149)) (node (lf 3522875) (lf 6272568599774962565128) (lf 3522875) (lf 3522875))) (node (node (lf 14563860629) (lf 7822284264148849655836) (lf 14563860629) (lf 14563860629)) (node (lf 35738356162593) (lf 1008922871206674490) (lf 35738356162593) (lf 35738356162593)) (node (lf 827465) (lf 137998104789004) (lf 827465) (lf 827465)) (node (lf 3219847) (lf 666609712812425228) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 864785692227010604) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 8486529200181396406336) (lf 48933166964745) (lf 48933166964745)) (node (lf 958565) (lf 1130514567479771162) (lf 958565) (lf 958565)) (node (lf 9060401204) (lf 765693303332274196) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 4630814725) (lf 15033491552) (lf 972878685722574886) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 126450683002932) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7986667591) (lf 1026937269984608340) (lf 7986667591) (lf 7986667591)) (node (lf 3211543) (lf 138001998348358) (lf 3211543) (lf 3211543))) (node (node (lf 1140957193) (lf 126453166194790) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 100064014549046) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288929) (lf 126452293779558) (lf 6510288929) (lf 6510288929)) (node (lf 3227975) (lf 765686706262507528) (lf 3227975) (lf 3227975))) (node (node (lf 50029725442067) (lf 125354795368476) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644392003) (lf 1026943867054456890) (lf 6644392003) (lf 6644392003)) (node (lf 7315742821) (lf 1130488178797658132) (lf 7315742821) (lf 7315742821)) (node (lf 85771235524636) (lf 6125012663782550487052) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 11476967587) (lf 11543756844) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 954873077937373256) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712130791) (lf 138001997414432) (lf 16712130791) (lf 16712130791)) (node (lf 100064618528822) (lf 7010456384819777716246) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 1122439) (lf 116554004594699) (lf 7969903263730184568880) (lf 1122439)) (node (lf 3288719403) (lf 8456585268) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930389) (lf 1026937271729553492) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 1130534361507938372) (lf 3277089) (lf 3277089))) (node (node (lf 5570256915) (lf 8264916049926136627228) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115739) (lf 1035927978309894198) (lf 34638576115739) (lf 34638576115739)) (node (lf 7315693605) (lf 1103464381204840456) (lf 7315693605) (lf 7315693605)) (node (lf 3359067) (lf 7231871349203642138632) (lf 3359067) (lf 3359067))) (node (node (lf 1286173) (lf 981870489130188828) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 900825485704495168) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911055) (lf 1130488178931875862) (lf 16040911055) (lf 16040911055)) (node (lf 85771235967004) (lf 909804095509102604) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 125905692565637) (lf 9150620983040286703660) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 8486511190180933402696) (lf 7449731147) (lf 7449731147)) (node (lf 893021) (lf 1103489671851704356) (lf 893021) (lf 893021)) (node (lf 105562444922938) (lf 101165404782618) (lf 105562444922938) (lf 105562444922938))))) (node (node (node (node (lf 548883) (lf 12885426187) (lf 891803990382395424) (lf 548883)) (node (lf 3288637449) (lf 105560230330420) (lf 3288637449) (lf 3288637449)) (node (lf 6107603027) (lf 15033172054) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 1130514568285077542) (lf 3227907) (lf 3227907))) (node (node (lf 80999653353768227677749252) (lf 136348502523990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 8486367065097252634678) (lf 1466419) (lf 1466419)) (node (lf 1126020867820175514) (lf 1117019159478976598) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3473717) (lf 7453115184498247565320) (lf 3473717) (lf 3473717))) (node (node (lf 954848892909928580) (lf 819740901202378780) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705583) (lf 1117002666804314170) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365720846502) (lf 1130512367248523272) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3482023) (lf 7305766411889671651336) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 105561572687936) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056439) (lf 137999044313114) (lf 2056439) (lf 2056439)) (node (lf 94567328989228) (lf 5682272796012252938260) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1597587) (lf 981894679258415176) (lf 1071957877390688292) (lf 1597587)) (node (lf 11476942986) (lf 15435874356) (lf 11476942986) (lf 11476942986)) (node (lf 121510599237829) (lf 126459138850916) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195149) (lf 138001058758704) (lf 3195149) (lf 3195149))) (node (node (lf 81605370723245044590002182) (lf 123154631311456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437260579116744491030) (lf 12214845494) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008927827197329564) (lf 1026943867457142880) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375425) (lf 7305586267904576503816) (lf 3375425) (lf 3375425))) (node (node (lf 12416360585) (lf 864776897476165660) (lf 12416360585) (lf 12416360585)) (node (lf 106115691389105) (lf 119852807929914) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030211084331) (lf 1130494775330652172) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441021) (lf 6493920523659648335884) (lf 3441021) (lf 3441021))) (node (node (lf 53328528777233) (lf 109962706092076) (lf 53328528777233) (lf 53328528777233)) (node (lf 4899512329) (lf 1116998268758081600) (lf 4899512329) (lf 4899512329)) (node (lf 2007269) (lf 137999715434528) (lf 2007269) (lf 2007269)) (node (lf 125353654517812) (lf 891794094777696276) (lf 125353654517812) (lf 125353654517812)))) (node (node (node (lf 13221568645) (lf 15301959780) (lf 7969849215037097885734) (lf 13221568645)) (node (lf 95119232770189) (lf 1026940568519524404) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603593) (lf 8265123246295321624660) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 134706147819630) (lf 3326231) (lf 3326231))) (node (node (lf 3288473609) (lf 126453166358630) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 981884781439172662) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 137998776573974) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 909801896485847048) (lf 3195211) (lf 3195211))) (node (node (lf 85232590831888008332066826) (lf 10470015004) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 125352782102586) (lf 15235326147) (lf 15235326147)) (node (lf 1941677) (lf 1103473178103300116) (lf 1941677) (lf 1941677)) (node (lf 10470088732) (lf 7231817308207136849932) (lf 10470088732) (lf 10470088732))) (node (node (lf 12013854883) (lf 981879282807259180) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500754599946) (lf 9150539933640156676168) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 138003205521440) (lf 2039929) (lf 2039929)) (node (lf 1008906378532012043) (lf 7010510428015306260502) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 1122313) (lf 1026937272601968724) (lf 972881985465417790) (lf 1122313)) (node (lf 3154468903) (lf 954863182198292534) (lf 3154468903) (lf 3154468903)) (node (lf 16711885013) (lf 1008926169741606998) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 1103512763877933126) (lf 3162411) (lf 3162411))) (node (node (lf 14161191059) (lf 774704906270769180) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 900825483422728250) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307497435301) (lf 134699301470216) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 8781397851398063046664) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 8486529180390187106332) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 12885606464) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941681) (lf 1130493676490096662) (lf 1941681) (lf 1941681)) (node (lf 85770362912779) (lf 828753600296828940) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 125355399856260) (lf 954863182198259764) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695947) (lf 9150611991234194735176) (lf 1695947) (lf 1695947)) (node (lf 2056381) (lf 1103492970386636836) (lf 2056381) (lf 2056381)) (node (lf 116557561364538) (lf 909811792090497050) (lf 116557561364538) (lf 116557561364538))))) (node (node (node (node (lf 1138821) (lf 981890281211904064) (lf 6272640672762163413028) (lf 1138821)) (node (lf 1400875) (lf 109956934729780) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1032278) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 1130534359494672422) (lf 3350935) (lf 3350935))) (node (node (lf 95118293082253) (lf 1008926169741606923) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 7822320307239519846454) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 136347898544214) (lf 6510321755) (lf 6510321755)) (node (lf 3408183) (lf 6493920521460625080328) (lf 3408183) (lf 3408183))) (node (node (lf 10256777044239291965446) (lf 10469457948) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 96114251522628260181950494) (lf 14630469690) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9076870067985174806694) (lf 1130522262853320712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3252619) (lf 7453367386077380771848) (lf 3252619) (lf 3252619))) (node (node (lf 270367) (lf 864785690750566444) (lf 270367) (lf 270367)) (node (lf 1035937878814244998) (lf 981890278997311552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056419) (lf 765696606900404250) (lf 2056419) (lf 2056419)) (node (lf 100059182432267) (lf 828747003763834900) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 1409359877) (lf 109960223506504) (lf 828759099599880230) (lf 1409359877)) (node (lf 24741897609229) (lf 116554004594740) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 15435907174) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 1130512369932877872) (lf 3211535) (lf 3211535))) (node (node (lf 1695889) (lf 123154631475296) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503480342) (lf 954863183674900534) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8523620431) (lf 1035951068054077536) (lf 8523620431) (lf 8523620431)) (node (lf 3506497) (lf 6125012661583527231496) (lf 3506497) (lf 3506497))) (node (node (lf 101165137297544) (lf 8412616103305648078876) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115624304816) (lf 136347495612474) (lf 106115624304816) (lf 106115624304816)) (node (lf 61030076604459) (lf 138001058463756) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 7305577262904345001996) (lf 3359103) (lf 3359103))) (node (node (lf 10625756950164884652048) (lf 116559775957036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 110514274869385) (lf 13422477384) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147495) (lf 138000118136864) (lf 8121147495) (lf 8121147495)) (node (lf 136348770959412) (lf 828753600833699860) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 11074183301) (lf 1138794) (lf 7969903258232626429990) (lf 11074183301)) (node (lf 103915460010125) (lf 119855223881780) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882121) (lf 981901275455766612) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 909831586185822270) (lf 3277083) (lf 3277083))) (node (node (lf 1187981) (lf 9060728938) (lf 1187981) (lf 1187981)) (node (lf 9076626847213796245654) (lf 1008906379203444790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 137999850315814) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 828752500516749320) (lf 3342667) (lf 3342667))) (node (node (lf 120407194837147) (lf 1008892084881113116) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 8456585274) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833839) (lf 1130500273425743892) (lf 61030076833839) (lf 61030076833839)) (node (lf 85770967367708) (lf 8781343810401557757964) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 8338730055520019054755) (lf 981879283881033772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982089117834) (lf 1026930672914841672) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1121531563521802424) (lf 1130494776941264932) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 100062672109575) (lf 7305703369191469744150) (lf 100062672109575) (lf 100062672109575)))) (node (node (node (lf 900799099506311300) (lf 116557293273172) (lf 7305793463174249873470) (lf 900799099506311300)) (node (lf 7449468967) (lf 1026920777309962294) (lf 7449468967) (lf 7449468967)) (node (lf 1117015867454554312) (lf 1117012562409111638) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309867) (lf 1130534361910591562) (lf 3309867) (lf 3309867))) (node (node (lf 14161240211) (lf 1035913683047710748) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 981890277923356730) (lf 12953559197) (lf 12953559197)) (node (lf 9003074083391570215076) (lf 1103473177297993736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424613) (lf 7453250292487068925960) (lf 3424613) (lf 3424613))) (node (node (lf 103914386186389) (lf 1035913683316555804) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026930679425286276) (lf 126456722931776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007735) (lf 1103478675795738646) (lf 1007735) (lf 1007735)) (node (lf 819749693805658123) (lf 828755799320117260) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 88859811120685952352403462) (lf 109955995090996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 1117002666804592712) (lf 16040714443) (lf 16040714443)) (node (lf 1941725) (lf 1130534359360454692) (lf 1941725) (lf 1941725)) (node (lf 119856096297018) (lf 828753601236353050) (lf 119856096297018) (lf 119856096297018))))) (node (node (node (node (lf 1138823) (lf 1035933476740448320) (lf 6494019616045590200356) (lf 1138823)) (node (lf 58827831894059) (lf 109958276907060) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 14630600794) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 1130507971483648042) (lf 3547567) (lf 3547567))) (node (node (lf 774704907479523466) (lf 1035947770391609434) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1387172460461703204) (lf 9150485880549023481910) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321693) (lf 1026940568922259546) (lf 6510321693) (lf 6510321693)) (node (lf 3391803) (lf 5682272789415183171592) (lf 3391803) (lf 3391803))) (node (node (lf 12282224791) (lf 1026906483658801180) (lf 12282224791) (lf 12282224791)) (node (lf 12886466718) (lf 868410) (lf 12886466718) (lf 12886466718)) (node (lf 991335) (lf 1130484879725854732) (lf 991335) (lf 991335)) (node (lf 3449251) (lf 8781541966586139164680) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 1035922479140782124) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 8486511185782886891584) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859763) (lf 138001058578458) (lf 1859763) (lf 1859763)) (node (lf 105557411659787) (lf 7453178241490100633620) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 2483134469) (lf 1106006) (lf 855785095410728998) (lf 2483134469)) (node (lf 59926403915789) (lf 116556688949300) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973401671) (lf 1032298) (lf 5973401671) (lf 5973401671)) (node (lf 3326223) (lf 1130534360165761072) (lf 3326223) (lf 3326223))) (node (node (lf 1695879) (lf 1117018061242564708) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 1026920777310191670) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288354633530064926) (lf 9150621013826612281444) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3195205) (lf 7305604282303086018568) (lf 3195205) (lf 3195205))) (node (node (lf 118759605059720) (lf 116558702215196) (lf 118759605059720) (lf 118759605059720)) (node (lf 4765294659) (lf 1035947767908483130) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261412394) (lf 1130514566540247052) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539327) (lf 5682272791614206427148) (lf 3539327) (lf 3539327))) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 126457259802696) (lf 14564270277) (lf 14564270277)) (node (lf 8523800631) (lf 138001460477984) (lf 8523800631) (lf 8523800631)) (node (lf 100064886734902) (lf 7969885233938512265236) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 73735) (lf 1106046) (lf 909828291207708714) (lf 73735)) (node (lf 8707655931444491223180) (lf 1117018059967332404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769417) (lf 1008922873220038740) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 1130534361105285182) (lf 3522845) (lf 3522845))) (node (node (lf 1204243) (lf 136348771008632) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1026920777712959542) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 1103458883646619656) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 6272640657369000624136) (lf 3539285) (lf 3539285))) (node (node (lf 8043492070650799079562) (lf 8265123215508996046876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 900825484362317888) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291503) (lf 1103489670777962516) (lf 69826438291503) (lf 69826438291503)) (node (lf 1026906483658555403) (lf 101164465258508) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 6778363941) (lf 9150593961442522431532) (lf 6778363941) (lf 6778363941)) (node (lf 981897982089117834) (lf 8265123239698251857992) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007723) (lf 134702523777060) (lf 1007723) (lf 1007723)) (node (lf 1116992772475125814) (lf 7969849206241004863510) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 352267) (lf 123154362794070) (lf 7969903271426765963326) (lf 352267)) (node (lf 4362477613) (lf 100064014319670) (lf 4362477613) (lf 4362477613)) (node (lf 51133398212635) (lf 123152416637014) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457325) (lf 5534653800828964536328) (lf 3457325) (lf 3457325))) (node (node (lf 10182981046450943836164) (lf 819740897981153308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 105560230330426) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449927719) (lf 1130500272620437512) (lf 7449927719) (lf 7449927719)) (node (lf 3391851) (lf 7305703361494888349704) (lf 3391851) (lf 3391851))) (node (node (lf 103914386137229) (lf 85770363551772) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 1007667) (lf 1130507970141470742) (lf 1007667) (lf 1007667)) (node (lf 954857684640038923) (lf 7969759128750899150860) (lf 954857684640038923) (lf 954857684640038923))) (node (node (lf 1035927981061849222) (lf 7114014772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1843407) (lf 119860995244116) (lf 1843407) (lf 1843407)) (node (lf 69826975227967) (lf 134702523793446) (lf 69826975227967) (lf 69826975227967)) (node (lf 126453166161978) (lf 828755800259641370) (lf 126453166161978) (lf 126453166161978)))))))
set_option maxRecDepth 524288 in
private def p30348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x344089913f2287192438b86388d0f17bc84b4615815e18f414186150d0d45060ce81a11acd44e603e807f1b31275e2f789d7063e0c8c15f833aa1f71c9432249d7a1f617bc2f58083226a097403587830bda165c2c780b5031e06a40d389d700fe09cc8a081fb03fa0afc89c804900ee02640c3810100660e3c28651419bba35bc6c98daf01a20fb4888808302ce05a404c80511a9944460309110a1ef02bc87b8622a27f35f403083ed015d44f6035913b857e07ea4ebc06b03f60afc70e46578e12195a306c27300fe17941f3853713ae0894338860d0c6e02bc06884851b1d44e6717820f1a0544de01691010062179406081a907be35e46b78d671b0e08cc29b848513ad43ee2f785eb010644d412e90faa26717bc05a9096a1f7006c6f4c08301ae02726b2cde919ea0e8c6f647838bde17ac3c190fb0106359486d913304ba44d60e6822ea267436c88e8e50a2630c940da512f8d86198288ec32f057e0c7286dcd651bee081c70b4d65a1f61e0c12782531c5638fc03f8267223a063c0d481a71b1a36ac6e990ef00c2034405790db1aca385a887c325054e0c726b2c0d10412346c7288d65221d44b6041809a9acb04bc6e981691ac9436e03581c521b607ea892c1990225447687d878304a644162f78323063e0b6c19d50fba1f602e488250fb9a86374c064807b0bde17b48928e2b223a441405e81a9034e36346d5818902d6039403090ef21f6443c057826f1c2e07ec15381130c8a191c304860d0cc2194c0db814f029a12cc10f897ea20b1e0c8829122a23b1e0c891911d220b441418f511d9a861e0c6e9802d220236ac0b591251c5617bc2f58263038a385c13780630062032487d807b0bca03040d483df1b1a39dc87780e5090a4472895c7270ca544966a187832246374c06490fb00f608c42f2824b045e37dc0168031007e44046d5816b011e18b43048651224a0c7c06081a907be363473b912981ca449e242814ea24b1e0c88291238bde17ac890c26104ca447e04381c7045d1b0e39286c2a23b053c057865322371c9c31b47838f06394288cc661036d443e0728061221d445e18f80c3064a0f8488ac1b5222702bc87b8660a21b1794885c08502c143ce879816b0106350a875c59b0b1e01a403582d721d51e0e3c18e3f065e0c7c883c0b505191e0e8818e2b0f0608cc6fb82351a86014c0418dd3220e346c88681670132442c874510d80be034487d826700fe44340d481a71b1a36ac877911181ca02bc887c6350c6e18e4304860d0c2219843298649036e053c2588114a21b0c8c885c2bf2213082470b510780a6020c2f785ed01a607a404c802d025e061c880c1a721bd19b632587090cd943d632287250c45239e33186418e4e19023c1d0f51ca20cbc71f878311ce07ac6fb82031c2e0afc19150f5863e1e0e88085e50f0602d40d481a71b1a43d473b90ad1ce211244e75105865e3942881c087045544062f280b90182069c6d590fd890a43f287fc73b0dff1cb437f50fd87b639da87cc5e521f107ae0f5801b03e143ee0c785e50322064c6d58d8d13a7021487c48e793a643ac47350f981e2059287bc7250c6943d66d58dd321e617bc2f685e5090a23940c4818700a20272879c16702d205ac6b28d4321e3014404c50ef8bca0fa41f290ed9ce242b473b50eb817a0c8a473c9d3063a0c8c0d388e71a3639441978e3f0412083c70b90c31bed239e7288dd31b5617bc2f68135025e39ec2668d65030e131c0b488e6a1d302d419150e780d6430e0e281faa12f0cec18f49d393a617ac2cb858709e613c484b83bf135d425e02d90e70b2e163c1d48e71212e436c28749d393a6430a873d0951a3543960368349072d438e00e90e1806207a239bc04f2129188630287370c421ca639485e8a187163c2c385d31389274e86189d2a1bf179486ec08502c9274e86d8e7b0b2e163c6c6850f0882147c4e950db857e3942861c2c11ca11a6e2b480c1063d187e30f869a8c330bbc34e869f0c4218643448697053e081c15841d1a1861a720e7c1cf03a2168a86cc1f51fa5435e2d6846b0ba5187630e8720a1ab16c42fe50bba1761a72869c72d0d1543462d682df0bad433e378861d0d6e0caa0e4c1c90065433631086aea1971abc34ac7390d29432623a90b8a18f06c4195468d8212061a30dc68d0656186c35950c58e6e430e39c8688a1830a840e5c5e903961a3285fc5a50ba142f614881f505611b6e38f86da8dcf1b9c39c86588dd31ba437986a4a1771ce438c50b98b5a174a85bc71f0d190a2e14580c2a16b0bdc2fe50b38b5e13c42fb8434a16316fc18282b0a15f00640178374a15b02241fa835107bd42ae6048525180542a60368392a14f1b24852c7090c95428e05d80bf00651bde2f486f703971c7c39741c98392072c2d150a180da0fd41c9509f805e043a2ecc5ad0bb1427603380d900ed426e2428d12a13302241a583d6a12f0fc403683b306920e5284ac06701b60f0403b509380ce0fc41dd839487af0fbc1eb509187e20eec1c9508f8bd20ca4395872d0d61423639c87288deb1cb437a440387f6100c061508b8e32422639c8736a10f16742c981fb0a252e8e2d285bb0ba1105620a841700652e362d285d10af60a7a5b0c5e3052e0bfc1764b5f96be115422b8b6096bf2d7c22f8b8696d32e345d1845316d1) (ReplayFast.packedGroup 6 0xcdc6c786871ad60aac6d990c31b5e2a7653389eb83ba0a1c4f543118d3a18644d591b905fa17bc19a8d8f19a635243438d6b061e0c4467847db803201243ebc18d02c50c466a485ed0b0e1664170813515d210dc6e78ab7084211746e183c115390c3e07085ef0c3226ac8dc82fd066a29245758311061e1f6c3eb869d0bb601bc08982e10272192c4fa8ae908961c2414985b50ba219d438d872d0d161a7c14f82f303b60774112469d8c321a7452444b995860c3464a41b98bca0c241868ca9096212e488981b88d3b17bc4d591b905fa0cd42f685e50266133434e830d195232542588cba9c2717b42668d731b66384c22084c718fd1f6646b830d0fb1471e2f7812f066946c62f78125066946162b68d8c99b70b8419a461d8c3a1b7230cc619149317945a08a4916ad2ec6197831c949312ec59a46198c321a762f28acf239a2baa30cd1b10bb60a5c34e81d90c320c7466d9185141d18668e38bb10b7e17942ed82e123a218645244c87810a17940b281610bde17b4016801901d6321c0f44c9f898e11042668c7e990f094c0c6469d97620a5c2ed91d70b560bbc34e87390d120a7c0f085870b2e17ac27985e5193e12ec64351d797621794524ca530976292230cc5a5052e18625d8c2970bb62ec466585a50b7618645334bb1a3622ec417091c79c82469c6cf51b18b0e165c2ed85eb064a0c7466d91c7052e0bbc34e87390d1246c4533829f23ab07640f091d389e633128d8c5db052e0bbc350871f0d3246c410590b0a3a3332c2f28ca70976324a8e7c5bb0562082c19451cd89762b0a8e5c27b2393154c2b851c7864a0c7466d85db13ea0a4c177869d0e721a24357829f04220ca28e2c71f0e39470e31e80aea38336843438d7ea37f0b6c19a51bd8d0e367a8ddc72d0db146be2d5829305412a461ef8e5893570c9454891af16ad26864d089eb060226aa8dcca9115fd46de6ca8da10b36163c6b382d905562a4453d51b5865e367a548ca9105fe0c345d84a9195d60c0454851b3a19a0bba8d8d097219b0ca4866869ca35f0c1453d51ad85260a7a8d5ce5907ce397a8d4c0850455469e0d38322a34b465c6b34687834a1a1a8a6c0850bca45328d1c0850bca00d401b8d391aba4536075817502c5425e14b830d05dd269e6cc85371b4d027e13d89a70c1a027c1058e00934f027c13d85ef134e425a84dd09b19d9269e04f910304f617bc060818f034e06a42b4913906764534285831d054e269c72383e904fa0a046be8d9f089203948c349a78bca26b44d484bb134d467e1f980c2a313099c1348dfaa2c30fa41f2918891df083c6eb48e181a64582304c0eb2201027e13d820b0c120bf42f785ed233e46740d3809f030e041c0978211042a33e467a81c503d1027e2a985db013e238447788e311da16ac14985b504221814862829e813f02d405c809f025e43c48d191a502d6085467851a5842a33b28d1c21519c143c605a80b921e1027e04f91a1a342468c68f81691a45468e0b7816b1a8d46866a48d8f02da349a8ccc5ab2331467e17082df0639467619182db063d466e6e581931b0d46661499184a32f044c07280e11a8d446e11280af223619c28cac5e51c4a42b471151938386140c0fb51918e2e19aa8c7c1131ae94636101820919e9462e33286278e2e189a308c5e51a2642b468746098f0609b4306918b0c2244fc30481a90d0e0b046ca831d1b660c940c88129024a33e46a8805f02d24452304c60d227e18446b98609032636ca89fc07900fa01fc6ca8dfb034e44fa308c0d11b6518263068d7300c21e0c8c5826d015e18d431c86090c221984324918d1bf636cc8c080610bca044c08a82a7063a0c940dd8449096212d47058ca9215a14dc707518d810e08bc0e382111bad462e2f283e707d6462670790ad1c15461e03080af228604628c0c0df01ca46028c2c29f03a20bba8c1c7390d3946068808d94a2ff0304191517d8bca45ee04483daa2f303440678cf0a2ef020c04e5175832606646c751738bd615c28b8ce0f0a0639a28b7c7270c5d45b62f28d951b4e140c8568da4a11b160c2f4908d0e2145ae02980988cd319a48b4c7270ce1459e0c8816b22cb02bc04891638c6a1c9431651618106012404c515f8bde17b48aec123030d456e2f785ed0092012c0c5515187de45428acc3e707d639a230bc6cb015e185c31f51578c7202ba8aac7170d8d454e03180651c154546041914f8bca0f6a8a6c5ef0b36163c16b833b0639452e71b9145868611241c6513fa1be44ee016822ea26f17941f383eb21f338e48568e3693af14dc1a1848507a91a1e04290f88c1b1a1c89191030f0618344eb8e1c9c5f192408949d78f061a1c30685ef00fe275c19d831d063e0a9c167818f034e44fa4ebc7830d0e183471748e581120fbc061460da246440c03585ef0bda179415f832303f602e4060818f034e00c40de81c503120f7c4eb860d1b72366c6998ddd1c3238e40b58485046e2392306c061227244dc89d860d046608d4695513b84da372c69f8da701a205ac1f69110a26f17bc2f681890bca34c46ed8d991b6e389411e816b090a23924ebc1a90172440c89b8d748d0f01ac4eb81c522761e0c2f78687031e06a40d3833b063a0a9c8a25149a28602ba8a3c7170c9145160419135227238bc89fc26d1afa36f46cf806101ca)) (q (ReplayFast.packedGroup 6 0xd2c2248d650709376e54e91b31bb5465e54e82a7028617448cb85372366084c6ed51b3817a430a8cbc2a71ade02f402f81fb0402071427d9145232e084c6fb51978a16084c6f6518587460e1a6eec4fb03f935be3438d6f042a35e26b7c6871bba069c6bf820d1ae62a746ba82711ad603340c7805f00fe02bc31e86ef0e1602f41098d6f038a07f427d918522eb180c2b2516b819a45e46dc516387da43ba89ec56d1ba544c62f28ad1060229ca889c6670c96063c05c805f0bca044c08b80df0962058c0b381b6a19b36dc50f8dae9a9b063c05c805f0bca044c0da80df1a99384e1928231051937762f283e507d2361c8568d849a9b059c0b14d479c620aac6bc4d37831e02d42f785eb04c636bc898828c99a71bbc33b4cd19bba447c70c42c185822ec2663ccc71b55287e0e38a1e998f0ba47154cbb87be38e264fc1c704c11b2e35686ca990f020c126822a975f458c0574b678c6e02ba5aac0cd1b652cae07180e11b2a1a1c6b94b0d8bca465c089808501be058a575ce1905d238c254ec087226929260b3816b061e34da50fc087049608b2507c167036927fe0e2913c93eb017c063808f00e6235e31386308e3b039408946d985d2088a345c07f044517462cd858f01320a0c34389f5042a174416c81a7190e08346fe45d18132084c46b828313ea2bac54e806f12fe0b6c10a8acf03de161c2f5859709e216d42d28687010a176c03585290d161744225813901d600cc1b38b0d16ce292450f468b8e361c74396871f0d161b643598a0f06520d742f28301168227fc586829f054a0dac2c080fb165604e424c844b0849283e57f91ad141d2b0e2b385970b1e2b0a4fac21305061a1c6b78b55010a0264153805f00de17bc2cd858f0bd62a744bf8daf019a064c4fa82d9226a098c8a68d4d006e038408986450e4a188c294807296ab084c141809900de2d544bf82db02c208546ee4161810a17bc2f685e5051a02d406a81611707437c075818c96ab0a0c04c8acf03d22bae343859b0b1e00b40e2910105b12ba613f832c959f02142f785ed0bca006402b80530fad2b0e1f8850c956f0c041944a9d850602640378a9d12fe0b7c5324a9d91ae0264141806f12fe0b7c16d85db175e2d54524c3011491235e04c828300de25fc5ab8a6705be332c343859b0b1e27d416c82930b56235c2f28ca9010a161c2cb85eb156e0a7c34986bb0dbe14a428f852517f2331c66281f909e613c41ae805b06d60d9c6358033081e12640758a9d08492ade53385870b2e17ac8ea4a9d889604e2524c29323320bbc10790cc93eb069c8ce497f8d0e166c2c781370c120b52497c73b0d3f1cb434f47d980be03340c981b50226451c33244b9834e0c7a141c2831a8e12e43ec8cec897312e447cc2151b351f660978d9e89730a0c6a384b90262048c6d48d8f1ace1a762f68c9e897333b425c82831a8e04cc6cf44b99b520ec425c468580da0fc41a483928cdf364c30cc0d504a60a3225cc05f0506351c04c82a7042608346cf8d931b2a015c0e282c3057e07a46b38da10462094c12591751b1e348c6cc9139019a00d413880730c461c94322866f0623044c00682248507367c04c8d8f050606548a082c11b410a0e1418d9b0bde17b407d81871b3e026416d831123420c3c6c980d501060a9c30c8da10d0a0b0c6b39135051a01848cb8d99227208c4325827103821c2425c46858132367c16d8d95236e08140948cec8c330a0c6cd85ef0bda03ec0c38d9f01320b6c18891a1061e364c06a82a7057e0b046ca8d67051a018c0df9197046209343258d9922721c2413784b98cea0892188c5db11f224bc4bf892105260c048d942838bde17b407d81871b1e02646cf82db0bb60a0c47c892f12420c9c8cc8da104060afc6ca42839b1e17bc2f680fb030e02646cf82db0b0e16648d08083050610dc18883271b420b0409c804901a6026a188c311141d0a0e07d91a11b1e034404c8d9f054e04b409a8d67228233b40309197041e08243228d931b2a1c9402982bf038a1a146d081e904d60c9c1188282862303f45c1430f81060354129916a8373471435940998bde17b434e8099030e292430c81b9061a25fc2f28ca91a8e161c2cc8a6701fa31ac21b8469197612c425c41b98bde17b434e8099030e351c6688619135646e417e83350b0e166448789f501fa2adc21b812d026a359c1878cec81331864524869d062202642f28acf15d612ec25c40998d0e17bc4d591b905fa0cdc3ec830d037202646b990c3153a35ba04cc68703722b0c05a830d010a17bc4d591b905fa0cdc2f685e50132058c0c689eb010a17bc4d591b905fa0cdc02982530139026605a86871a8a021400c815513d625fc0b78d2104a60262561c687037217bc4d591b905fa0cdc3ec90df005a07ec6b98c8713d7081c6b741b9861a17bc4d591b905fa0cdc3ec82ab0372437c01681fb14ce321c4f58dd691ab17a438d872d0e5506e6155830d010a1f642f785ed0bca06e40c6897f02c600b40fd8d5102de34ba0dcc0b50d0e02142f281b902c6006404d41b985560c3446a88d90bde26ac8dc82fd066a06540b38ac31aa2384c070813519f203340da81b90cca451c08a4ac3861a17bc4d591b905fa0cd43ec85870b2e17ac86182e123a214948e943118c3229243ec89ab23720bf42f78311061a) (ReplayFast.packedGroup 6 0x17bc2f283ed088a0cdc1568d2b00fa02bc31c87170d8e0f4c6688db31c06383c6fe860321993346104820519a143361938485173534ae0458cd6855b111404582ad19af36541048d9a888b0fb48a4808b031e030405c805f0bca11142e88d9519ae44e46cc89a7015e14dc85683df0c7245b46d2833d06961c5c6d186c72309335e0458b2b943e08146c94445855a11146d98205219911161f69149031e017c03e80af0c721c5c36382ad07a618ec38486ed0c6a1c9431682370352022c05c844519ae45ac3018d2b090a38941158c8704622cac69f516b80fa02e470f822b190e08c45958d389a57063c06080bd0b2e163c25e84c71a56388c71483b90a1e0e62695c08b0bde17b42f28c87143e06244b3816b040a34aa66bc5ef0bda17947018e0f1bf6180c2428c87031234bc0b58966888b0fb48a4818f00be01f405786390e2e1b1c15683d30c761c2437686370e4e1b3c11b81a90bca165c2c785db06fe145c8b58cd71c06383c301848506860f545a284bf097a3294269852d05ce111c22284c5211945ae1f6818f00be01f405786350e4a18b405c8503229e08ac6438a1f046208145958d2aa29f179470f8e250c06121465243d3818202e402f85e507920f7c018833d069608bc7108dfb07a64652156c3ed2292063c02f807d015e18ec38486ab0c6e1c9c36782370352030405c85e507b60ab21e9c50323090ab603e83ed031e0ab472c84850a6e0f4a156c5e50bb6180c1748b45062e2d5c242848308fa14d42978e0f19ba0aa615682a9211944fe2f2913f1b7d452611b81a90116179406680cf018e363c6df8dd31b72349c64391511b6e44fe6e582e9226314dc2428b40846f08dc1068d72a24f02e40de81c3045e35d2889c5371c3d38be1439102846f083411b4e078e5a1c4c2c14237846e36ca6edc5e522620bfc1828b44951317945448b9b061a2bda6a6c4bb15e908de6a6820d1bb608dc1538bb11c0108de6ed82371a9a08348b09181227e022c6ca80cd031e017c38e87d90c9605ac3848d2f0c76321c0578dfb04e615b470b4ddb841a32aa6b7c34908620dd26a8c287066d32ae10a8dfc846f0c9465582369a9b044404581aa9a6f05a40b58d5d16aa34e2655c08b054e0c7408881aa96ab014404d4237819a022c0c7805f046e08346ca807d0e3a191432587250e1218b431d9161015e2d541098dd696ab022c6ca807d064a033405a827d1bfa0c3c1468d2f04622cae01a816b011d19be7158a1f1bed18be2b48e3e846f0c9404585ef0bda062411b866f00fa17bc2f6808b0312017c0c7866f0e3a192438b865501ca059c893862e8cdf022c10482050cde366a317c5ef0bda022c0c48209040a0c0c6f886191c710c0e06080b9229d08de0458167031e030405c805f0bca365403e80e50e3a192438b8655029e12141ed8e0e8117063c06080b90bca166c2c78687034e08346b7830301160b645aa8e031b6646dc7038dfb235208bc118802d0062058c1ef81671c1e020411b8327226237f48898c870e1234bc319808e846f46dc5aa81b50fb2199c59587091aa218cc8a6808f1a5d022e06080b90bca2a7410d91970115086e03f807b010234c48a88e2481172a741818d6f034e063c02f808b1c3e36dc0668237015e18e410d8717000638ba11bca9d04f209ac715856d1c31086e6b78a9d1b6e03340d38e1f0606063c05a80b900be179431a86390e4a1c5c31686610c92044c6a680df064a0c9c0b18e1902ce0a3411b8231011d022e10d83031ade069c0c7805f0116000c8d1811304e24522045c21b060635bc0d3818f018202f405c805f0bca022c0b1802d005e037c1ef81130c961c2431d86c9015e09c413981fd1cb2397c27d850b228a395210dc06f019a45e4063821b1b71022e037808b22d6069c0458acf02ce0c0c6b781430ba2063c02f80af0c6a18e431d82370e4a1c5c384862f0cc219243558235043a045c6dc8e31036e12d418b4acf84e2099c718408b82ce069c0c7805f0116086c11b80af04e209cc2b68e5e846f0c0c6b781a70d0e063c02f85e50b36163c31a86390c761c9438b87090c46198432480730226045c0708237222606dc25a8ad105aa0b7c2948caa846f349c8a68d488437050c2e880cd1a4e45446ed8dca8117059c54e81430ba2063c02f808b018e18bc118821b046e02bc31a87250cc234dc0e28acf03d118be06383031ade069c0c780c1017a017c04789f50c6218bc1ce87170e4e192431b8117015e112413882731caa397c28583989b5f142c2b44303841a069c0c780c10172017c2f28daf16aa380c6d99161236e381c6fd91a9045e08c40168031038e058c1ef8dd702ce383c04083030e4e18bc0478d2f190e083c6fe43038c6e198c05783030369381e1069161034e380c5aa81430ba2063c02f807f04e202bc31c87170d8e381c70785371c2e08542b68dfca36f00d401b8d2f229a35428d9c05f00760ebc0394e07841a45846b780c10172017c2f290ad07be382c19e834b08920e141d18e06a2c317948b04daf818202e42f28daf232f0f941f683e921de15a428583db1cd144f613c8e2a9b5f084c6d74ddb8a6e44f26d7d1970d8e1c5c31c82a7034e063c02f91b31bb637946d7807f04e203340575197854e35bc05e91970426430c6b2c0c10172017c03785e51be242b41ef8ded067a))) (q (q (ReplayFast.packedGroup 6 0x8dc54e8e1c9a6f18ec38486ed0c6e1c9c36786710ca644e40c780c1016a17940d58d3702a2053c00790ed05d2395472f90ad230a3962876c63b0e121bb470f8e231b6e38ac30184bd0982131c71483b9081134de0c780b50172059c87690f121e634dc6df50f38bca0ba43018b44a1e3374c72f90f305d208c40a9800d044543b62f28e1f1b6e2d547158603097a06c48d88b9a8c7f18fc0574ddd890a361a6adc485088d2a466c683e71b0d18be317827104e639546d78e5e8c5f2a7470f8e231b5e44f2307c7170c1d0c5689e8ddc844f089c11b8a9d01ce051c0458315035618bc3c18273079a275c89c818f0bca121454890ad1b9644446c34a9181ce022c11b8a9d2272063c6e391111b09089e0a48167011608dc54e9139079a039c4eb818f00be051c18a81ab0c5e1e0c13980af0c721c5c36386370e4e19c42f28485152242b46e58d8702d205ac6b08d3f061e43c411882269523121406090fc8c5f0f3411b808b0356447407380c11b5e391a18ac237079a039c4eb8a9d028e022c89c818f00be06a40a582e904e202bc31786370e4e194c3389149029a00341118231011608dc54e9139031e017c057863b0e121aac07383cd016a12142238603239a0c524ebc56d22c518be11b8a9d01ce051c0d4814b04e2022c89c818f00be02bc31d87090d5645240a5827105d2179424284470c060c543178dc7215a44fa317c5ed02d206c45a584cd025a049c6ad44478bca43b20a5c5e51caa42b42428e58828f12148ca40e7811608dc54e9139031e017c8a483e901ce36ac6cc918104e602ba0a2c5371cb1039e2f280e7028a2d045a289d722920dfc04585970b1e06ac3c185550a1a2cfa0a2c9d707d245240458237153a44e40c7805f03561e0c0a280af04e6111c0728d74828b2a444eb83e92292051c22391d081cf05144eb83e92292022c11b8a9d2272063c02f814b01ce02bc2f281ab23a61e0a073c9d701ce0f340458237153a44e40c786370e4e194c0a780e50c5e35fa0a5c14513ae0fa48a4808b046e2a7489c818f00be052c5488447015d377670f82731cbd111e11b8a9d0116063c06080b900be17940d5878304e635d42248485088e389432583df0e120cf41a586c9070a0e8c7104a918c721c5c32486350e4a19844eb83cd046e022c0c7805f035644746de8a91036a443c38e4a9193ae0fa411b80c1017a02e42f284851b0e0f7c6ee834b1b01275e07383e92292022c11b8a9d2272063c02f81a91c3e397c13980af0c6e1c9c3678a9113ae3962548c08b046e2a7489c83e9031e017c07391491cbe387c13980af018202f405c85e507be37741a58e52828b05240a2914915221e0c0d48237153a17948e891d384e635d42248c750ab631e28e8ca9103520f3411b911d07d2022c54e9139031e017c05786390e2e19246be8d658892111a548c16701ce0fa48a483cd011608dc54e9139031e017c70f8e5f1b7e09cc0b4816b015e357469c8637061e43c43938de50462182c3388a90844f022c11b8a9d2272088c11381c11bee14dc6b2518187d2452411b808b018202f405c85e523720f7c6ee834b1b452d566db81691aa5111e02f81148607030405a80b90bca0f6c04d84851a7d039e0458237153a44e41f4818f00be452489e80af0c761c2437686370e4e1b3c32985e50bb60c0c8dc91d11c56336471283431b6e46045aa8603090a0f5425e8b45029e12fc299852d098a0b9c073844721192d5611b8a9d016a02e40b3816916aa354a8e8d149060646e40458237153a44e41f4818f00be44f405786370e4e19c417491d3044608c48e851d3a29208dc1bf80bd037a165c2c7850d03f947468a4830323720ba40458237153a44e41f4818f00be44f4057863b0e121aac1bf83cd016a02f42cb858f0a1a080414682a7064a0c4a709c05f015e18ec38486ab0c721c5c36386370e4e19c41d1833f070e13ec0fe8201037a0a9c1118e1306254736192828ca37308dc54e808b234717448cbc9a71b55461629b83d4a30308dc54e8db7011636642f785ed1a6206248b5c16b0bca180c2428966a27b09c489e4ddd8c721c5c363833d0062017c1d18ddd070d456615381faa29315b41e64cbba23a36f2317d11d1af90f3611b808b031e030402f82151b360f3471881a90c1a35e42b48daf01ca13ec71b83a907d2112408a90a707150f3611b8215018202e42f283cd226e38fc6d78e3707c60f6c71c43cd846e2a7410a8e1904e2022c6cd9139031e030402f85e5015e18dc39386530ce21b3c3178e37215a38e40088daf1c7e14dc1e8401184e20ba4007801102a60f34114462f811608dc54e9139042a3864138818f00be02bc31c87170d8e030405c85e5075218bc1c3833d068632ea317c0c109f613f431750fda2fa39a2548c237153a387c0459139018202e402f85e5007207040098225067a14dc54850efa2b239c41f18e76a19b18d40574d2b864e0ba44cb4cab959e09ac70f4237841a32ac2b6823699a3033c2b68db8888b17941f283e91cb20ab68568e54846f08dc0d482ad07a70f4c13b82791c050f4e70b82751cbd0ab68a48237035202e41568e171ba6397c1e98e2b045e071c1028df687a7022c6d5807d031e017c87780af0c6e1c9c3388653018202d405c85e505d2070c111823121e643f40a842ada29208dc0d4818f00be) (ReplayFast.packedGroup 6 0x30c04188a3031214dc3ad8dcb02d634fa889c08b1b6e35d406e80e501861f64041816b1a611c7603e805f0aca275c13980af0c721c5c32483f10e39384e2ad82ad153a01ac13d8223011631d43178e130cde31e2709c47d01ba120c889466f8bca19ba63cc5e51c56477470f4c758aca275c87983f11ca9275e1f983f11ce115961f88e228ab7088c045856506460a9c2b687830ab61594156808b06460b3c54e822300fa017c6ba848304e6361c057918523c218da2adc07d0bca03942248c7518f2156c8c34565855a2a74111807d0116017c2b68315015e18dc39386cf1c2601f402f82ad153a15942b68315015e01ac111808b0bca275c337c2e90fee19ba2b2c2ad153a088c03e808b00be0fcc18a80af0c6e1c9c36785651c27387c23e8483230a39622b2c07d00be02bc31b87270d9e194c05b82ad00d6088c2f289d705d22d1470981530c06399c0079099079e15924ebc6370e4e1b3c1568a9d044601f4045848313ae38928e6c19b23991c7638e8d84a30b0d0c8c244478bca111a878cca91937326c25a8c74a1d717945a28b3b096a2cba723c44902293786143809c93af0d0c1e7444798ea0e2c2aa8c78855b275c156808b063e0cbc87582230bca111c6f080dd090615b40618e0f0f06021c45185371bf537861568223088e15b43c1808b063e0cbc87585e51bc2391c85680dd1c96030c04388a30a6e38726f0c447055a022c18f832f21d6088c2f285970b1e0dfc07387830a2e140c44f866e888f06742234a4981160c7c1978dbc888f0fcc156878301160c7c1978e0101160ab418f832f064a01f402f8277015e18d410287251b7a37843308a4903690ab6111808b0bca111c06e90f107c215b48d5889d055943c622380dd0446022c2f2819d21e215b423e889d1caa01b485691139cb2030c2f280872226228a44ec47d1c0617942cb858f06fe140c28b889d113e030a878c4471c0601f402f83ef07e20fcc72c8e5507a611f41a18503015e18e438b86c707520e1a223c9d7088d37b62f283e122f643ba223c223011617946f6856d088e385c30180dd114a22a40614447833601f402f8ded0ada0f4c05790f106fe111c0368223011617948eec603115219be06e80c2888f066c03e805f015e18dc39386cf0ce2194c111866f0022111a878c3d30446022c2f285970b1e145c8ee91e90c6e1c9c33886530336088c03e866f01ba0ba487881509bdb0fcc1e991e507e237b28f2c2230bca165c2c7837f0a2e479470b860309fa32928f2c2230bca47948f4c50323cf180c65251e5833601f402f80af0c6e1c9c36786710ca6088c33783ef0aca004600883cea3c71b148f0c7270d9d477e04380c28007000c0a951dd8bca39c43018b45114a0ba471191db810e08ac8ecc289018537b611185e51c1639c43018b4505d2388c50f82051bd9475e6fd8c871a5d475669c8c871c3d474e01783dca20b022c88251d1815e450c08a4005815e18d431c87250e2e188c3638073000a0e128e6c143032245046df9181859e0c8a8bec5e5227f02241ef50fd8556397e29b8a7a9c6f01ac0614cdd9b6e321c69340e78b2e163c073466f9c56021c89a8e17040a19ba355c26b04ea37f231ec4fd16a114d62818b5087b702241f783da890702242f284828447088c297c3ef22f9120e1f780dd1c6e0f7a23ec7831cbd0c5e01a809285531214707860305d22d5c29a852f19ba11f4241819d0bb618ec38486ab05520c5a111d0fd090a39dc23e848322c6067403e808b00be460471282730c7a34ac72c8323054e46e405786370c7218ec39387170e1219c432486ab227e088a695ce2505d2180c406880901860374695463da1fa121473b91811c4a09cc8b1819d00fa017c31e80af237303346e551b187e239a456184fd16a518f687e8485230238940ce808b00be18e438b86490aca3964191831f054e46c489f8e0e8acb18f4377870b1cee09cc8b1860307e239a473b84fd0ac908a673b85970b1e08a28c0c485230108a628b917116a5088e0458e0f044639648d8831e8447383c0e1827319ba067403e85db05d2180c1118229062e152429a82a8a303021c8c051b18412392c1978e38a30344d41178e0f038e08146f8514987ee45f289fc2cf0e3a377288ec0cf018e34ca887c2091c1d43f624283f322fa15b410a8e3899a3021c117802319a134ae71c8e2505fa17bc2f580d71b960cdc69f8261046a34aa668c5ef0bd6021c115822f0186071c6684003800601ca71bc025018534de119809e99a3035c1324cbb810e08bc01885e507ee0f7a113c3f30b2e163c043913501cf144c2b4408b8116039c06780c7044e366c69191510ada46e2317cdaf0ada38da1e6c4491b1905162f28d7f1cbe34e42249151028a31d211bc5e51c3e35d471584490c0631e2113c0e7019e033411b8db91976039c06680c71a4e45446e58237153a36dc1138dd30a6e36fc1748b1e844f039c0668cd081cf08dc04580c10bca039c1138da5215a36bc8dc439385d22c5a113c237153a089c8a480c101ce18bc3c18273079a447470e4227a29208dc1e680e713ae089c0458a9d2272063c02f80af1a6e44743c1910f21fa1794856808b046e2a7489c818f00be02bc31b87270d9e18d43928623044e0e4c8c28e4a8727030405e805f067a00141c9839d00e5443e0738e46a1fb)) (q (ReplayFast.packedGroup 6 0x33c001808b0b36163c18f8323065e46f416b40cf8006022c2f280cf1b4202140b2802f07ae000c06791c11b421794042808b02ca037c010802d044e23e42e88081041a380c54e8e1f072614dc23e862f07be194e02f8559015d18be1f083e31b5e39522acc05f0c721c5c324915902250f7e0c98dbe819f089c1ef862f153a0e4c8a481a30bca42b404480030116033c2ac8da4819f1794044808b0ca61564001805f1b36359c89c8dab019e0fac05786390e2e1b1c1f7917d067a0d2c6d183a308920e12329c00300be1a1c6cd91391b56033c1f580af0c6a1c9431183ef22fa0d2c6d1803b074601ca317c22707be1794044808b090215668e9816487bf0f7c2ac8a9d044e000c2e88215119915660d18227111215648878e128ab30f7c1e982270902156410b88ef0c5e0f9c32948efa35208c404085e5010a022c0b280df221a059c47c868700be02bc31a86390e4a1c5c316864913ae08248db808f1a5e093c47749d780be35e46688dfc8ab3275c2ac488987be089c00185d111122a74338868711f2376c89e8ace99570c9c0da4acf8ce21794042808b02ca037c343837f21de000c2e8805f159e020405786390e2e19246b28b2b99ba3632567c05f1c4a361c03f844923a1233671c8e190a6e38fa444c1a307be0f4c1138481010a1a1c47c85e50116059406f837f21de017c44480af0c721c5c32488cd07be089c1e984810d0e1794042808b02ca037c47c837f21de082456748898b1e0dfc2cb8517010239dc6c3917108922222567ce391a8e35e46ab8081230d269e06185ef0bda269a240c00319ad11ee240847b21190f7e1f9808b0bde17b42f283df010a44340b2802101d6030c4d3c0d7031923e606680cf1b7123367238d7287bf089c00188f887272b3c6558e18844f000c2e8808b0bca15b41138da108fa02140b2802f072614dc1ebc3d71cb10e4e1c982278ada022c2f2822707be2a743fa917b0ce10f7e11380030116179446689a7011242b41ef8da5005e05924d3c8cd0ada089c04587f5134d275e2f280850116059406f86870006174402f808107ce14dc6fd8d750556044c32587090c7602bc0668db68ab3068c2f280850116059406f868700be38ac6f6807f22c6192c384863b0ab202ba4d3c00301163694338806d23b523362c7856d0b2e0dfc28b83d3044e000c045805f0bca068c4d383c901120f7c017833d0696437c6d18dab22da0e8c1f58603070e233436387170c7202bc06391511a45269e2b6822701161fd42c7859706fe145c001808b1b56365433880dd0c06140c04388cb01851fd62f785ed0bca1fd2338c0032345089e00185d10116089c54e86711656275a338c0bf0ada2a7433885e50176022c0b2802d03fa165c2c7837f0a191f666ba87d91b6d19c600185d1011636ac24189a6844f000c05d85d10116179411389d70ce20594016822f1657159429b848307e239a2338c3f11b49089e04584830006068c2b683d30176174404585e50b36163c595868702ca0b6401680df045e089c0668b450ce2374a5a2c58f0b2e0dfc28b8ca116892cae00185d11b56365459589a6844f0f8400185d100be089c03f80af0c721c5c3248ded0a6e383c6688d869bdb017c6c68cd11c2d089e1f080bb00be089c6fd8d7501020aac0579143231d376e0cf8d8d1b0e337629b8d7499a30aac0894ca19c56140c6fd4b459c5637ec6ba8b078c060aac5734a4984ea37ea3fac085221a059401080eb018603540c643fb8d86188a1c9c003011617946d08e1f0447021411142278006022c2f28da71c4a088e89d816480e3389450f8df08007000c06680cf1b7201c400180cd149101c60018071019a36fa038c39305d2022c1118003018a089c2f287f71c6e000c11185e500e22c1c1fd90ea844f089c1068e028ab7380c23e85e50b2e163c28b8e550a063282113c3930446000c06685e505d22d042ad90ad044e19c629b8dca844f089c1068e168ab71794111839305d2089c2cb858f0a2e2cfc11385e504462d045a28555000615660668dd28727000c06780cd1b72000c06380cd19b90ab62f285970b1e0dfc281851723cd089e00180cf018a088c04585e507e615b4113911d1c62020c17487f50185004689586c48007004400182ad044617bc2f2855b072618bc33882e916822d142ac83371ba62bae1938af68ce3000c1c985e5235642b46f643938ab6000c1f086711b5e45241c98e5507c639621c9c2230bca0e4a338c0030ce208248b04671855a000c33883e51c252a266ed8a888ce30fa400146539c56021c89a91088c5f44dc71f455b80060ab4045855b07d20f948ca455b87c23342113ccd11c31000e10a800300230ab48824003855a45cc1568e3103360fcc0088a9d0c5e38641d4800280230ab41f98e310336088c03e808b00be1aac05786370e4e194c33886cf044e384c66880111c31089e1568e310336088c03e837f044e3864575800302a60e9c07180e50ab5384e2f290f8800701f402f82ad159e02bc31b87270ca618d43928623042e088c57580029aaf11246bc471da31209bc6fe455b9af238f40938d56855b022c13d82ad0ab60f8438e862f22c51c761bf84830ada43ba2adc2ad011647341568a9d00d609ec1118143011617bc2f685e50ab6384c18f8323064a0a9c167871d0c5e1e0c88980dd0906) (ReplayFast.packedGroup 6 0x248457f91c723410f7e70b8dd31a863634155816b11fd089e2f285db1c5633646fd8d311aea36dc155816b120e23fc487822712250f36287909285cb15b4073808b017208a41dd915f05ca006c024822f05510b9605a80bd00ed0aa62f282a905d21214879891b0ce2374a154ce2b1a6245ac6db4229800617bc2f68d1b213633c48798cfd190e06248b58ce080e3081c03840e7811608a472c8e030182039c23e8e550a06163c2cb85170bde17b42f28dbf090a156c29b8e1f23aa321c0b5818912c508a604582a90182039c73b91710b1e165c28b85ef0bda17943018229194a0ba40a48e2512f6321c0c442a981160304073858f0b2e145c8a9807d017217bc2f6859b079a0b6420182a9042e287c643822b045e062411881bd05ca120c7058d731b66475c6eb834301ca05ac01f80c900260f7c0474483855627aa172c2e5090613f4705448389fe0b962f28a79159a052448642a98b1e165c28b82a905ca382c6fd82e90a6e18f2201c58f0b2e145c2f785ed0bca385c6c68e710556140453c8acd198e0524643818912190f362c7808b0182039c2f7859b090604a4169833505cf121454442e585560b9c1748d7485530aa41748e5e828f000c67e82e905c9022e001808b010e08bc00d80230ada051c6d08ced1b2a36ac06c80c3079a14d430184ff18750f360a3856d1b5636546d0859b0b2e163c28b8da50a060f3416c84031acd0f360a3800319da04a46cf41478116021c11780230a66022c10b83cd23aa287c6f2803f1c06018c2b691ab1cb201f41e98087045e06f472a8343028e35fc07281990026182c3938637015e03246df41478006051c68343cd8116021c11780230a660f3229ac0d9072201da299c0dd07e2030a0a3c08b010e051c117440385562aaa1e6c59b0b1e14cc16c856d0b2e145c1e68e0f1b0e39dc8b88b06879b022c043822f004615b424180d90b1e14cc2cd82d9003617941e6848500ee100c875830d18450f362c785970a2e17941e68e171c16121427e8acc879b17942428acd157613fc1e68e708a6715b40458087045e051c241c58f0b2e145c00185e519f2346c687909b23d10f7e3078630828f00b4011859b0b1e04a4169812081272ebc049408b811606740d18da08117000c045856d0ba2051c1ef84831a0e396423e80d90a6e052e0018d0706fe01b42f2814b077601dc025804922b646844b244838b36163c16c82e90906383c6c38e770556180c53f448385d2166c2c782d90bca120c2428b41165614dc296c2ab1c2d120e17485e5090a29ca1efc1470ada17441ef8e5908fa14dc242855a87bf163c2b685970a2e051c2e8859b01160b6417483df1c1e361c73b9171055629e21efc1470ada0f7c2e8447b91fe0c1448a42e7855636146c68b2b0a690b960018cf919d243f468d41478ada17442cd858f01160b6470f8e251bf635d471582ab05520dfc0a342ad809201da0a3c5e5028e180c56842a99c5633642f285970b1e176c7118517194229e45668ae715c6089e173848708fe17fc299852d2119033e30082e508f5022e067856d0ba2120c2ac837f044e022c2f282a91cb236fc0a5847d0a6e0eec8af82ad12ca05ac69c42a98ba244e438e87d91c1e372c031916321e60aa41dd80af055a032469f47d985d21794898471d85d20dfc2f28dd31ab60eec8af82ad123619c60b58d428ab3163c2cb8517044e03642f785ed0ab239647018e5508fa2274281853716a205248ae89768ab30ba41ef85591ced0f7e17483df0a6e180c5ab43df8b1e165c28b8e71090a0f7a2e8d197050515960948e4a890715b406783f10906396473b82e90ab3180c11444838b1e165c28b848518ea0f7c2ad853708f90f7e2f282e921e62cfc2808e16844f000c2f28d071a26346c174853721362d02067ce250ada38ac1f38dfb00c6000c67e80d91b32022c89c85ef0bda36dc0678227015e0324698808300920f5e8ae809a855b012406c806900ed089e71583e7000633f406c8dfb1c3e121415690ec819f38ac2cb858f0aca0fc46508517229d022e045827104de380a045ca491c3d000e00180cf1112089c001c687000606840cb8d6a8007033c00183df07ae022c8a4860c8117033c00183df07ae022c19182cf054e0c7c1928a9d01121794477910d02ca15643fa816701be0fdc3ec82730f050f7e045848311f1000e06780030ba2022c2f2871d153a0c7c1918325054e0b3c33891b907be0214886816511f2059c06f856d0fb214dc3c14671819e1c740458323057e2a744d386710116033c191806f12fd19c600186711b32099c2b68d9a934f033c38e808b06460afc18f85ef11de0cec2acc5e5010a022c0b280df005a44340b380cf06460b3c153831f064a2a74035805f0fea1f6405b83e100fe445c05785591ad523be067871d1113022c19182bf0006367a38ec0cf0b36163c1eb83df0d0e23e4240c4b9234e0cbc16b43df819a000c6c743d7819e022c2f2859b0b1e0f5c18f8323064a0a9c1ef80850d0e44340b282d702ce00b406f832f045e1c743ec43df819e022c18f80031b2a09a48da8d9a87af0f5c1f085e5044e02140458165004244340678609134d0f5e11385e5010a022c0b280df005a44340b38687019e017c18f8323045e0c9415387d900fe02bc31a86390e4a1c5c3308649036a044c6b542278902)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0388687054e09d406c82e500ee04bc0f8919b1c4a361c6b0827100c20384089864b0e121c1c2b683bb1cee43bc73484fd22e907c6073827501b201c4172806b025e04d403b8a9d0d0e161c2cb85eb0ada42541dd840109e207c418983150b2e163c28683cd0d3a11046e38dd309fa32321e6ce7b1cda180c2248c94862b0c546db85371ba50c562c385eb0b2e13c418a85371bee39ec73384c7088213a463d43158b0e17b42cc84371c56354c7148e210c06131c2108c5e8627161c2f68599086e36345958d451b163604301842118d50c46017837a84eb0a9c0738a9d00e21a1c0018d1319e233a467e8081032a0184138856d1a360f9c29b860305b6058411885630e0a1c3438b86ad0c9219e41884229805e00641e08378828b000c68140e780e2039c72c80031a0e02142f785ed0bca0514643822f005a058c0c6812f1c8105160a186870b36163c16c80991c3e14dc2b6847c81cf01c4343859b0b1e0b640a280850bde17b42f280e7190e09d2073c0710d0e166c2c782d90ada0f4c2f78229066a039a172c04b0625039e0a180990d0e039c7254229828a03642c3859b0b2e163c2f5812f026a0b940eb8313212a13c42e982e3064a0a1c1144313810a17bc2f685e50fb508a6033814301321a1c04285970b3201dc84a83bb06b600cc0d180df06260c547078d87055608a218ac313165614dc296822886272d1471142e5828a04bc2c385970bd6013484a84f103e1039e59582e501cd07c604285ef0bda17940f781f1005a094c3eb42e5855637ec29b8e1684eb08bc0168163031a471c09782379afa039c1558e0081cf039c541422b8ba60b8a114c5970b1e144c11381130c921c5c3548313043a264c28d8990844f01840318d72828b050c04c800319f2344c678806304ea02040ca856d1a360f9c29b8cfd2352287c643823119ea3384064803f012501c60388a9d028a369c2e8808b1b4a0f8c1a18227153a44e46d08d8f032a022c6d280651b3209c46cd80d1015e18e438b86490d8e18d43928661064e000c676806b0b36163c11581c5045207ec0fe82d509f606ec0958387071a114c6d4422b9b3608446c9422981163694032800319da01ac0e281fb025e04a415391a4844f05140388a9d0ada17420a3c03106f505160388a9d227205140a38e5922e638c46df80d10322000c6838a9d0726022c3178e5500ca0d0c05786390e2e1b1c1f9856909f60e1c1d087371ca5051e2f78145066e01c454e81471c72372c712832705d20f7a0a3c071028a17bc19b82290456051c041822705d208dc06d8a9d0bde161c2cb85eb212a13c417282e7838a07ba154c11d01f1051e54e8146845717bc19b8a9d1c562a7470c8db7064e1794242822a845301c40a285ef066e08a41134237809601248ad91a1122d08a61f980db0bde0cdc54e806b028e020c06181ab023e0b9a113ca9d000633f467f83cd19e1052e27e8443190a1494647414580e22a7489c806b000617940ce82271a0e396470f8dbf01b20f94242856d08fa0c5429b88a1029639548c286d10d9e1c5c39386c70c6e02bc0648d39028a012403b812b073a397421f8446844f01c454e8003044e344c71282e90ada39dc30191b11a56100c725422780e215b41148227153a0aa4035848515120b0c0d582370cde0ba41ff90ea8553121470e90f31ca108de54e806b046e31d463c4227953a17bc2f68335044e0624154422781b201ac2cb858f009201dc16d83bb0a1a0802045c3f91b5d01c6038808b1b2a082c6cd408b811601c41138e0288ff019c0268076880704a40d54227841638c20dac48708fe4232073ca6d06022aba045c5ef00e20cdc07386ab0116383c71c8dcb00c60c9c0688dcb1cee066c03e85e522c6180c0578b9b160618d40a487250cc206d2045c071044e17bc038833701ce022c00185e51a3633c484d83270457180c5cd42278bde0cdc001822719fd039e03880e7010e08bc0e380230036165c2c7822b016a03042b4848308061562241c0310046000c2cb858f19fe4244289422b8bd617bc043822b045e071c13280230a6a120c2acc003231a33e229ac00319fe120e069919e8807144c1dd807681cf01c40738e2505d238e42f783371b960c9c1efc5e515ee353458143cd85d20c9c57842e584ba0272156c63b015d039e2f78071066e089c073408b890a17bc19b859b0b1e022a113c59b0b1e1214045c08b151204a416c41478bde17b42f582610312051c1748227090a179457b899b064e08d469342278bca36e4699816b090a246a0a3c5e51c3234c46db816b064e121449440e78006179467e8cff19e2426c1748aea811717bc2cd858f05a60ccc5444071811602e40c780711b42369c6ca808100c609d42b685d11b56287c643822b07ce364c6918231007e024c0648d8e80e3022c05c80030b2e163c07380711a0e15b40a38e1f045e00c41e6414780e215b423e808b1cb2039c29b80b5029501c62cd858f0ada051c707822705b2361c15580711cee165c2c782e914fe29ec2aa850f14f1089e0a380030aca344a0a3c56d07a6039c04580b90b2e163c0a38a1f190e08bc01883cd00fa000c67c8d1b19e233d4670806307ce00fc0649166828f022c2cd858f05ca0b642b680e7016a02f40a383bb055a166c2c782d9028e17bc2f68189044e0ba41ef85371356) (ReplayFast.packedGroup 6 0x4a278c6070025124e0728061224905360c8814c892316ac8d6448f8b8e435a246c06d2121122e2d784f283f701ac0fd43d981120f621eec08907b907fe03581fe83fb01ac0fe420180d60802117c087045d08b6043822c886f16c421b44878bca1232241c5e5091d12062f2849088fb1794245439580da0e52090c0690241111e2d784f0888b16bc27c443d8b5e13d221dc5af09ed10e62d8843c886b16c421c44038b6210d21efc5b1087501de033807687af16b42ea43d38b5a175a0afc08502bd0576042815c82c702140b143cd8bca124a1cbc06d072d0e660368398807f0f2401f43cb800618421cdc5c721710e4e1a890a0868f013484e43458006346a199c0031a2d0c9e0018d128627000c68743038006342a175c00319fd0b960018cfc8507000c67c4275800633d211bc00319e108ae0018ce8844f000c67041f1800633b20cac0031a0d053603e80e302d205320c2c68f03071c3c33f416585ea0972067c1850bf6060a057c0af02d605a479c40af9ece05b47d8409d80da0e6a04cd04505563f6201fc0710b36163c01f8687090100fe038803f063a38bc01f809900e22ec405781448133027414185ef0bda17940c48099090a32a44b291a10262133464d40998006426c04c40af809201c419180b9063a43a46f0409d807e01c45d8809c813712d44e7403f80e2166c2c7803f05ae06a418f8e2f0136163c2cd803f05ae059406785ef0bda062409180ae82cb163c2cd82d701b2020c02485ef0bda0f5a073c6ad0dad033e038803f013b033c70e409b828a00fe153803f00e20cbc18f80b5017217bc2f6809d01ce012409781870135039e2f785ed031204bc057d1a112950276153803f00e20cbc0018cf9213602640018619040e33d204cc00319e20a0c2f785ed0bca0624670816b12c900fe04c8071065e0c7c05c82c12282089c04085ef0bda027450f8c87220608bc0c48231003600fc0978b0d2342191432487250e2e18b432a80af2252363a057c2310102039c0578d2281cf0204072814f060602be0648094807f000c6768cf1213633d467080e5007e05ac064808f029e18b43928650813b01c404e80af019f14dc2b690da815f17bc2f685e51b3236dc2428135025e1334714818716aa131c4af409d800609d204cc071065e0c7c05a82c1044e09ec04082fd0bca176c6b98d67199e449c6ee83e5051a08c404e8d75013209bc5cb822519522d04339867705d60ca438b86ef0d6219ac36a872d03ee0f5438985bd068a0d1c2c1409d80e20b046b38ddd1ad617bc2f685e5190e0624690816b128502662b68b2a80e3033c725807101ce033c2cd858f0d0e0b542f783331c8208dc04c8a9d0725026603880e7019e051417280670286166c2c7868705aa02642f78333010a17b42f285eb15120f2c11b8a9d02ca437c0b180b503f601dc0e2825d013a06340988195015e36f20b2c067005a07ea067c0e700e2050c00181f1153a0e4c06791c11a0e39646df8e3100c2064c097808101a2357407081351cba0f9411540cf8bde039c19b80710d0e000c2f680cf1a2638e46e58d87064e04d473a84cd0882131c5c340cf81ce07c454e839300d617bc19b8071019e0b940978135032a01840cf8165016a01dc1ce83e5015e35246e780e108820f7a057c5ed099a067c54e80cf062603441938061010202142f280af02c6059c88a43139c7a11042638b8716620c0464140af80c20204035802d01be07ec0fe82a709f6044c32587090c761b2405780d10776452a0b2c07101ce17bc19b8a9d0726033c0ca819f00c20b9403580850bda17948868165031a037c0698077073a0f3418983d307bf045432587090d9242541dd8dc31b8e0d041c243d38882373a1e6c06b07c2030a189c071221a059c07385ef066e2a741c980cf032a067c0308081062603441939114862701c42f785ed221a0634069808501ce2a7471e8313119a1a72189c06b233d065604080e7153a0e4c2f7833700e21a1c6b58d79064e0c4c0ca83e31522022c6c24313953a01944108d8501162caa067c0810d0e000c67f917919d233c4030819f064e033c67280e107ca02bc31a86390e4a1c5c33086490376044c08a82a709622a22067c00319fa33fc66685ef0bca176c2f5914d19c2098411a89a1135226b44cb85310a72033a0f8c0e700e21a1c0a18003044e07c48e08d071cb2380c6df8e31032604bc04080d104d2357407081351cba1114115c44123a107c603886870b36163c16c85ef01ce0cdc00185ed0b0e16640f88d131c1e38e46e58d8705ca04bc15583271ac204d421b8e75150a108484a8e6283e301c407386870b36163c16c85ef066e07c409a8587045506563438d6b1af206540688327015e18d439286610376131c6c541f19512050c04c83cb01021aac3438227010a000c2f28cf919fe45e46748cf10556067c19380af0c6a18e439287170cc219240b08ce501d6283c0b1416181c2044a073c0e700e2058472c8e410006341c54e8e1f1b7e050c8e081351cba15b423e85370d3905860738a9d00d601c434381430bde166c2c785eb03e20cd416a81610132430c0fd82630626006c8a680d500ee0c561e2813a83e3039c03580710286165c2c781f1013207ec1008031062642442b6850c8627039c54e80031a2609d667e856d0a6e346a0f8c0e7153a)) (q (ReplayFast.packedGroup 6 0x21c7f9802903f60cbc6764cf5805207ec04381dd19fe340c67a82131dbd33d60418087040a33d47538e87065e3bcc76382ab02d61d22681c12f19421d1a67fc087010a081c7fa46c1810602143608c7499eb08141018ef08397072c2484ced99da33d43a44cfd8e36434c2484cf9843a215a650c087194233e40b5816d1f4d33e66508083010e3cb40b48f5c99eb020c0438f6b02d6401a678c54910ad33a617b8083010a321c067818901f6042424a84a70f4a46bc3488601109220f4674884499db408c7e582ab202d33a6207842699cb109c20787cc99af022404284a519ad33862138cdd8542336630886de99af104c24046c18d820aac7c78fc102de3cfa668c0b9004e0482360c083010a3f8c7c9816f1e8d0bce2f18087010a0bcc6cb86c0999f1cb41314ccd8a9e0982663c5e90d4532860418087010a3d247f2816f1f29326e13187b3802e00a40f747758eea15243d94b5f8bc62d7a63ac083010a2ec663a8bb11f5605b47b04c958d3e1a5a63acc751fd1235e2a487dc862f00d403988d7062d2126424845b107932363e2845b0fa1321e04180850956062263cc997084931d67cc816f1e992ec60b4816b1e652ebe0b68f68973707340fe4b97a36643d40894b698b56434c29a823f05492d7e2a4821d0e52460c1764b5583a607542d14b51838a07f25a2cde905f244b25a0c50307152cfe0728ae2965702041f28636961b16f43024b0787f20e62425c4d109d51c96415835f10950ade3928384855f0abc2bd82b6960712141e746ad808a1ab257fc42108c12bde07080e51e492bae2a7917695c701848e84ad180b600ca567c4db1577172c2d14aaf87d613f41c34a91816e07f400d807695130694078812094ff42dc3594a7b881a11342134a7388e612ac2664a498952100a507c5c907ad27d6075815c93d7104c20149d788ce264a4e7c54d0bf926b62d689ab85f20df62a785fc86e70dcc00e837c935301544d3c34b06e9268685c85910915266e1488611053d265e300853893271294209843692ff151c3ed4965892a14d24b1c30105e1252e1b5843892870a4418282b28a5b14b42f48540869b1674245844700b60d341ba467b8bae19ea494c6a1216e46ba490c451122a109a48dc36b216524563008721217d243e2da90be91ff1c6c85f48f989b2135c01947f5893e1fd2477c41308f91f6624c87d8837306e419548d5821210da0b9c0fd02e5233630782469143114441045778ab215dc85f489d8e520a4c8c182f291130a4c17947db810201fc3ed482191aa42fa3fac07d00f606c40b847db89a215023ecc40f09111f5e04083e70c6d1ce600c81e88e6b0154896473380ae07ba0d1c19d034606847e3473180c2112433390a702311cbe01e80610192023c0b090fb0c59023e0b7808e8e5b16bc0f7472b89560632393c03b07460e1c392c3fb00e51c7e0d280f102b91bbe04786ef036d1c7602a91768e2f12b42fe471586aa0d4c2d147138cda044a04cc09920d91c461a783748e1f0614121470d80d206a4061470b865e0a32198c3310bf91c2602891768e0f0cbc18d46ed8dda01ca382c56f0bf91c0600a912c8dfb014489646fb867e0e1237cc0e902411bde02d83748de706a4034919e8de306dc04886efa2de198a343c6270c72451c34380728ddb18948b780908dcb0a4c17646e38922074417646dd80b235ba36cc3f121511b5e14f90d30d620ca2367c115214a004a366c3f1081109660bf85fc84af096412b85fc8d8f035c0c0912c8d83460c39446bf86920dd235dc5ad0bf91ae631b91188d5b108407f46ab804607a2354c053225913d627a86888d4f0fc404e425f809244b212dc25f0bf2096a34ec6f709d51a6602980d722591a4e1a483788d0f03fc22781148d071564317832a869f0d3c1a685a28cff1a54344465380d6194a33ec19d2221024e03d80928cef016484f467388961a72338c07f0db119be04091848cd701948c9466787ca451232fc07b13e919765af8b6882c3064c0b0453380da14ca18bc07b062d19462f191988c97178c84b46498006426a322c05703d101ce02f80728a87177c2a1453f8bbe14fa2a0c5df0a8114f62ef853c8a77177c29d44eb8b4e13aa112c07f0449053e03e814e82a701f40a9438980ca0e221c3c065070d023e03d808e87a302041e8438580ca0e121c6c06507190e2e032838a82a301f40a841f780c607da08cc061023104560308114822f018408b411380c2044a1e7c081079d024603d8090812b01ec04a42a38b560a8a150c5ab05410a962d582a4885716a421544298b5210a2213c5a9084d0a7e2d5829e87ab02041ea42ed8bc60bb2244c5e109110bce2f182f285e3178c17842ef8bc60bba212c5a9084918162ee86048c871c7c34c45358e5a14d231ec72d0cf918ee38b86e28c731c5c32146378e4a4332278c72509e118d639286cc8c5f1aec35c46138d761a9a308c6bb0d25183e35d86828c171aec32f46078de61bc2300c6f30db917fe379865c8bd31c3c38045db8e1e1be227ac73909e9175e39c86fc8bab1ab438645d38d5a1b022e8c6ef0e15161e37786fa8b071c2437645658e121b922b1c7090ccd13ce39384f28ab71c9c35f45598e6a17a229cc7330bd114d639585e88a5b1cc42f444f98e5e17a227bc7150b0513d638885828027184c00944f38c16) (ReplayFast.packedGroup 6 0x415269ec06d00ce0c4c07d8069040a34f409c837d89960df269ec06d002a008c3968dea841f339407d806900ce083c3958d3d027211cc3b4c5290ed1083e6c28ce5019a00dc331916f00da019c18985f90bea17ec6b5808f0462351c6cf86ab1ac2083c10290268d5700543554d9f81660cc41464d6b80da01ac1068f729a8b13046c28ce5019a02f40368021036e059c3808d449a7b02f40b3802100da33946c287011a86057c251816f073a34f41bb83af1f0d34f60368d3d1ad51c060b387009b2f05bc6cb4d9b80fe070c2794d97819202426c3c99306e918e631c86548de305bc3784d859a921304033806d00d23abc686831319ca03ec1ce8025002a3b340c98d7d099611a41ba837d1e2a3a34022816f01921bc26bec06700d204e26aec56d0a2133966c28d7d00da019c6728d5d1e0d33966c28ce500da019c6c381331d3536361348d8c9b271534392c39d0e49361e6be8d851b0e33926c7c0bf017a01a4033802500421794115917d21be1124324887a9b1b09bc7784d8b80d2019c1d08eac9b0f019c1d081331d3136161d783a91afa3394036907302663eea6c0c54d0f8935fe0348067032e06847504d7d99ca355e1ce8d571a9135e605e802121b935ce30882a49adf01a4033813699cb33941ce8025004200546a484ab09520dd46b9810f1add35d62dc90be9ae7008400a810f00da019c6b98e9b075a3eea6b9c3a7073e3a626b7c06d00ce3a747df83a31f7935ae03383130bf9359e1d283ab1e2935961d783b1210533961ce84cd19c9358613d8209041d0df60598015168a0df46f44d379a6e0b9241dc0bf00d6019c012917d007f00fc19347258e4a20ea683cd07235d35761d08f049ab71c6c8dd842a9aaf009400a846906e9354e3649155214a455c00381149a9b135424547d78fae188a28ad0d30549144628a85910a2135261ce8ce49a8f01b4035820d20851c0605987009a8b05746a1cd431fda05b47b24d4382de05a47a849cf8b5e273a1bbc025002a15341bb4d3fa3c60f3a69cc0bf004a0f62699c71b21a60a7a698c1e1092134be6958e931cfa05ac7484d2b9a563a0c0b68eb29a5705bc0b48e808ab715342234363807601cc1b1855b0c49349e17a828706750b762e482dd07ad348e2a885fc8e4f103421246d785221b5a336c33f0e4d083e036806b00ce3ba480e820f2075176e2ed829e823307dc33681188e7f0ca4317873e9a4317f425683749a37082c76a4d179d8a082c7644d13841a08548044d0f894e17f267ace97041a3ed2674c4d50a25339605f80b30811333e2fa8cce99c3129c0c64c8d867e0e7c1c24b69895a100a5afc01d004a00ac018841508692cfe1a5913e934f073c0fd43d187a215842e886d491af12140a948b78332039408c489580c206848e1488386b2168a42bc26f03ed210606980768cf3089433c85d50ac11f461fb835907b1175e2eb86888dcf1b9c0b846a78d4e0f1a2bcc5790af633823e5c5f90bee0624384c709030d1f1626a84468f83122c223805b134d1e3e1b3836f00650c4600c83108efb0c1419544f79dc641041d19042861333340c5423f88de0f4a0c5c7eb19d21f04184818b047e11cc1e9878f017602e42e3878d0ad20c8c3ca8555061a41c211fcce919ea02e4043823f0ece08741918771061a417211fcce9047e052427b821d111a12ec46d44f7810e02147ff423f99d2334427b877d043a0224042823f114513de17e830b19ea13da3bec0b9010e0c8c82e418b83162172184c18b10ba0c24420477590fa220c25988948eab022404284a709051d1e2e383d686130c243a38899096a22a23a3c4b1097622da27bc027002e1b04087846f0bb10c2e01481fa861333a41eb82f3811202142c983cc847f128c2408593047711cc1e9418b8f823344674877d031608fc2dd82f30ea608ec6788cd70f5631d42d285e30ab214d4308871b235e42fc07d844b027508ee2d28083010e00a4042849b02920a5c2f18fff1e963f1411d85590c260bbc15581fb1fed0bce3be818b19d208fc3a98857107a08742a482970106021c25082f31eee05ac808423f99ea1dd43e8423989ee1804212418b8efa020c0428309047208fc17b818a847f0c243a9423986161dd4674830b0b7616942f18083010e1d5424e845b0e8e42fc38d90d30a6a124411f82391eed1dd614b85a50bc6020c04282f70312033c24a80fb0f4a0a843088cf10ab10c2e26085a50bc6020c04288d70e920bdc1858c8d0f8a127429c86010312033c25380fb19c90c2e17b8cf886131dd418487c519ae1f3425887ca86133344674877d0b76127c2d285e30112020c03c8087010a33c429a871b217e11544468297093e08745af8fff1faa3ddc82f830b061202341f28b3e8eeb1df4674849f08b6343c300841f02ce178c0418027002e1dd407e810f084e15e485f8f3116d21c6a3bac45b093e16942f187c117461c6c3ba85349a1f16942f187210a722e8c46b4d039f523e5c0b58f3099d333a46814d0b8542341e3088723217d340e666877c98eb126c42246c1994231d417486c08bb7176c3474ccd85ea020c0438287199933fe14882a099d333a43f54cf9810602140c5c4ad0212062a67ac2f7190d33b67d1816b1e5133a6170885d19a233a467c80290462005c0f48cf5005207ec043901719da082c80f4ced810a))) (q (q (ReplayFast.packedGroup 6 0x6c43be47698a9a1da24cdc5ab133514ee2aa853b21fe2c325ffce7b17fd3a362a38c029d0f0c1436b4e838822312a73dc497180139de2068c76981f116c60744e389c64232514c499145123fe1488e0711fd39d625d8c7a9cdb126424e8c189cd316142c4850c9ccf11d42ec4cdd99ba10aa731c01b03f5397e2e382e107ad370e227840d1b85397624e89089bbb377462c4e598b960b5a6cfcd9f135539566e18cfe941f0b7c5074e5388a211745ea4c798b5231e26f8cdf1174539461488d33217d392e15282a10b0213a42144e478ed237f271fc1e311070a4414f435786ae220a6b9cd730ab138f60ec8d4c9c5f151c7174769806200743b4453b89a6155429d4e398a92261a718c57118630374146499b933615624e1cc310a96270a717c549137d1da61ac834b0ed138ae22d80fd0af138a6714893f093e3002714c49d09422512341c1b10d05389613d85709c4711545fe4d7988b615e62bc8d78981f11446074e2188a2290a70fc25d1c3b1a641304e19889a305270bc5471849384e2a38c329c1f151c4a34e0b81fa15e428a4e039b9e0f626fec3ef07b115f634886110c0215642be84289bf7116c6124997932e10aa6edcddb196137de1a883f507b1315e22a8c5895672acc1828c569be30a44699452d8a5a1eb228ac515217d37b625a8c7083730bfc0dc483580ba20d2695c5b91a553796016822e9b9703046e54de181b601da6eec455188d376e2268c889baf16fc182860483a3074437246e98dd21f626e9c3f71b95373e1ac834b088d07560ea81c70915372e1178031227d13d614884f519fd371e862860482bf0694078815e9af342fc38d90d3237635e26e1ccd9084d36fe17e90c69b7b13546dc4c7f897631fa6c7cd8f084d36e62e3850c988712cc25a8c42978f115422f8bc68a2b145438d497d836225f2196c0fd065936de25d8c7c9b67016c0f7432d836233fc53f832c924310344904daf8a8e2e726d5c01d03dd369e2c285fc9b4b116c21546f98df204fa444c88903a212422a1c4d30aaa150a6d0c0fd1355248607e85b91241367e36f861119fd06e60dc8ba29b37079c21d4d998b4a16a451e4d97860219426cac45908b62fba1e1c13b078604da6c9c0fd0856363e66c82a48a5b169c2964d8b88b2113450b4d87877214426bfc0eb021d2f6e22c845b089a2f6a497c92f0c0914b62ef85470a5935e62138581054122762f1889c8a5b13442964d658bba16d44104d5788b611345254d4985c6393269cc5dd0bbe299a695c4551041339642085fc87a30f9c1e846ef81921bba05fc0c9017d333e2f88cce997703340db473183421cc25d7c3a91ac9235e0ce88d695d7035c5754b4187d62d02047c03d011d19c613886708cdf0f8c337466b84e619aa333c0650ccd197e01a865e968b00f46cb484b8a8e212a53dc1a9230126ae24e8a7a926f035c5a2416180c20582466c0d52265145e03e85e50102369c8568da500fe366454e8d95197636ac2cb858f0a2d21562f28163005e442c060913f034e01c2420c06700da363c189477b80922102363c0510d8d1d0e03d807f0eca1d0c3bd875e8f4701f403f88888cf719ec3d145178a06145c428484d882604241ef47db83c6091a33dc54d0cf621323bdc7db03c62334381467b8a9e151403d807f0ef6078c42a82470cf61f6a15bc02d003207ba002c0050002002c15b487f8b3e144a1c4c33f07111be637c814090af070c42b486b80ae043a3a7cd87175e3fc23a0c4a9086d1c962e584d50a191bc650d8bcb01fa24da12fc0d304bd07b60e381ec8d57104c243456f8b460d3c1c0c4dd00650df60e6822c86ef12ac4d542d18a221434168812084d30074854420f841e21ac22a8864841f116c228887e80bb36846a4820f075201a4033805d0456083c6738269016615bc73f806900ce01746bf8ea10982339401e80c902de0ddc11886ee86ef019c02e806900d63a9435582071d4509a61ce83771b15095624c840f084902fe01e86f080bb36846ab8d3900b902ce26585fc80bb083c6d7874104aa3394070806b00ce017401180b31d9e3bac78b8f0103260cfc02280d104d20e048b784f31b3606fc77b8edd045a08c4127808f1d1d02ce1078da11b5e095467280b3002a0f8c1be8b450e8203841ce80bf016601ac033840908d21c947738efd04d21124765819301a22b8a392c5f90bf602f4010801500461c943a78d7908fa05742ce82f90ed307a421d474f81f6019c69580cf0e9d0df61be8da11b5e09541ce80bf016610243b484cb08d2367c2fe806b00ce364c773820b1df9367e03385af0e4a342241dc5b10b5a11da3b4c0bd233a01c22b7c0b3002a2d121c0c64716ce0e0408a4255841e36bc672837d1b420e7405f80b31b66019c1ce8db70ade20ec05f80b30e0a0954239840884ab20ec0338db71b3e02f4033802105f209540ae8d2b0ed136de1d08d089b67132c2044daf8752083a6d4d1bb0849368e20e85a29b43339407d8d7c9b0f05bc0b48f549b0b164c85c4d6f865a132430386b69ad70ccc2fe4d61828a17f26a3c1a11a8b112408a4d3d9b0e4262380c35f089e420a343c3af1cc1083e6c2820f00da01ac106900e86fb339407d8d6e841f065c1ce80bf016610246c28ce51a8a19941078701019a00dc0368067062601ac0348d3d1fa23824070868706fa) (ReplayFast.packedGroup 6 0x40244668fbaa013093c2d7854d05ee12b42fe85970b1e166419789ff021215341ef83691d8e15c41ff85689f77014c6939176812f093c2d7854d05ee07c425685fd0ef6051474d832f0d1a014c2a68ca703d2025c6214e9b8b5e153417b84ad0bfa17941ed807083e315340f890091c793a0e143822f04b92806500898c9a6f440c69b41f1849e0bdc3bd854d0b5e3a0c2558fbd03e2165c22341f183e2409a741c24f05ee1dec2a685af1d0606042fe814502662f1c1994e83849e0bdc3bd8b43050e0cdc69382db1f760c8a6ccd09d1645329e018802d0bca437488080c1193b45f40384b4380a637a252ace9b18ee12d464e49d994aa27645a181d1194d186e30d829e95db040481149b18b56366233ec2d3025a0b62127c24f0cfa1534741805303d213642234943820203e2452d08b13d91a6e4d88a5a8cd716fc4a1466996b20bfc576460d86020caa1a2cbc914fe1242127c67d1b021dec2a685af04620be480788a509563ef42cb85e508760f7412782530d360c9c03882e505d60d1418e860d04ce0e5c29b82a705060c4c0e1866b0cd20892452c0970cfa153445284449e3b0e8478e4e838cfa38f273bc41b094e3f5424383d902b2428a62ace831cee3152850c8830cfe250a807c54d09ae19f42234a5782ae121a529ca57145526c652984b30aaa29424d4c51f136122961298c428cfb01543bd80830a9a16bc4528d4d214212ac81382f9012e079412b81f110822b0c1b480330186041480741f193520154041854d02ce16bc04b824f04a6095c1ba90af0ae20c9c03882e522020bac1a480810de607c48bc8267062608ac11b83e30cf9074610e81d0a143428481350c18b263b1a850c8a50a9a353404b81e52142159c20450b38b963d842d150a188120fc4288872503f52a4e53e8a92a13f1c6c869909d892228d2535c30114d52cde5a484b5166d2c2e294851f1615426e29b83d0a12f0774444509597920c044fc509188263f52846c1dd0921299605a831e9403280410e8a64a117332c10e8b5893cf14a44f348a5914a409a841c9b313cf14844f350738b4a299c4104f6185323d8234dc69b0bf9409e02a8de8a0470b8c80fc11d0271405e05b8568914b2294808c3ef1da93d8614d8032914b2294129809705f215342d78f6118853aa677f84491d513d867de85710d371a6c0384c4388120fcc2b84b018b6a3d82549cb01061a2a4a579cc4315e5403e0aa8186a0130154803c37509ae122a452c0551149348624e8c0a9167055c0c348a585f215342d7848b0b2e135c69047f99166229425888908fdb1fb43fc844d0fe13ffe43b844d11213fce0aa8101019d3fa60678139034a047486e4d8b9b1628dc2298a14999312b420a8033020a10da5c6cb8d17f614846644b8d9b4a2e3412a851f19492e3636f86010c221c845c68d5b8a52288a627d0bf1ab6369222fcfe9189e117a7f8c11f027124be180892f05e122762d5889c94e30c041828a709fdb116c5374fe997f631b422c8cbc989f117422d8bea95e7311425d8c4e800b01940024a8595e60c345424a7d860a0c0453e4fe58c861cf2076c0ed01de168a7e0c4ad03193be67e09037041a3be27ecd0dd019d3f56253847c83a3124418081d09f971fe425a87f09ecf3d9c6eb4fc783ea42c265ac1f519693f1620d84868daf0bfc36b4fc184163efe10a8ee29f7b12ac2fe4fbb83523ec623b81389f570054012806700da0dec1e34fa98b262352635c5dd0bbe31aa7d3c30506513e66239839a9f2f308424c8c089f2b0d7c5e14e83881e3a0a7c7c49d180534ae2d28d2a9f0f115452249c985160cea1c0c4db0701212e22a845b1391176e2ed884a93d3152c2a389e89ee718d431648ff8b7623fa7b5ccd908513da62e38f04813712cc04d4f67a18a220a7b2c10908de10da717c4d10a79270e71789c29ec342fc84586049ebb03042044f558b4a3592320c6410d893d4623a89709e7f1e3c2234f158916111c783c05b21c20dd2782c2df07ad3c060e285129dfb12745124ef78bba177c6654ef186ba156a70cce1918553b9e26a843c914316e44504e6d8a9a35325ffce6d17fd38f62a684449c73153471e4ca9980e15244db4c1f9c7228c255dc01b00620dd22bfc5af09aa2aea2bdc5df195115de2bb8611053e15fc2bd88209377307c2a489ba9ca730a42a489bc9b4b147c6d2482b80ba20aa6d2c5291799320626c81e888bf317c22f8bd097b70a442dd82b0979309fc1944bc797922f6c5e38ee698bb12746d24bc99792394c6404bc9988a317422b8bc899032fa42278c809dcf312c2298bce94cf16d42dd85b715cd294e53384b314a5295e7738a5709622932773c4b50966290276ec5ab2181239e2f085df194d15de391857681ff03fc47381b69dab0d2c1ec4c3f987e15244e34ecf987a15244e24ecd895a042423684389d97153435d442d8b2610b485c473f8e7e1812764c1dd053d3b1e289850f1d8b0fe48544eb39bae0c1439f4ca98bba17846544ead83ba220a752c497183d3a8e08484389d4311bc4b8c2e10bb123ae4b8854b11d537b62598dec9d3b308424b8c2a9d3712ec2598c809d3330b424b8c229d2f16944104e9396e6125c5b84e478a9a391a748c5b50b6e30ea474c5470a9223a2747c94d093e30aa73dc46d086d2c36612849f128d15be2e5856e8efb)) (q (ReplayFast.packedGroup 6 0x111228ec59f0b220b52284d12b0c49108e28485a283a3172c289409787ba01c2012c02503a20be404b830782123f020eac4d903ca122a083c1d5045d009618384d50a9a1f046c081d11a9a079c1ba8349004a00ac1a690af03ca0be408380970b5e14741178261068e358483384228a3b0c1c26a854d1b0207446a681e706ea0d24012802b069a42bc0f282f9020e025c2d785ed0956117c1a384231aba439c2b782cd08ee04fa211c2e30b9615bc15d8512882f0a6c86e4307812e15340e882f92242074417c80970a9a16bc20b83070846175c1a381d105f2153428e4307860e129c255866994aa310220bc30703a20be42a685af082e2d441a3883503ca42bc0f38e83007e3ef46208c2b096a305220bc54d03a2025c17c84168c7b19a45d9451d8b5e11dc5e38d6a860f074417c80970a9a16bc183851d0baf3ef43958189170617940808f21018215ce8bd80708a3b025c0e882f9060e14740f2854d0b5e11dc5e3857304c20d1c6b54573943e117a183c1d105f208c404b854d02ce12ac1838477178e3e0c28e81e508be0d1c78485290cbd14762a6841784c6105c245434589b21822183c54d060e0d140e8809705f20c1c21181e503ce041c255854d08ee117c144834715da428c204445f845e0982211c54d04c610ec20bc4d9045d0d1626b8446860f12ac25381d105f2025c2a6835d060e117c1a28031044e07645c6430786ba041c17184ab094e12540e882f9012e15342da83070062089c80b834708ee2f1c7f480fb189d0c1e0e882f9012e0c1a1a2c2f9060f15341ba801b03ce089e117826283a3089c6c0830706d215346a6805b09aa074446681e9038a112c7d48ec6860f408c11342958602371c2484227852a31040838227052b279c0e8844b119a025c2a685af052a0c1c72383450826264c0bb8480868b074414a8097119a112c4f38ea308961cdc0848741082e3ec2121c21d04850c1e7de88410b32292214ac1d11b4a114422e851f17b108ce03b813883a308cc6c0854d1a9a3c1c46681d104ab11a42664233846630fc0838255176627b45348b59114a09fc0ee870f2119095661d851d178908ce0838233044d092610e908d0bae14f2119c10703a208cc20f854d0982059c4d4890f0e4618bc503869b121e1c8c317871b21a618f42da898904fe2f24574830713f2077428a829f04920a54064803d01fd08ce08382550ae626c448787230c5e26a45039095121e1c8c317871b0d3e434c1a28301092208cc19443458b6a26246b281dd0a2a108c5894255820e0954113c3452105027e175809f044d1a6e1808b0123960ca212ac54d1c8e26a41a68fd50b6a42fc38d91bb1b4a095486985a513763594585908d145115ce4e2834596f628cc590830103ba0d120e8cfd90ae636040e890110a9a35340ec9091188230fc2d28e990aee356a2b9c1d11fb223342a6869b188230fc4e3857308260f7c2238445021a320234dc1d11fb2271c6208c3f0d3615ca2dbc5e30bbe2d5a2b9c5a50af63a6441085b714c607742bb41d19fb2041c2a685731b0235340ec901121221abc5bd89d9138a12cc0e846af8bba243c2da87230c5e2de4357909d0b4a2624410884d909a2c624c4c549163d213624b8b168d5f243c38d90d3133212444c584b3131115ce7ec8107119a1abc749908316f621342b94e938d5e3f6408388cd109a3a4a357cfd9020e430c8418b7b0ae61a6e80890908ae73b3c2ee8e9d16420c0484e86b10d5e14d484485730b561a6c30250c39fb2041c80890911d27243c391862f16f226a484e8b0a846708cc3724b798b4a3a4c4d28d65169315245bc4a07921e1c6c57890d3211a281a0e8cb4914b6074465c509d86022f22845cc09093a30aa690cd2118593a0e0448e82a0cf17bc038910103113f6681189e79fb2153480b49a993ce26a269bc30105dd09d617580711a6e09d282bc49d16d93f16058828c87a30d0c29b850307a105660ac8fc4970717f45c181888ed31da41ec50238a9a36047838d4c9ebb02d47ae48cd9fb212ac256854d119a3c1c6c090179886405c2b848cd9fb2025c2a68d4d095612b4466900fa02e310a7ecc10718611a3680b828c8c1315342454107812e15342d782f7020e12ac7de8189031a1a343048d50820f0bdc04b854d0b5e041c25685fd201e1534256868c813f440c04f823505c91a362d782f70bfa165c4208fd90875041e17b80970a9a16bc34681070bfa3f64807c287224540260e3822c9fb30bdc0c4818d194e1912083c10705ee153414383371a4e0b6c19180b518853ec60678139034a4372790c1a721b9041e346854d1e42041c0f4803109b20dd42234f21894e1a3404b80cf0e72437405a847f034a3ec239cc02d0e71082682b8f210412419a7ddc5b5121e1c6484491c90c093a6e02d84468d1b0bdc04b854d0b5e1a342fe8597087621064208189031a021465380eb0c1201640388e83869600ca346c0971d0615346a684a70916111426b90af06ea1a342b44e83812e2336253854d091611142b884d7215e037420483750d1b030402c8fd88c6f001c31b424f81c204520f8c28704c9025e12782f70ef615342d781f1095a17f42cb85e5012e10ec02a83db00e2233413a84ad05ee0cbc1758d371d06329c34648cd9a4e23348bb4097849e16bc2a682f703e212b42fe80971d36) (ReplayFast.packedGroup 6 0x17e40c44733838a1cca5d6c5b10bca12942fe40ff81c2064c07f4b0b8bee17ec13047ed895a1fb2069c04901a5260e64e834b00e10bb6186829705d923fe58588ff13052e3625683de96b317d42f98186961705bc4c14afd82de05a47a34a5fa0d6140481f4a55975a2bf41868a8e93cf170c0fa89ec938f0fc41cc49c5938a08441039036938b4094105901a88cf119c85c49bf937e414c27e9058937f140427f9084935726ac0b681691ec526ae7a7816f1fd5263e4c78f36930f261c79549a58db2266600e807693233cec7d0816b1f65263e7d7816b1f39261e7c9816b1f49260e7af81691e9523fe0b68fe691bb07740ef8a5e91ab23544f981dd132123560f081df1305232e1868bb091830c2c0614891807201ca0e7c20103fa0b140e7488f81ca0452443c2f7031121ee1d9868490ef0d0c1f1838690cb00d4039425589520952177c29705dd217e03f807d1e91211e02681ef03d220fe2a88446906f07340fd482d995a318422d8cbe87eb0fd41a8809c904f0374409c3bb00ed05962a781648ff303f425085788c3b18746ba467f8ff219fc4e289870a3e14944e089bf1cda07644e3890f0e36434c24889988ff326e433f89c508ae11444d789b70a3e14944e089bb137d19fe3fc867f05be263a33fc9c70cfe204c41389c1219226bc8118527137d209e29090c9135d19fe4c382910ff216442e389c10a3607d44df854d0916076417089a5216219fc4414813902611ac1cd90d71382164c2c8851b123626fa409c9af08de14841cd89c09013016c76381f903d11fe62ec87f908e626f23fcc9b9096a271a3f8c59d090d0ad62f282b48fdb105420147e186320ce23dcc2f51aa11e9e22889e7121d1a2e2df90a0812b12147fb404786860f8c0328081033218fc5b380e722d245bc1e7868b02920252009c341008e004a284c03701c605a4066814f0a1201ca3d0c1a10882093a3c8c3e919191db61f1834307091d5e0718191029d1b7e1d686ec8d57131c0cb8cba8c97129435542b5894e1aea107d1af00db33644d5405d908e20fc02e84b50f71017636f820f00da0ad441f8847096a192c22588471aea1c6c8dd90d300ba02f403580690fc220dc16d846d10ee1274393835d063e202416c85e30922167c69581d903c22e3236fc83f108e12d403682b5107e112c02e883708da211c43b849d101235d438d91bb0e4e0d7420690d30b4a178c24888ff114207640f084cf1719192e22588471aea1c6c8dd805d096a21ec41b42b580da211c02e8b0b08ea20b2147c6c9214a0452036cd7d041e0ad43dc864b0dbe224403680fb108e01ac03481090eda42e446e85b91a1635d414782910e461f8431782db05b236fc413406d908e01b40348441087e131c7e446df80d2019c09f464b856a22443dc80fb108e21dc4d586df0c2246bc40442b5908e12d415a884701f6083c3d388650c9642e4585464b893a35e215ac7f90826129424380bd004223540ae420f8b261e443d089a90f221fe42c987a1094e121c0a188470b92295415a84c7041e1d5c7ff87ed0c961a7c358860c8f430ad4225806900ce04e43fc8593017a008400a810f094a05742434791908e0ad442f87a0856b083c15a8757108e02f4036806b0f22223c2e485c7064229544438891060a0174416847520f6140482747918f220ad43d0cb0b108d1e4642384b50b92171c3f0805d105a11d425a88cb00d601a45ac90d8856b083c15a8757908e204c25a8826856b1fe43d08847056a125425284a70b6642fc38d90d30eae38ac43284b510ed1d5e3c88756856b211c3d08593090e050c46081b1108e16cc85f871b0d3e434c15a8791896a1e4215acc4f056a1fc2460c8470b6642fc391862f0656230424f8bb3189f224418087f09767211c3d084b50b6642fc38d90d30f231e443b648c18b66211c85f87210c0e13223c8c585094e2024248908d03c21e4446082f90aa2339246ac4ad11a92e0e1ec83cc95db270c74b485f88aa20fa42cc0fd19fd1f1e25681091cf50ad614982ee841f0ad40d087a1108e21643fc885f112201744168fcb052611e42d9859300d2019c10790bf1a161c6c07d80e1049e2e0c34f86472256053c09b864b05b61f1a107c0bd0042112c10784a513262bb4243485f908e12d442f4b8d8a8a10ec46042b58f42211c42c85b3107e11546ba87190d2a2e3416d8a5505220ad41038e50971b20fc42c884708aa35d438d91bb00ba20b425a80691fb621ee236884700d2019c43b887b13552e0e07e80fb10ca11b44c94b79852e0ac243dc0fb026d216642c8b79108d1fe642387f9096a12cc43d4b799ea201744164b5980da01ac25a84490882232c0fa9054905b20b425a883696af11b48234b1f86d6156a585c8dd096a223a576c10902b929563e384b50fc128a6250842a940f375c7f290b093db0a5c17f82b093d7153c143857093cf1c6c8dd872693b3172c0e8859f05b126ee2a689b186d61f124d4c4ad1ec9265e2a38e2e811f03240474159894e05620eac55103a916de2ee85b6919b12944f5423b8b920b7c11d47838bca39c43c190ad00e106d62f081b4908301846a948358326093a410c5a9132d1d0607e91ae8e5701641ba470f88d21d02357cbaf1e3a3c6234dc2ff065118962c9859501f1034e06991768baf135c1b4844689331264422456fa00e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1494427431783d239b2185ccf10cfd0c2624c883c843f00ac013841c8023217400880bb0056087c04e428f841a08547da421f817600ac00890a90347171c864401f893e1a0a008c011003e2172058cced1f2101e67ac8fe102da3e8a00fca0f0112021400f82f30906128c05880bb2192102200fc21f003e02e405d80b1118208341908089010e021403c8ff5206a40cc24287f7102e0bfc3e64079843e007c05c80bb016223041068cd1010a0c840d1805f0112020c03c828f1ffa3fec7a38fc31ff20f941d480c7089209c430b876c851f334410f80b90642083400f80bb01622304044828f209a3f3c8258485089221f210fc2dd06110546106821504264062073c0c7062d00460088a0f10b9011e0b68f5a8023004402380bb0172007c05888c119d2171c42e40478022011c07380bb02a215a41858d9a81cf087c2a880b1002e00a403b8ccd01ce11d486489a10b22088639b884681cf0b8c073421f81620c2414640e781720c6c01481ff0fbe209440388c905fe297a04ccd43131d011e02380b906120c6a023c0110112020c043808501ce026427587df11a620946688807097e0bfc75e8ef31d163c4477d8eab043e087411080cb008d13ae00880bb09d615a42a68570861702ec2b4802903fe0c2c6de44eb8a9a06d225fc087010a3bd46df8ebe8617140418541b589aa171c28990e71a99026604c84bf036a1b5418086c10cce021c27587dc8d8312fc0da86d50602020c04386c10ef2154412d82610f32076487382f90526365c30d874902d63e041058f708d831b54333ccd1017602e400f80b10106005c0428077118211d433385d9025e033c360875909761d6a36ac0b10106021c3f282ff0daa1e542a8825b04c21ef40ec847f05f243243b8865105e6052445446d585fe236c04384eb843a09fc82d41b58f7e12fc0588083010e06d412d879d03b211fc148829f21921a242e3880d0d2a3f1c3ff41b58a9a06d225fc0e7102106d60588017005201dc23a81e91341026607380991049039e04180870316154417a826081331f7c40382ff064a007c05c80bb0162230404c88c905c6297a04cc7371b01004600884bf0daa22fc28d88c90b4e1f7c05d80b9003e02c40448085118214442a988df11a616fc2a384d106460c244128cd1100e1dd453e8dd7052e04bc39d809920d640fc80086f5040e06d407384ea8fa7165443f47758fbe02e404180850646334440380cf0d821daa36ac0bb0172007c0588027002e01dc46090c908ea3d4409085c70bb20c8409786d50a36020c04280cf0ec6233c3ff88cb0fa91b560418085019e1f4c3b086c10ff91b1679484e91e69199e17990b8897f004442e85c90162005c03b847521a10e1e10e902080230e1c00880b9097e232446787ff05ba0c7c40f8301002e00a40fe81ef1dca081c76c44bf870e00446d285010a3602e401488bf118a1ff416e831f103a0c040fe8ee4871b346c768438780223694185850110a50c2e01481ff0172021c0428edf1d6e0c8c7728309051f0ba43f387bf060a20320a8c02903fe02e419181510fba231c46d88030a020c34772415199a200a40ff80bb010e15a40a8828f061614043ea88cf061a1ffa185cedf0a6e3bba147cef30a6e3c4a0a8c02903fe02247888eb11dd626fc15587d4802302e400881510b960c8a0a8c01101720c8c782885c81cf0d0c1f183a11a7e0e1a046c16b036d00466d280650112020c03c8087010a36c47b48cd11b8a068c0088e9f1cfe3a9c758848507d20d0c1e78271090a0ba436a86d301ce334c32b863f11ae0544046800d0ce100467b48cd11b8a171c27d80890056005c1f4844900220a3c1c6838b067e0e7478b837919ae119c3ba428f810a022476080e50d9242946a3401189f6020c04286670d8a44ac008828f1d020ba407288d68023199c3648583214a11241f4819f010e021475c80e5090a22dc008830d097d0a3e27d866722aa0fa40cf806500f20214138828f22ae032c75d830b1ab9371627d8089010a3c4475e8eab051f06640728449051e199a6d8c7b7117e005c0438029010a201c0f781e11db23ad41748ed28023021c0428eb91d4e199c00888d69b4b36c46d2885c9b7f0ba47874da58b8e0f5c16f802903f63ba400b8da49b7b3c7c27f8ee89b63005c01481fd1dd2369610381ef1db5366e0438ef501123c6c78f853711a636f4463429d806200bc14e491d8a9e1aea48ccd9b123a127448c4d9b893e1284593492796fe127c4934d959d4a30a26bec55106e2366a06ac26301aa44b2470c24d11c135e62d685b1178d35d60f08c64931729640ef898a9ad707840ee89da838f16bc02681ef038e07ac2fa85f10ef60d1c1304d658d861b825f2c5af0b622f940f08c4698b316bc2d88c5903c228e21fdc3fb0ed925ce8b78b4492d316bc2d6896912e535862d685b1179e288407e893a9ab717cc2664be58b6228921e8cdc51ba236d46d883d11b912f2e5f28d9517951a4e02786929aa716bc2d8869292d316bc2d8895108b625a26a8cce51aa216b460a4d518b5e117422d852518f610045eb4ce58b5a16c46728c4a9a170eec3bd4ce58b5e16c42928c46993b47841e74c818b960b62627c5e3211d1c5e2d882f90e2d2ece2a8848a96f307d45bc45eb80be2eca13ac5ef0bd6097413a4bb380c2019475741898bee) (ReplayFast.packedGroup 6 0x9cc15bc341213506fe02f84ff1a5a37e4706886504e61f5a089c56d0b5e16242c285b106e60ecc286811303fa36cc0a3c20d1ba9044e2d785b10036051a01cc5af0bea0a242a791d923be020c64d40138b5e16b4144828700320adc009811301d203ac01c82e302020a9c3a48d6d1b2236b424980cd214a18a424c8865225a34a201cc11301d235ec0758d9d0b5e0adc6ef8013005a17cc2c584871b7603341888e430e9e00e431181bf21f637fc24984f1854e07ea188c5af0b620c4201cc013022603a42d782b71bbe03ac6ce8dbb019a35ec03e803900be037c3a7862321f613c46a383411c8a42b47244113802601bc2d782b701be16b414386c1031e046c09b82e3054e1d246a58d6d1b5a00dc08980cd214a18a424c80728e93084c00946c18d820084013874923b11d3e24c88908e9316b42d883fd07fe11da360c6c1002616bc15b82131be51bd62d68d488d83112c009806f0042009c14486910186046c09c46918b5a16c41fe83ff178d1a1625f8d508c9b12fc6b684431bd512fe2d685b10c9a12fc2268455147912fe32685ad097e3162326c5af0b5a193462c845103c232c2326c5af0b5a16c422684551ae908a62d78ddf1c9e39346bd8e451bfe110c2818a4703c23212009c2890452004a30bc12f01f1161e6c18e6b07f311046a8437987f20272114c01900ee16bc15b8021004e00b42c485850b6215b41dd822908020ff41e2850d018607f408d83791bce081c70243798b0a162428685af056e0de46b68df31bd614ac2218c1086f316242c2850d09d20de4295c52b09fe1404737452b9c2a13f470443798b5e16b42d8882d040e3842009c287003216bc15b80df005e00b42d88cf30c020a9c08e8ce70ada12646778193022619342c3801308020dec68484e906f207f41038cf686f316bc2c485850b6213ec286852b077234546fd8c5717c9004e06f82870032180408e8ce7054e12646778193022642942b680610b5e0adc679802f0b1216142d685b106f234242748a1b17de20c40ed851f00262fb468883930a1918062d682e31a0114c60998d00897f114452d4499850e180425f8531073a16242c2858d0bea153c2b6850d093239841d283a91cca342409a877b025614e416b4499873a126229ccb9b16a2098a298c5ad05c6391472183a90e6e340225fc5310c020e7429c8253097e379c1098d088a7314c4300839d0a721a14684453987e20e7485485e1049618041ce85af0b620dcc29c4601875e1802307c3f1023e42a401585328c0316b414383a10c020b8c72285311a0118061d583a1073a16242c2858d0bea153c3008d0d1cd615b409a81c70ef604ac28682d71736098a300c39d0a6215b41f88601215200c411785e08c0334642d785ad049a094c67d8cf309d237dc68885370a52330a2f0c031003a333a29cc2131bcd14c61ce8289134913ae00e86d8897f01546a944998b5e16c41b94465893e35ba22ecae31082003e007838488af115c10682071dad115e80d82131dc510a62148e8904163a12214c20d042a3db21c6cd131a2d0c2e180830514e90a3e67a828f04163a520a8c30b02a10e1e1828a6a86432ae459682ff17090c5e59c8ac705fe2e3a185c2110426081c770415182a20e320e5c0d9015f013c03b4011885200443ff8457064208c400b8029062d00461c3845704620c8421480170052004418b881e8023115c1188011064210a405785a504fe072c22e830b11b60c04627445d8bc215242ac860f048638e442944578fd600441c38429064202bc40888530cfe1e941498e6d03b21244344861123061c8c22b8753029234dc431445785f2321c67c8849121e218a1c3cccd0642062c16d8429002e021c01481e91cda126446387b10ffe07741c344298a3e0042184c3b3088d072e23c8083010a185c1848109019d06262d2908e815f02bc0e58189002e009c3aa810e831302bc0e580fb00221eac0c481d9054a1a4430084290f66360422b442990d203ec015835d18ba2264200872a831300442148017004e02bc0e5810f010a020c0c480111a9a115e28f889e8397335c42240af8396004405784298a4a226a057c1cb0f56228c0418085019e1d6c63a8011085202bc43e845708aa20bc2328898815f020c04280cf0eb602bc65085310bbe199c23488991a5621f2214c0110b4a020c04280cf0eb6228c63a842910d1072e27581cb0f4910a607e84288397072c0088083010a033c66b84bf0b4a117429c80fd0af210a4228888c8a73004428f887088bb004428f8762839700440418085019e335c2d28e6d03b211743a985df0106021406784bf194202bc214853101fa072c3f7445d8022335c25f876710e638ac70588af08ba100441944eb81060214067801109d6335c00885390d8203f437a46c18d82004229cc0110a721b0629287ae8a731b040578ca1010602140678cd7097e004429885390deb149443745398bbe169429c84f90c0242dc36a8e4b11091b562068451084d1b06008852511751a0e5d190bb16c1199e3a789908c2f31d43a944bf8ea6128441e40af8112020c04280af097e3fbc0b78f5289d714943b04429897e32842a685df0a6214e476e84f90c02160414990b7054a0764222835d08521fba25fc089010602140578f9e88cb12a4232894a89330044292851f0f1639b43c643218022)) (q (ReplayFast.packedGroup 6 0xeac799804d1dce1b1416d807516c62fc41808b08883b01ac16685a3069e03d420a841c833f0eec4cc9092801b067c03082ab0232455c8c39191001a07da08cc00700120462279c21301b639f2275c2151cf912663838f3089273cc44ff8f2887f3019c06c80c287a31c54246439586a212321bdc34f15a107360e681c504b6006c41343119e52084479742e7877a42a405b807685ab323439b8f3485a30b0c79842b79cc601da131c2730cf1094e15f8f30849b04d4798424b82523cc2114cbc914fe3b22112c8ff1a05075e52a8b5305fe2b9a0e0cae117560bfc5a7416182c22a341868afa82c30c141808a7682972954182830114f1044e549863c811f2a4c034c06906020c2c1828fec80d32a1422d804395160c3457c4015894e295a009c015002633bc0098043026a04a46e683f91ad1010e0098dba804737cc6b682b71bd5004e00a8289050e004c15386010046012c091807702621bd42d682e31af616bc2c485850ada0eec7278e450a1a052a011c287002a004c15386010b5a0b8c2f985f504623564011818d1a6a023c31891550ada1cdc24c8e4f1c86044c1dd8e4500730cfc5574023850e16b400982a705c6005430082530ef6377c2008685078a1bd2009c01303ae00542c48585050e15b401180390a1a080409582c31a0100e61dc824b0c1e1802011c4990ada004c0eb80150b5e0a24143823100460ee401c80690086209c6a98d1919e6341468484e90c062fc2034c47f0c3208a46738cdf00ae1cbc6714039802a0a1c01c8043877213aa01cc8270c020afc6804023893215b400981d7002a16242c2858d0bea0a242a7850d16a214e45cd81fd0402006c0de802305aa00e420080771a32339c68684fd08922f62011c1350266339c68685eb19e633ec671804300fe03840b0864709e60cfc1a18d090046344201cc2bf10760f14680401383ae004c2c485850bea16c42a781c100d215b401c813b0096043c413850d0a7207f40ba80311bfa35ec6ce8e4f1c8a392407284fd0e6100e62b6806b0b1216146ad82251af20ff41dd80390a1a047c10042258ada01ac0098589050e1bd408f8011007214cc1fe82d1152101a6034813e8383075c00a80130b5e16b414382e305860afc1128ce7027234143998cf304c616c4118824d037e33ec0ba81c1062233aa131c5f50a9e2a74131422583ae16242c285f50a9e08942b682e70a72092c28642e7825e1cdc6af8d630b5a16bc129877b1a96100425f84e919ca37ec6444225825e16b414381d705c60afc161823105ce36241bd8e5b00c203840b0824d04a6191c7138df322d201fc0e08271044a010c279833d0ada37f473c85371ce50b9e14385ad05c60b0c2c485850bea153c6a8856d049614345a885390ef61004326424b891a007441342298b5e0b9a0ebc0150462075c67b82291c2237fc09781291a9e35c46a8872f088634b46858e08845304d46ff41d7802a075c1148069025a3402034c069050e0054300811f00721a4468a422983ae048c0948d5903ae0a1c091812b1ab604a472685f30bea08c43428ddf0c32092c0c68d351c3605bc04789690c62464428d885683af08c40eb839504520f4409a8d7b0e5e04c409a8d5887a304d469a4229872a075c143823104520f4208bc1930886045a1e8c5850b1a1bd41bd812f05ad08a61148587087e35421cac22903ae00542c2858d050e08c43008ce71a1a337c16b81930e5e338c0998d150886045c32786cb0ada12645a08d188453075c00a823104520e546738cdf0e5e338c0998d150b1216142b6850f1a32356c27f8441098e31f21cac5850b120a242b683f10776143c03b801d07290dee6a08d890e5e358a114c0150b0a1634144828704620b5c3008d351af61cbc6ac804b1025075e0eb8253002a081c6858cf283af15b42c285890a261634129824d03ae00541e8877b06f60f1411443d1840e33ca1bdc083002617cc2c485f50b160a2403380490ef604bc39b803307fa0d6c01c912d116645ea188c4930c8e45a433840158426005215bc4431aa106fe028810e822716bc2d88d610a4a1bc2011c0550b5e16c40114015850e005406680c71b5a1864692409380b2043a011c34b06f5005602f85890b0a0a1c2b68499022600546d68dc11ba21864125803b0bc236d413980231b9a024c1dc8dfd0a1a2d441e840238ada37441398d250932112c01180939bfa372429b8bc0804715b46e885af0b6208c41fe8dfd1f5600e46e4818f07ce024a00ac113093215b42c48585050e153c118801509f6143c286806b07e200e401183b9037e379c30c81c50e5a34ec02b865f02de357a0dfc18f00be00ec0df824d04a637646fa82731bee37bc3eb8072837f00ec03781bf038a439c39680571fe106fe0c785f51be6098c41b8073054e188c87d811f1ada110408b402387e216bc8548031003a07bc6f3822f0045051e3018bc4804737d46ec82731bee0adc6f74015893215b402f85af0b5a00540358b5103fa2e6c6fa8031037a376401183971bd613f418840238ada37d4139807f04620ff46fe80391bde063c29b83e72235005624c856d050e051c30c824b0bc214ac0df8023002a1cb2295c3970b5e16b4295831197e614945f641bf8ada1264089814704960a1c30c85e107fa0f6401c818f037e083470a41bf837e08347028df91c1a) (ReplayFast.packedGroup 6 0x141e5e98be3096a2f7a281c3b30d99072602b81c8811b032404641998332223a129c1a723bd00e61d08038821b16442cf859704a504160868105070113ce2928c6289e30b4413244eb88161674778842488cb06c423244bd88de36144d444998a9e1c5a158c6430561124e2e18b788847439c1fcc87b0a210fde2a7828705a207c21f5c2f7237d0f8608583bd86da10d21c5c23b02410e26466901111dd0e162d78d2286f703f4514435989ba08ba12dc22f04b50d5603f911a862b1ce4435429d853a1c52188c31d20dd0ba686582b085cf0c344d142d599fa243a08ac1150a1d03de14580f685a307ac0f7854f193d0b162cf829b05321e3c2ad42c188fa058a156c715215102b62508d92814f1184370863b0d8619941c280ad014e06da138c3e9098e10fc1c28d6508c109be17f830d16d5098e1f28b0284a71c541cb424d8a4a2fc2125ca71150d08862a787ca83870d641ee406b98e612d464c406780d6019a0d7c241030a0a7a0cfc36b086a16742ad4153843a0bb20a3c305179104662568437077e2e3208bc525196504562cf859105a503de17b833681bf37a400e8dfc800b09bc0024067838a0dea010c45508b62df2002c00500ce13aa002c0051e5d003629b8262800b001427d80de800b019c73e800500d60882002c01100ce39f400680051a3e3474010820d0426037c7958f291e6238dc87381c5058a27fc1f082bb04a60dec79a83af01ee19b479b40f79e663cf41c8814680430044002802081bf019c73e820d04263cac5a88f2880cf037c79e801100ce001406d919e81bf037c27d84fd1e6e03c606d819e81bf037c06d801100ce00141fe80c281bf037c79b87371e6a0e841268f3b01b611fc362843f17b23b9c5eb40df87e20044033800d01be3cbc10582111e563ca402681c500660d241aa884681bf004400280d91c6e3cac1dd8116818b065c595402181ba467a006c0f71e6e0fa40068f2b005a031406f802109f607f206fc0f71e6e037c0788f23018a068422481150386461a062c00d02a63caa006c20b1e5e03dc79b81af1e7a140c0788f230342112408a80050496028408c800d054e0312125c20b1e5e03dc79b81af1e7a140c0788f23000a09c401082a7049506be0788f23034203dc79b8449022a037c0d78ae3038700b403f81c284e303c47918115034203dc79b844901be2b8a125c2ab018b1264799402181ee3cdc0788f2301be00840138005018a030c1f787311e7103de1f8802f21520eec73e80f7004e00142994153805a13c2078c0f11e66092c795820b1e5e0b0479840f181e23c9406f802d02a609c432b82d107ee0ab2168c24b1e56009c002820b041a3cbc1fc8e7c855b3ce446b82e9038509c60a980f11e4a066c03e811504963cac03181af055a009c010800507c209bc06141af8042009c00280c5233d054e0788f250336037c0108027005a001479e8153018a030c1f883ef1e6e3ce43018485035e1b4c33781c3845e3cb20d7c3ef1e72121405386570b06053c25e81af1e4d054e79e80f11e4a066c1258f2b00c600b41178f2d03860ba40a986711e6208c40948e7d040a1ce4794415380fa045406f867522d2195c5b3815307d60f9c23c8f37215a3ce2125c2d1049509be06e80db05cd092e01681fa822b092c01681fb049609bc79e8279022909be1f9824b0042009c0168005018608bc79682711e6613cc24942698a0a108a125cf2b04de379479641cd819a01ca0c7c8410709045e103820b1e520d1c7974005800a3cac05a824b1cfa3c9c1038f311e5204d423f81291e760eec1348f231e6e1b2485280051e56045c0c781cc84d3092c73e80051e560e741e283bb07823cec79b8f350a0210fc1c44253819a3c9a125c0050443083479541cd85563cca0c7c18f0352069c7918af71a8904561298f328223030405a83bd04d201da002c1111e46092c0024111822a0444002411583f6006c05a800500ee0eec0fd81c51e520454108838a822b3cdc0fd80b5000a07141008f3d022a3ccc79881351e76110c39b86c51dce180c6454111839a07e408883151e5e0844794804d03de135411041cd9e4e02d45a881fd04023ca415382111e623cbc09a82db051a3cec0e68f370886045c32786cb05aa15b41f58f3c800b39f41098f291e62439c16182bf1e46001479340bd87720e4a002ce7d1e6602f479e82131e5214e40028f3685cf39f407bc2151e5d02f673e80cd05ce3c941f683111e66063c05e80b900be347c68e82131e523cc40e290e7000a2d4415382c505763cdc28385a301ee0dec79a91b3172e18dc31145398a162d42002c0cd031e0ea422483e9000a09e41358f3d071715b479742e7862239f429c8f3707d60b9c1c545399cfa14e4173c1c505cd14e607283111cfa0e2c1f38f3905ce0d440c780c11cfa439c1538b971e6a0ecc854438b81ca01f40c78652862339f4139826d1e5a3cbc50f82e784263ca208ac1c5006200a400d8077022a3cdc17383910e1a04ec0e6870b0621045600d8077073a3cf40fc802d005213ec1f58539071604542958f22822b1b248528f270326045457b81a707fa38da29cc02d0a561124791452b8352048218acf2301b207f42958077062a036403b839d1e4e0a9c09a8f3b0e6e209c2b68f351e6e3cf419f8117214e2aba295cf31057e013c79a81351e76))) (q (q (ReplayFast.packedGroup 6 0x308a2b5c5b9217e1c8c317856b14a612ec25a8b3b0e5a2e422b5d0bf0e4618bc423856b16621cb4521456b8a4a37b2272c40110b9120e2728c3486b314946334299906220bc20085b90022101414c82fd10be154c2b5856d018612e4241867103a2167426e87d106b20f345ff8b0110961e3417c88578cf228d2338c5b70b7216941dd83b91fe203ec85f8b010e3647144208d2123761b5427984f8890720c414c885f0972154c2db82fd080216e42d2885710ca19c427986050e7625943f884831bee074242fc5cb002220c44178405053216dc17e84010b72361c28785110b3a0eec6fb829b17fe19c485f87230c5e217c13d828d0fce3fc407d886310d30ca4422486394a615e4579485f95da205e2a785708ce3215c5798864853712e41e642999062101441785cb00220a643e98816853320c4202882f080216e400883bb1bee217c2d0858d05360a643a986710b6e15ac2b680c3023e218c434801508fa38a42fd878d15d921a62db8bff15da1e3417c81630355218e42b886515e611f42fd878d10c5219642b884108aa317a431c1eb02a1217e41885cb080a20bc0088817902e0b6242ec5cf2156215e2928dfa90a73484425484f9082211c58083010a4a2cca425c5b715d921262fc85708b7316d42dc48478a4a2e22422c525175516e62dc88418a4a322a291c9c30a6a2c34291818e9077137441d483d821604e241dc59d09b6042c21b4833849a14a4397478d84ba1e3413046738b9e1494339424d8a520932418c5250a522ef2279ce8d09e5138e2718bbc87bf173c2948525179507260e483de905f159c1c88510855b0fc4156482d81d6058a415c5b91d2e13943d342398bc60a4c11c45878946161c3374487897204fc24380750835209e2508920904b124453f8ab68e5b1cb416a481f83f2074240ec5dd0bbe3312213c31901850a8e20680fd0546109a40bc11f018514e66308a5d0a7225ba403c807126513862708bb4902717dc2b8472f8a0e12cc25d8bd4870f0c348c182ef0286192a137c38715020e1c1378aee870f1cbc17f8387154120463ef8a191a56285a406c51f17d91b9e3738488900f126c5dc418f9266127c5dd405d80ba063a3cac05d0f29106e02e841a8da70174369479980ba1e620e4c05d0391042e02e810a8e0f017438346f580ba1bd2082c05d0209094e02e8252858b0174162438180ba0e0207bc05d01ed200e02e88e48fff017485947fd80ba23e23f6c05d0fd91fde02e8cc88fdf01747b047eb80ba27223c7c05d0f1d1f9e02e91d88517017414540c380ba030a019c05d0065105602e84148d230174843454b8a96078c3484419890610646fe420f81fa083a271c5471781138625089328473138c27084e504711f965e78f9517dd1f8623790b88fbf178c58247dda19e13223eac0fd1b3d01763ea805c88530ddc8bb438d871a05bc21447dba0a2140483e4187830e24dc06740a3814601ca3e6d0f503311876228861d09421f32271c4e318f11f5e0cb81b68fab100441547cd88a21c9a3e5c7a51fbd166e2cd8cbf0a4e2fca2cdc5210a362fba2cac59f0b2a166c2d089a70a2511ae2c8859308d6246a3dfc54d08de26823dec4d9038a122a3d9c29321a6124470381d9099e18223d8c84b13a211444e540b19ad6262a03cc079016111764af8957097625b203cc07902de05a47a2418f859a1e5420e400b88ba002c0c747af80f602047a94791838a1e440fe458b8b72162a3d5c07f00f602047be47a58892110483d479d884209c23ccc10b08691e562f285a30837106c20c80328f231cdc0e2804d03de135442346d38b3a1b4a21dc84910b903be077857f03dd024e4358093087508fe16f85c9047d1e3602981ee8f170e0c04c46918b56128407e8d7288f711ec34889228f0739d46594779896612c45ee4775a056081c82047718bba266a3b3cc09094225323b1ca4d08a228fa3b0c4430ed91d6e0678ce10c1d0a862be82a08eb301fc03d8f7a8e0f154438381d50f1d1d5e21f84411fb91d4e2ca859f0a1d1d3e4f489e30a92330a3a4c54b0cfd1cce17c894c8e630a6c15442e985d20caa360c6c1192a279a397c38716211cb61088ab68e2f14944ba47158796096a383c707088d1c2e017801d021d1c1e47c81e708891bd60ea8f3e8dc3280c49180fd165911ee23d86918d221b8449846f1a15e024a370c30d12011b4e07c83808d8b2c6424f89168d830bfc177469186020bfc489460d83621832342c927094212744954679985a253c29c8c0a8ceb36bc5d042a399b20a8a0e0c2e31df105860b081c08ce727f45948b47123e14e45a640f381e614aa338c5950b3616845aa822e8cdf0b04240458b8b7616d4563410b8206042c019408d832202321c4c4a5071114260c8850884871524121402d805a162a2c3c59d0b0d05ce250817287c311b41f0410d8b12043215bc0d9056d027e891809e8caf031c4324165850e0592329c43f0f2119360b487568c7b0b6c3f041f18a9e07c231dc4a511dd18de03d885e8c1f06944e943cb81ae1cd2172c5970b1e14341dd850f158617948bd807114f608dc1bf83cb0f062a74172853707720ccc339822a8c0316a445042398b5208e22f5c54f044d15de2d585768afb16a42be45e18942382a2c5c0191ced161e20c90c08b07152c3ed41f185ea07c229cc4a11c55) (ReplayFast.packedGroup 6 0x109414d80f8884b3a4485f87210c0e1c6c8dd80fb08560c541fb84c9127e12d40d88b8486670aa402e801101160dec383811d003203bc2a683330c1207641ae83c301f63a44714840ba17e1c6c8dd842b0a2a2892154c05d0022022c1bd8707023a00bc08280ef058a15342d784470b3a165c2c882a907b2102c07c81cf05b20a6e0d3829b2215102e099812f0d4d0dee71480ef08160d7474890bf0e3646ec2db8e97183e32a41bd851f1291102e0458e2901de38f42db81d91d2242fc74b871b183e32a486985e10922262447143f78a3e316a18ac51f18910416077805d01160b6c082836b05b6349c045805d0a9a03bc082836f0666182418a83c1077e05021f5c51f18d10d9648a842486670044154811d0ff9041600882c50a9a111c2c884d9020a0d92077c05d011615343e285cb1cda0edc00883f701de08dc273878e85af2c9422a8b26846f040480f40ef811601741fb854d0f8a172c73683b706de0ff426a8011058a16bc27983330dea07543ca82d7167e03bc11b43b7876e1e44674423781161354008854d203e1bd2115cc5f08aa3132010c021170e11445bf40ef823a03bc09780eb045608dc3248441098e31ba16bc11d0b960b5c3c8813d028a03ba199c08b00ba15343e28011058a172c2d784d506de13cc0ea879513761bd408e83f71cda0d9c286833308160faa199c7ff10aa185c199450d823a0b5c3c883330a0b03b409e44f381160174736854d0f8a0dbc2e581e909cf1ef41d98ce889b7394c22d8ca8890f243c7aa871b1b5232a21fbc05d011615341df87c487d72ffc1ae83eb0cf228fc47e861d14990fae487871b1b522bca1efc54d0ab61bdc24543d18d5209821dec2fd065e3eea1c7c5d70022111c2ce84d90f310aa62cf82a880bb01741c4c5290a3e2efa1c0c011088a122c1b887fc86cb07f416942a98b220b5c3de81fc80bb173c04580250a9a3604736805b09aa172c008805d0bae3b1c3f781f90ad600cc20a810b10aa0aa202ec05b09aa172c2d7801115760dd41a68477178e0d246748791066615fc33b805d057604f21adc49d18090cee1b287f68633149418c43398a4a0ce41458b0d1a55022e04582cf8a4a0b3a19cc51f19090c6628f8cc0859f147c617428b8a3e32b2126c2f7094e055c1ad411f806208b2088c5250a522032045c0110b96022c16d824d0802101c1ff80c30632047c31e83eb0a3a0e242b6850d08d2044436c870b026d093604582db0b4a00442db828b059e154c1f9856d0c7a17ac1268d2706721fac2da82fd05ee270c7148620859f022c16d833b06320e0428882cf0022041414585cf08ee0e2609d813f009637821c0c0110a660fc42b885f90fd50cee04582db06760ef416d85cb0022139408f84868677022c4f583eb05160ff412683df138638a47aa428b811616dc16d85a500220e2417e8105049a16d414585530ada181419d8d270e760bdc291428b81160e2418c82db00220e04145884906750e060458011071204141f783808713022c1c782db07120ef620480dd06710e2616d83eb002211b4272811f03560e24416813a871f0fbc1fe83818c7620ca1adc709110d0b9620984a50cde03ac24042c98022030a11cc2f719c1084e08c86031e16084c81741199e06084c814411585ea0fda082c31909c9040e2d885e50826168a04fc03f013d022e4188239020a04542b3846d002210141c4917b0e1a040c0fc850501160afc1c7813f0276105439b835b0215040e0828011106208e408a84e5034e159c202870d08da0b241c781d10fa60e040818118859300444188239020a0454236838909ca10042a985b905fa0eec1d98ff11d9a03ec1648841022e11541de42c98af616e42d28b010c0a1cec1f085350ce61b5208ac2e5063e047c23685b10b96004408a82c9057e04fc09d83d100ea040c1c0850c822b11b4008850f0a22167426e84db07661e62082c8310472045408243e18a4a2c3208ac46d002213941c483db023e01c408a89d903f214141c7841509ce15aa1c7c46d00ea0db41e34115871e022c64085a107c21fba082c831047217ac05a811503f211b42e580110dc214342ce84db107604141f087990bf6204c39a81ef09e51b8641882390bd6047c08a81f908da00441c783bb107919ce22a84b30ce51b5670b8c7f21e104562e581148bd7004427241158a1e14443a981150b3a0b6409285ea8da700741ec44e786ca0d6a1dec57b14a61454683884d1d2e139c5a78ded168d04662ce83bd0da504162ce8105023117ae6c383b3086915ae2d884150ffd04562e5811489e717ac88344878a3a14341dd848689cb0ff414cc405018508e611c883109ca100414c4487877204fa14cc4f310ad08e64188401053208e416782bf03f213942e58405097208842dc90bf0e4618bc17e8a9d090e214c43482f904f61e32243c4b905fa0044580856b0aa6129c3f8848707721432339c52518e119c64ab8c450ff2290a11cc83108020ff400884050186047c27286710e5a38a42dc85a5217e1c6c39091bb0c0e19cc420884506b2045c36a840d099206c437088fd047225d2339c83109ca10041fe8011080a030c08f86710e5a13ce2ee8e290ce612d47aa84f31c2e20ac65746738b7242fc391862f1c52211c42785530ce63d5455b85451c491cb60ab81aa8ce315ac42081170962)) (q (ReplayFast.packedGroup 6 0x1a404d89bb011e00b418e89c30b9e07ac2be82e3205202c42be85b7098611542d285590c5e131c1958846811f042c03482a1005a004405a808e81f3042423681408137042c03489bb138616dc29a80f90136149461a409b8ad616ec85f871b0d3e1c641c382ed1b2a087404d40f98a4a2c6a047c2f7095a3b34084871d031901a6085840101f239b40ec82a100d2125401685cf1a422ffc0ab85e5031237c414887b10426023c1148020842715342d790b483133bf451540f98216100442e810b080203e20abc189154d00562728157083200520c4c49d154503e6034810b005a03e418e857d031200b42e781eb05c62c048378553078a084a0c4c117093a0d6207cc011005a0a8405a806917fe093408583fd059101a6085840100d103de01684e080d303e42db80f709b600b42d284511cda076401087b104fe15640c4861100d216d4441876288a3160443240f7805a03dc2db89c30a6903e6016810b0bbe39b400882a1016a0ff4164824d03b216dc07c84870ec608ac2288586890f136c579860108b6294c2288abc81f300b42ef80f79cda36042c581d906ba16dc24380f88137026c27c40b5816a02dc19180f68bbf270c2db885d0a6910962128ab5093e24122dcc5250b7106e60dc87168b7342ac25089468b6b01a4190858788b62b6a2c0c85d1ea915f6016852502c106e60168845022e0d640d8845b0af606e4270457b8a4a2d3a2bbc8e911d513e629289da89e73c043484451910618442d28df109b61562150c10b0aee26ec6c08e6d06ba076415084011c510a8633f84f3005a162c1508a31068a28942288a26854316941488ead1be2184485b857b08a20a8427c895a8af732a46358558854303f422882a10a92304a279c02d0af627bc47889f1183e34e422884f28af7240c55180fd054a15f42a48aac89f3177c2a484f88aef15dc085852508022c322bbc9c30aee19fa29ace970b7614d22bbc10b0aee15ac2d28525103a13e485b8ead08023e1c52c45778ad616ec292881d1d2d15ae0168525155114d6016852511aa15dc4f944e18a4a2b8220ec5251039102e61b8aab13822ddc2058b1c868b169485f83450e35042e28f852902162efa20ac3d104b9052625080fd19b9042e0a4883109aa10740ea80111afa10542a885d7021614a4270802d029220c426a8bb303b22a541378a130b9e0a444418df10d12434c32e86950d62473a270c011083a0524418855103aa13542eb8d7d082a042c0a4883109aa15445d982f5050e447c0a9c4e1188505262e78831004a14a420e856b1cda07646c0802d0b4a108c2b38769152a05242258153100e063e172899282a71f7c3948559230618444418a31130a288c0a989f6829300b42948831083a360473681d90b9e00940c784230ace1da42b5837103d21ce40e28587100e3d54588893d136a2fe45118be3043a0524444418f8b9e20c401285290ad639b40ec802d031e14d454a456b935e15245e045358fbe16942ac861111062042273c3a51e1d138606b8260883b20c40168e6d03b21074270852916ba2f4454b8a1509ce0a44291ce87041614563448695216113864188d8106ba173c012852909c22edc3d38bc48a1b28fc6f88ab889932ad425a8ab0890f13242c0848689e731e4410840d01fa27c21b2c365094212744b643658b1642fc38d91bb0e4e0d9456344c99eaa243c6998c1e86cb0d946f8840d14991076264841c89cf2a5c4418a14899320c46c085cf004a153417a82870796041c130442b9be2307a212c4a11cb9107681188308817087434143378a9e349c14383bd066d07e626a80110bae111c76381f906b50fde17c838487bf014c02b818c871f135467483491d8d0e265a4867e86b70da41ad43819faa1c7a1bdc30919d10b362a886f4827b0aec166813c86b713541b8856a853f0fc41f987248117147c4bd402d805a1004016808b0a9a004414f84a90bae07241ad81d5082a042e085870e839300641b881c907010d6e045829f06b60e220e4c5d70b5e0044223859d0b2e16440e4435b8a9a175c2e58d811cda135440443458bbe14d42a4867e85ab075438a8444853f0a7c2e7808b004a0b541c4433385b6349a16ac08b0a9a0d340ea85af0022172c6c08e6d09aa42bc378805b07be1f041a48ce9045e1e4416a83cb1616098433785ef083a15fc15d813685ab022c6c083490ada1c9214fc08b20460e2211cc0110f1e1ff422340f9987e3a5a02ec1d9168608e41a2402d81f20174045802d01df0dac766402d853e076407c80ef0116017400883330e0e00bc0168e91023a42fc38d90d31b32047452982d5162e12ec58a43458966294c25a82d5165d0cce08e8e91062a16dc74b8c1f187e0b544c4851f133d0c5618a851f06b50c5628f8c268553147c65b429f8116017407c854d088a0a7c1df83c1046d0a7e2a68011088a0d143c740f980ba022c2a680f905370dac236838e81f303bc07c811d823a0c5422a83f6823b116c228851f18f903e602e83fd01f1041685f87230c5e1c6c8dd90d306ca1c9c2c08671053e23d45268a0b0c1a27ea07cc08b00ba03bc1bd80f903b2004438382a91d220d74714840b01f60f041df901e81f3022c02e8011058a03bc1bd870705520ccc1ae811d005e38a4082854d0b5e122c2ce85970b220f640e782d90a9a122c2ce80110e0e) (ReplayFast.packedGroup 6 0x1f92185c5a70d390bb61768cc285370d3c6d1404385360c2c02143399c2630f219bd077074a41e2190c44f12a50c661d09068862f0c5c78683a920ed0c5e1d783a11e1d0c561d0907a86230c44186830515e10c46536830115050bb65a6821d13c50b9623d826f04961e2c0a542d7a0fa0ea478942cf89fe13f482542b18bca343a14dcb4b174a0bfc56d424b84960c5a12ec5bf0c0a0ac439e424b84960c345388af480d701ac14d40d581aa0972165c2cb059e3192168c321150a0c041828a6e859f0d7c61942cb86be3022164cdfd07990aa683f90610a6e4202150ccb9096a324a035c06b194a12c4648429b80d632da147c5e50ae5026669783a70131011e0238d2e85171abc5d78d66840b0e341474079813234bc1d189ab000a01e40b58f9a80f33eb41d18fae808f01e4102804684d309a427f850120e909a682184fd209108ae76283f8842f1cbc283877917d5075e2ce859309e506e62f284a70709067e484849b15910476603849d1851046e3bd826482331dec77141178e0e0092088ce231801042e2008024802b005451b8455147104160f08882813b031c04e40f78222166a079c1a7221502d603e87ae81630b2c079409d80821b7a047c5770e85017617283d9018227d4325401588b63882006c05d021600542a7829b001a0b3a045c36b1c790036085805d002a003417c84ad011616643e3408b8a9e4352006c10b080a005402e854f1362003417a8287013a006c8968114801b042c00a805d0a9e26c427d8231005a173c171857d063a022c2b69071001a40fc28883bb041a3c0a006c83703f6417401881bd1bfa41b41f3800c811700b402e831d002a153c08589b10afa173c171840107c21014831808f016217ec42485530116112c05a81ef038a082c81f40b586da015c21c40b18d52153c20a82d1106e013477c408f805a017418e80150a9e042c4d8857d0b9e0b8c8318211205100860aa811b03550056010805d0a9e042c0168011080a0ff400a870703aa023c4f581010f7215a419186f3034e13540fd862506f5023e085805d002a00b42e782e30162023c08583fd0ad1023e02e801503aa00b4085802100221c1c1fe85cf05c602c40ff808f0fce02d430c8ff2816b38f439b8456816302c40ea85af0a9e00b426a8d811cda0c2439b85950d2202d42b682691df102d60168422802b042c200805d0a9e005469387b9016a05940ec885d077a03dc2bd85bb213e42fa05ac05d1a4e1ee417e89eb0aa6153c10b885d077a03dc2bd85bb217e1c6c34f86ff0dca28c44cb8a60802b0054167408f902e017200ac5cf005a0b8c0858401002a15b442e808f21ce361c05a408f8b9e00b4171810b0afa0c7408c80b4802b042c0108011011e129c00a408f82160174010808f0aa610045ff885d01150276117878c811700b418e857d083a173c171810b016a2c041df80f720d216ec045408f8a9e0be401685cf05c60274047857d063a418c10a8f02813b00b412e88371389023e1dd87910a210086085840500420ff4085408b89063a5a034c2f50a9e0f440b2402180ba042c034808f0042042c200811d005a162c85f87230c5e027404582a9022e06c4082832a822f127c5088e2b17090276016810b00ba10042e782e3063a0044383802f013a07540ff8019022e2c0452f855300d6106c0cf88131bfa11f20cfc0110e0e00640ea841b005e1f9c0ad8b82822f00b4082c51f02950086085840100d2042c02e802d011e39b40ec8d8106ba041413d8021022e303c115411786ca1432082c5cf05c636040ea81fb0e6e3be2010ce29020a008460782d7104a2892082c58b121e0414391862f099237c47d38a08811f0044383801903aa153c17a8287225a117a034c10b00d2100404740698216100408b810b00ba075c42e85cf005a0b8c02e854f021615f405a81b91602154c034827b1b0e20dc12e81c50f1901a62be885d037200b42c590bf0e4618bc03483290b02211c25a8674822f042c02e81d7080221740cf83370e2e0d6408b8e2b1469075e01685cf05ea1004171857d063a06e442e8b0120de154c424825102330f1408c414b8296075a077c58d0b29023e28f808f0a4a14e205ac02d0afa0c42023c98715fa011c7f1409b9bf63772034c4250d0a1a6c48c405d82161004085809b051603bc02e8c3f1a4216dc034802d016a41ca02ec10b08020172035c06b096636da126c78f0ab5017602e824d0516026c016806914ce042c18a90bf1eaa0b2438c83890816422434a82a080bb0a2c04d8069021600b418a805d023a101417b8a6705923d546548c1f085615e40ec80fb1c7a1c7439b875b02710b261fe8769217e1c6c8dd8f551952394c27584b31faa2a9202ec069062a112c7aa8ca91ca6307c2bc80fb08960a2c04d810b00ba0efc71e428b80d20b3a0e4cf8f1849067e2e785b88137042c200828b021607240cf844b013507260e480690631072614580690216026c22581c9033f2c7c1b5819f09b2191471e41c98bba270c19c409b8592042c145836b1c7a2c7c26c802d00d2299c0e48495013507262a681c903d10b2603483e1005a299c04d42a1860a375c2aa84ff17b628c2145c24d005a01a45338e290137147c04d424d80d2047205ac2a908b60faa058c597028a1cdc2ad409b868a30da047c525051501a608584010216)))) (q (q (q (ReplayFast.packedGroup 6 0x3fdc0bb900b01223b8c0209041001612ac70080e5208e10c41df808881cb059c43d9043074e195c31485630d55027680580911dc60104820800b098202343328627228e195c1ce809d0762411a04ec4310e56049c1a48fcd208603946a34091808241040ab81310782048c0c44089939e0dca020c0410192402a020d00b0082059c00584c1012218cc2b187d6802b10041c9400ba01604fc7b780e702ce0604820817f073a06ec821833f0016411c0988ee30cae197c31182310d862abc824856d070e40da005c181208205fc073813f0376112c1e385d90212048c7e681932086110c025818120820cfc032813f1ede0324020807b01ce0274044817f073a37fc7008101002a06f436780e51fee05dc0bc800b093906f60de81db049a07bc80d41bb9ede03240208167073a0eec3768ee2802b0054212413f837e039a005c1932086110c166800f098e002c330827d0375039e084809d0e1637f204ec13f013a049c823409d813a3dbc084813f01ce02747b781bf80a22bac3638dff1c020962073c0e9037d0276008813f02460604225817f078e3b8c820904506820e7404e80c701ce0d8c11884df09d2406c02b81ed201640c40b582351fee40dc0d28532827f3f348228221208e04fc025805708ad08860bf839d02620ee4771904306c20fac3b68f6f0d923be422b90a504420c3a1b0c17f077209d62249042827f3f340bf844b04ea110c82183bb027d09d6822827502fe0eec821900b02fe0e743b686c90aca0034263846284eb3f340bf839d02123b8c13a83610c4643ec0cc843886c33b8c32b8ef908ae0c3c7b742758302410401d817f073a059c04e8f6f02ea402c7fb87cd039908860ba83fa83034044822817f0766410c1e08ee3077e411c1ce818107963dbc21f83ea830305fc80583b3208641141e08ee3077e411c1ce8167087e10ac355417fa01605fc13a813106c2042438581271f9a1b6482184f708922eda0bfc3db04ea055c70081311dc60334281850d02fe060411086ba8a1b0d84820827502623b8c01d816702ae3dbc04886310c4e195c36684f68a070d84820827502623b8c01d816702ea3dbc048863108db189c8d943db84ea042423b43d38522145467f4275a08e04245e385cf208e0d8482081572016131c13a839b20860e5c1cc83d3003a03042e480770df10d860ab805906c2410c2369047087e0f6a236c1311dc6049c7e68361208611241d48bb6887335fc7fb442ba25e1db21edcbb7074e10e21b0c10900b21afa0c4c0af027d04260ab842b20820424366904306c204c427b8bb7089206221b0d043208e0e7c21f8bb6821310ac82083db208a0d0420f8157073a11b482381090dfa3dbc02083610d7a174c361862b0cae3b8c1dd812320861d847e643db82ae0fbc2048b570856112c46683da893b1c1481b442b82ae140c24e83c1086210ac2b68ef8893b055c281843108120fcc215443980ee3b8a215c5d90a2209a4207c00d18710fee0cc8ff687d70fec32b43df90f6410a1c3c235047a40c4804901a864f14247fb421382563f320e4c00f0313049c7e6415781ba40dc06d8fbe823b0c9c0ab83df023a0e1c27e818882af00340c484951c522ffc2f282130392422c16e815705220e1c1f5830d1a410fae08e832703c608743714327864e003484543dfa0ae2dca1c3cb19093a2c4a193c3871c5212544d685e517fd027e038809f13fe0512192c40f01fa0faa175c4ab05ee07c41ef8114851f1d5c3e54275887e0e7c32986c90aca118a131c34104c63dcc04840b78b4e10e201fc42b131900be01788dd03c22632017c8dd13c5000e00e802f005600c42f28003016e07ec14180630a5e01c4193803f063a43a48bf822f1e42020417583251b1a09d487182310e1a45048bc83e50c2902de03b80b721d20a3a283c4d50b8e439c76342498a92092227ec27f03ba06161218185211913e6237839a83cb079c0f28032839f16442cf81cf0a3913d6781820d207d0b9e173899489e7153426444eb9c323022270c4e1042a082c77444e19dfe083481d445f88be419226dd05508823f42264cdcf1bf9130e2618215041a40e2261cefb04163b92256c047122223b447d895d127625e40ee838303ea407224dcbf317f615545fb43e380ca02041f19156892f404c105900c844f016c02a8226890f0e5c1454483863a01c2235c5ab1ae5003e87d86c308920fa40078d4688bf110421f8fd686af0d5c6fe445b9b0a10d20aecf5d02ba0f32166c3e9208508de2a885cb0f8a353426a83b7046e0b3222ac4b30565114608690e5088d10e62d485ab147510ae4e680fd11d9109652d8d5714790e1e1c389bc85430a846654423818215a219dc33b0fd910762c78da6883300c46d542a385220a8a0cfc19f093e125c48342b3896a255207fc0ff0565063e0c78226881711ac86b41f9936207e21f5c5ab09e90b562a882d485b3126c3734069850e01a2151c4a10545073e0e782d887c31cdc097843887a3006c0ff41b985f206e20c7c05101a90176234805c8223303c088405d831e264c466834b00b9024e0768092877b03f47b58858871b092c13783830295035611780d48713083481e4387893a26da1c2c94d093630821bdcddb18c90d960d882e886b30d6456285c115c90d662e185c5191d09363fe824c840b04d410243458596) (ReplayFast.packedGroup 6 0xde1d884e6806b00bc6ef402b84fe0c1439f40159872044c52f400b8016402a007c0450df61b2436590a50c56028c127400b832e0054822800b1f6e00dc8208045001e00ac01a839d078a0ee47719043019a01cc31383e2806b00ac0078197002a41140058fb7007600d47b780c9168a02fc318862d0962451c0628835012100d6015800f006e065c00a904500163edc01e9043013a0f8c01a9147007213da01ac00f00163edc01b9041008a065c00a9045013a0f8c8aa8627006900ee00a9045006e41041a0800b1f6e0f940208f6f007a410c64e803a806b01cc3b680351dc500f60ab8dff1c0200f2020c341168a3dcc1e7403d8db2007457586cd225a24dc7de403b801e005482283e5032e0204032809d16cd00e60958035007900ae823803720820054822800b1f6e00ac7fb803b014e00e41d58bb6807700548228081006e41041f28197001e00ec771800b1f6e10841a0839d077609c48214039834a00546ff8e01087e2a2482183f10db20e641a98acf0702105a015c0e302d2121435686390c99003e0ab8041001e3b8c0158035134a410a015c3bb078a410c21f9046801f02940058fb7006e41040228015208a0f9401c802b073a01cc3118049001e410a024c39d00163edc0ab83b907e2411c3d080111f9a0124061402b806e41041d7803700de002c820815700a2410c1f886d90056030c024813680a3002c7db8045014a01cc3118015208a0f941bf800f8cda003c7e68051206e15b41344049802a41140d2809500b101060528037208201047718049075e2eda024c00b1f6e00dc8208045002a41141f2839d00e6188c31486c30aca1bec82183b9208e131c57f4041802a411401b90410682002c7db8041073a0eec1e290430f3a411a020c0491f9a014481b80372082002c7db804101c63fdc04281a50a66410c5db839f011101060248fcd00a240dc020903104e615b4824404180923f340289037006e41040058fb7010e15b48248279207e06a4299904300be0104044c12b208d017e0058fb702ce05bc4708f6e80a3055c135826704da40fc8189049010e1bca024c0372082002c7db883500723b8c0248f6f0ef6002c7db80e1002a41141f2839d077602348214039a14a18a405280372366410201bc0370e6e3b8c1d483de806f02f40449047018e3fdc0428051034a00e400a904507ca065c0058fb702ae017c01b80cd00e6188c31486c30c6a03142b181b701860fcc1f8904920860d0c3b688770962155c1ea40518112411c1df8051176d031e0449047002a41140058fb701c61214284864d1dc619548a3812b1f9a351c1ef4089817a065c0058fb7098e022401b81cd231632ea05ec00b1f6e059c0b783cb1edd029e005813a8077017c1d680cd21ee00ea04ec0c9019a04647b7409180be3f3401cc12b1dc500568058015017a00e2046cd470892193c36586fa802b00547b7815707de02340b386d3225902361f7904720160f64263800b1f6e0cf41a583512082410c210839f087e029a00ad00b079200540058fb7208e03240cb816f098e06dc0728665208245543298090802b3b8c0638015208901660058fb7034a0c9c805401580163edc771803702ae0fbc00a8409073a01cc31186c32022411c82086531bee410a00ac3ef1dc63b54823800b1f6e00dc82083ad00e6188c3618653002a410a028cfcd10f609d2024c00b1f6e20d44b98646807b20d47e64039a0860fbc0ab8dff1c0200f401c8ee3078a10240288f6f009245dc1bb825e807300f4821800b1f6e01bc066809d0c4618a436185630072059c0b78f6f079613dc007871f1f9900e60ab80e7208200e4824856d032e40dc401808d00b1039e1f78157077e102426087d6813b03340058fb7006e410c1d48072807b410c0058fb71fee038c0b48191007a3b8c01b80cd01ce19943318627225601cc0a7809d09ed039e821803d1dc603340058fb7006e3fdc0c8816907de055c0db84c108120e741df80730a12410431184b10d860b3437d403d9fee0fbc0058157078a1024265803d1ede01240c3912c81cb0d2c02783c11a79027623c909881230e54821408d81a232aa028c4c12016002c7db8157032e03240b781b70cca200c8a381a51f9a1124127403d80163edc01e807b07d2019426080e3033a05b480580c9011a1bbc35c8663046244ac0a7814d08f208641ee811f2061010632986410d5900d621f84490426411a005c09120860fc404e90a90122410c02880350082002c1a98a490e150276200800a807700ec0e6409182ae010437e8f6f06fe02747e682cd0121027601a904700a241041cf81231dc6195c31186c30ca5024601a904700a241041cf800b0982110c37d86c90aca00342314059834e40fa028c87b208600d482387371dc60e9c01a87371dc601041e58f6f10f6410c02c90470cae188c31490fb0aca014420f810f01d203ac7e68ff708860662028c035208e002c260843f08c100d60488051006a1b74820403582623b8c04e8f6f006a031c80580e5208a0f941a080e71fee040423686d0820303ac8228041079e11e40b140e782d6098a072c09100a20e4a04ec15700821bf2048c0510082024482084310de1024680581311dc6033482183a3007601cc0e4862280a311c400540419c0237fc00580411ede055c028842881131cdc7714041813a)) (q (ReplayFast.packedGroup 6 0x5f404b89ac817b372c11140978a2e329c117821a80f301e404b80b188e625c204bc079016223444bf87030c26025c40240b1803222f204bc7a30f6901e603c80970162216a05dc9290f4502c642180bd12e211bc05886eb0c261e8c05d40bd89621ea205dc4b10fe502c603e80810fb212c4433409780f201f404088b1112e25c44408411145611bc08e84890dd6184c3d18b1880f3216c058807d010201ec03f8079145622d458c88ad0eba1e8c35186a50bd217fc2a1897f02e621444558c01091e0b7402a407980f2202c047c4b50fe501e62f28079017602f424a849f012e023c3a240bd810201fc05e852d146102f603e807f113902ee03c897100fa01ec05e87bb0ede1e8c35285ff08de02ea05ec0bd05ba01f4040807f113a28c43cb830d1ea214ec02a8850817b127c3a840bb82e621e203cc0790176218203cc54513860b7405e822f003601e205ec28705ea38740b240bb8a8a02ec14381d509920b5411786990f5502ee0598549096a222a059c4b50f0102c62d682f70cf60ac2053c4a70bca26b2052c7f50e89028e64f8264813b17dc06a408988ba12d40444099872e43945af409785ea247204ac2f719b502466488ae718d225ec5fa840d0942113c72a408d92f603f463440898962259a03cc7b9022a43a4896404f8032013a015c5bf005501ce26e881e80e304cc10240658b9607e202fc13507c1016625083bc80af0c742f28003012d01562a6805680a7403c409404380a61544021805500af360473681b50692141a021cb19145643242c885b30b8e182402181d9184e015c02f8a8a80af124434486950925015602b80531456015417189c700b22b5463e8b9f00ca11bc3df81d9063a32dc3d2868a80cb2b5463e85c500a62e7c58c85e30aa228ac2d58c01081a1ecc358873b00ca154c6eb8cb680cb15c413d8ab7196d01660298a2b00aa0b8c02b8b190a42016202fcad715b6016e2aa829480b3178c2d58a99176e2f9c2e184930d2e434c3d98491081a07643df8c0080af014c021405583aa07fc2a8800b001a01542ec83d70b22182422381d900ae0c74021800b14be2b5465b8b9f04163a1a02bc3b508a1015665a8ad880a7014c0068d2705c239b40ea828705ea154411782610d3206e4334405393d601461f98568809f08bc023404583c613442a48293043a124444485db0d1e1a2402281830bd2460c2c182430a7a150437280cb02da09e41f3819b22c901361cd80498a9a36040da83b50692141c6a6404785ea0a1c0a9404189a20c2a00cc401003213cc251854d08fa00de209834c803300342d780190b1e15342c8848b006e11a42008447157600f40f4837708e60d740ec844b146625340568c08807715342c88f14803310042a6803708d200642458447007a2aec1ba803b0082349c871404180920b6c001403b806e10042a68019088e122c01d804713fe0e3c234803d06ea0d243e0834d08e60104085804d062621543248283001a1404651404d8b5e168c15c82e2808f00dc23484010a9a006401d87c100e20d342d785a3099600dc23982e30576153424584690802111c55d803d03d204cc2d789cf04ae094400682050e6500ee2a68019088e00dc2348401007a42bc55d87c1091611cc02085af007601c4012886b026e057c0f48047139e095c112800d0e65011e26580368077153400c8447006e11a4200848b069a11cc20090af008216bc085886b028a04dc05885a2803300dc23484010a9a165c26c80190ade00ec25583f703d100ee26a84d903fa100401b859700320104023803b02be04dc024859f08e60b8c079867c809311a42a6856f0b5e07a417a80b2808f0064006803701f611a42a684010ade0764239844b18aa3e5c0238d8f1811011e01b8473146500ee01b84690a9a100400c856f0b2e16bc2cf871109aa043426c84d7099e0d342398041002200cc398800d11ce0d64023803b1441011e01d8bcf17c224ec1928a9e80771a6403c894c8033011c01b8473003200ec2a6844500ae014c08581630996153426a8401006e04342cb8473008216bc1ff804d06620124112893b0a3e24e2026c54d09aa15a42b8404980f200344a64047806e11cc01d854d088a079c2cb810b0b5e0bec059403b806e11cc2008025006e11cc02d805509ae1004234872b0032010426581c30a9a0d34160800d09aa13640fe8046806f153401b803d0b2242e42a68037007a100400e84d5072e133400d84a90956010401d800d1c7a0f2c39581390282057c02482e302be0b0c023c047129901260f882db03fa12b201dc54d006e00f4200801d09aa0e5c02081e700b60a2c0068c39093600ea01ece9b091500de200854d099a12a425585ed080e01042d7856f007a111c024854d007a111c26684a908020dd41a490af1576101c255912d099201041cd85d9047607f417086f104660e2c0af852b084608bc027804d08f600dc16b82a9209e13fc4bb404f976e09bc5d8893d097624d2024c375157607a437881390282012417182c7057a0d3a026c0990ccd00f62008041099a12ac254854d0ade164426b90b909aa0e5c276828b0079012666689eb0de61ee2020c4010a9a16bc020848b1c7a165c2cf8591009e09543884041880201342038076807b2edc5e18a131266209c5da403b961e2fdc4d98a2109a6092201cc0bb0ad1) (ReplayFast.packedGroup 6 0x251422a894e80b716f402d40bb97d22fec05ac4b5176d028e01680190cd101a620a822f003644b4051404f8666154403481d5009d01a666685510e0e10144f583f3016a059403487b90de60c8c2b4815509aa0c2407781d7128502d60ea822e81532aac5bb8c110b8a076444186890d2a2c7436b820b13d9024618282910c5e184430f83291106080c8584081803209ec05481d901222db45068b8b01022a3c151892c8123076400c827b015202d405d80911b1628aa05dcad508a62b0205ac1d9003209ec05a8ad508ca243205ac0b501233a1c046c08d012102d6515846511ed02ce290826e81431534050806b80d609bc290814a80d7006405984a700d6148410b40b3832a15341fb868d1c6102be1488228815700342908c3881532a6c49c8a1d179a2f9c1968b64814f28ac65c89df030a2c62052c47f015e10f2050c34703961112049c5af0125000600086b8812f000444a408f800218fa033c4d50ab60d9c008836f0fde172c2d784d500ce01cc73683b7028a15fc277823901ea03b41e14067872200442e585af09aa0ed473683b7028a0d9c1b787ef0afe023c03382d31cb206a414c408f81ea1412040cb8108b22e7a03fc85901fa370a03ec54d020d01ee10a838880f330ac4a68c151812083c590404581fa0112036ccad03ea2b4a022c06d054900260228001801a002400080790ee6025c000807900f61e143fa865b0db6216c03e8777047e1dfc6d0878080fb000403c809700f61e143fa865b216e216c4418859020a07643bf87bf0f1101ee03c800110b600643c484730736146c4284079812e01f403d807f04fe01e404782450bce05c42ff86b715d101e603c81dd012e06c4515807903ba077c00c87ac80f309fc052809700fa01ec03f82410d0217fc3fa808102e601e43e782550f85023e0c186b515d1020613f807b00fe09040c186b5014a1e5c0a387ba80f30a4403d807f04fe07740d740018142000403e808100f6023c453876f00f221e43ec86eb0c16029a03cc079011e095445a4079812e01e4050807d010201ec05488a7105206c416c8411112502a6259884301430284047880a8143023c00080a10edd0296507885a8143023c42d80a1014a22d44eb80fb01750296047807d00f621e405286a50bfe029e0b987ba814b023c06240a1811e02843fa865923060312050c0791051025e0008750811f01e403e807f011e025c400882312c61a8435290b70bfe1fd44568019117234c4518409780f2025c050807d00fe1e6c4b1879e814302fc04bc08f10b6020403f86a30d4a17a42ff897f0a86214405080970ff60e6c50780488143000403c879f014a1eb400c8a2a812f216c2e3807900fa01ec0b98097103621b43fa84671155025e03e807f0aa235340ec8888811f000403e808100fe1d2c3b2808f0a9e1a8c2f4897f0a861d7c4288d4d03b222243a2408f800201e403e807f0e96258c3a6400980f2203a003c159022d000642d807914e600042e48009000e020403f808f05fa0b7c82f837d05a6074c116408f80fa020404782df2005023e25c808105be41b2000c7e90012023c18e848300fa020403d80010fc60bfc17790051f0a1a8c0bd817d0bd2273c461897f11b10006004808f063a120c03e808100f60c048028f851cae05ec0be81751f72405400087cf096a1f22000c07d00fe258c30986a10c860c040b385bf052e02840008097023a131420f80fe812f178c2ac85450d75023e4148819096a2052004c007012e029c00480b30f0900260038097014e00240478b188013025c004885100fa01ec03f82f10d46060c2f480a9115a15244bf82471c7222aa054c0070012214404b80a7096a01f403f82f10d4617a430985dd0b8e020403f888b0a921504054853f099e04742a98db921ae0e4a054c08100fe15242a085750ab1029e03e808100fe22d441487931016178c17886a30c261a7c2f486b111b215242a0832b0aea13142ac4097800e031c05384b50c06025a053c793101601f403f90970f75002627d80ab014e001c03d807f07ea002404b80b5112602a43ac843f07063dfc23a8838815305ec0be821b015102d603e807f096a16f43f9892f102902a603e807f0f26202c3dd888903c63b2c46140098156029c054821b001102a603d807f015212e47bc40a9819202a2055c007220502a6301882910160bfc3f140a7800e440c00380df0c6d025e03e808100fe206445a8b190f0a22b44b18549198e14fa004c5ad02f605f433d85fc800f030404b80bd016a01ec040807f1efa001c7c28a6504a5001e04080bd00f6025c0038f8d014e032a003c09700f6020405e80b509723e14053860f1e86031c22484411f123e2c0038475160d001e03d80810012001c05480ab09f6142c7ba82ab0e2607da060c0a7012e02f405a808100f601fc7be80c1044502f60538097017a18dc03d807f09723de403f807b0c6e183c7a090ad0eb2112406340bd814e374c066831f017a029c04b807d00f63d5c0658f4c819b029c6e540cb8c06031c45a84b1114d032603d807f05be3dda05dc0bb0f75031e40a889306021fca05fc7a30fd1025e17c854f056a025c28b849900fa020405f880b114e21e43ec86eb0c2603163d187ba817f0be42a782b5012e145c24c80bf0966210a05fc07d010201fc40c8897163230043748962812f))) (q (q (ReplayFast.packedGroup 6 0x9c2d880171c8a0e940164017802a16b401385b1002e390c1d5802d88ee393200bc00f0b5e16c434940158b5e16b42d88401004e0dcc721800d0595003e00785af0b620dcc0078017002a0ebc013401580120854719400f805a005c00a83bf07720e740968133042a00247198e351aee35541f48449001d005620080090b5a16c401d80151c7500ee10a8016806b16c472685ad002900b600b8009042a38b200bc5f30b5a16c400b8d15005a13345e3402d8b5a16c42008014802f005c67381a1005a0e741dc83bf1a1a342422483e90df61b24852824f0a62338a016c5b10b5a16bc1b98d09005300341a240179a0217cc2d685b1025a049468a8cef099a338c2638d51180210fc2108bc71a1a0ecc68440138a0230e2004c56d001216bc2d680f7002e00242d785ad1cd200a4006801303d600bc679402981b2269200bc029002e00242c485850db2271c1f88031002615b428781fb1862003401d40298012009c2d785b106e601bc01486871a1900a61d083a91a11005e0418017010e00a46678fc503160b6c00b80870052020c667800d005900ce04d837a8013037401e800d04f616bc2d68013080200240178033006a029a01ec013051900ee2fa82db005a0a142138334806b16bc00981eb0b5a00bc66a85b1006a12d46448a4b1896152c4ea40358b5a16c464b8a6918da011465e40338b5a25ac4ae84b5130100262d785ad002600bc0f58401220637641768a01005a0cbc16d80331bc6352c5ac8a891ada2294150806105ce002459b403381f633542d8811d0b5a16bc3a7846a805b16bc2d681eb0069009e01680271f3200ca01cc82523960a52019c02700660b7c0138747005900ce013802d1cbe2d6c5e2802d004e1f7c0198039016a28ac2d5803709f20472001c48300062b0c8be4039816a2a62019c03309c500de0488558805b00b45df4033800e009a016c0270a36001c5de4027801a2f0a00ac11109d5001e00a8ea1000e3d44170803b07ad00560038c31002900861478c11059e1f6a00aca0f009a15340288570800f00642a6804f002a001c2cb859109aa0fdc1eb82df21923d7418d80a100a5001e00c804f005a00542cb85912172009c00384af0aa21aec26a802104a211141df8a0f0119008600c804f002a164485c83d7026a075426a81fd02a21a6450784751eba0c6c0104027802a16443f04007802a165c0dc8027139e001c0ea8551088a089c04e40078aa206e401380150b2e16bc5d6807d1c3e164485c83d7026a09ec22584d50b3a00b402781d909da001c064808502861c7c25c8033039e056c8648533010200dc23286c108f60c5c54a403781660c5c3288a04804f00542cb85910b3e16742d785fb06ae11f2010c3d72172283c038847b098500560108551091600541288a0f0ae20fcc02a856880431544245801504a215c441f873705f217ec027802d03aa102c1df839b217207f401c85930b921c1c18e803d09e6120402d40158aa220fc0108015004e00dc86482f30e0e13cc2c983bf0e6e0f3401ec71f01d604e201bc019006e1f04857815c804f00540108019095e15440278021141e009c02b86ba804f432405f841c802b154400a841d0fc100562a8883f085e0e6c010840b0866026485c85c9009e0f2c5d680191eba442c172804f063a00645d88a5301120052010ca0f009e0c742798483139e01240218021007a009c272405b80b6092c261405b863a130c168844d096a01ec1048c23090a3b0a01ec551007a075411c40218172008438340438736010a024ca0f08ea0124021c83f0e6e013c18e8551003201ac029403389ae07542a881e50066089c222402d8032010a00ac019005a0054021ca0f008500b60278b6e802b001c149894103620054195861b0d62076486987410f7e2ff200ac301182d001e4fc801916320054003804f0aa22c8c016844b073642e44d085c903b202a402d855515e23d9c536405b896a2cd2016c0190d8a2c640278af1122e06c43ee8a0f062100562e7800d000f013c00c8b7b164231045198015000e30e401681d9011602ac05d402d86020a4c02d8c2b12fa186a00ac01900f1001e00a81d5003215442d784d51b0239b401685cb007a0d740ec800703a2143c1c783b50ace380c03380a30126168416280850799019e0088236800f15440ea801500ce172c26a8d810b5e0aec15f80a507fa26c406080c50eaa001a062c9830b460a6c10f802109c9030600a802d003239b40ec8d8106ba154426a803d0b9607542d780930145029603382bb1cda13540ec8d8106ba00f42e5802d003216bc012866901271e54081843b0181019e26a803d0b9600b47368d810032019c1c780250f22051403385cb09aa16bc008806508ee024c09e87950cd100560ea81fb018e079c02782e3001a075400c85510b5e0c7408986690022001c20d80151b0203140f280a507fa13cc1e6847d02b617ec3f3807d080a1052052c4d5009e0b8c06580a509e9032e171800b0512082c83140c58bae373c1b3870b079a11dc38f813a802b0c740898e41002a173414e80c481930b246e783cc818f013c171800d03aa39b45d981ff09ae03160058c39063a044c00a837909fe41c2060c7b710ea02b43b5408d84f602342908a95176e12d45e88a2316d60cb449e408d982212d40468a62817f006420584ae817b) (ReplayFast.packedGroup 6 0x941e580191eba153473683710e6e004c0f48739038a00a4808820b041a027c032802307f204842b68ea9008900ce019840f004e00cc207836b007900ce12a80330096013425a851b184d0136019851b1875012e019851b182100ce02683bf21ae16cc4b8842d000e012c12a84bd009e00cc5b78c1118f629144ac830503ea0a441b2404f854e2eac6608a61196625d40fa8291036205841744033854e12d45ce8a2b00da0f4c3c180fb0065013612a8007004e00fc6088cc1096a32b2025c23f0096001c28d8aa8809708fc5554033806610da01cc027007e2b72004c4a7001100ce25280088057128c00440218bca002200fc5c32179006e027805300ba0132005c04b141e1cdc010856d040200cc6088039217217642c9812f086a002c08e801a8017001c507801f0096002c0108553006610044e0803f174e2b740158cc08073036c01c40338096283c01082010ada036c0198039878a04d423f89c480670084019800b16de154c00f8a0f000e26e401c851b191500e6015851b157d00ce50785d90252012c10080330a0200e2019ca0f009603c401082010bb204a42b680328073112421f8fd28067117c10584da804f148401340218096283c01c8057003e034c85c85930e6e176409784350016012c0788a0f000e016c094831d0a360584010828f03e62dbc6458abf148a00cc1e9405b8bb204bc005804b01e2283c0038129019e050c18e851b02c20a3c5b78b330d822afa02bc0f101b60f1409a807707a209a2025c39b026a1d1a01cc0f10016283c39b8007007210040138473063a018c01f8ba715ba0c14660403f8a4e009a01ccc110036125408e846f00be176200dc00b003e283c39b80070072009c1e290c91cce164c0978435016e006c3a48c3b0bba156430884b51456277471f8ad48073002c00f8a0f0a4e006e0038ba715ba3304182803e8017283c39b80db12e20f1409a802700ee11fc3a3801b01e207fc0058775040e0e84816401f803a349c09a8970803b00741e285d9025201d42008a0f0a9e0e6c10083bb063a001c02b805b003e012c17c90b90b660a3c5b78039092e06c44a0403996de001c5158c7b1632320c0f0803880b700741e285d90252036c85c858f141e0ff418e808304be26b40be81ab0185015e00e83c50bb204a41dd8a0f0ada0e6c100831d000e0084025c14b0a36058200eca0f0e6e001c06d807708fe1dec00d801d0096123412d856d056e016c22d805680b7144418e813500b609a40a54057856e144418e8057004e018e19b83ab0629016e0138135063241aa02bc02704960e34168870102c1011e02480071459010e021800716e900fe56e89e1174e02bc52e403d8a360032017c6a7005d007e2a784f08027153c17a801f00260a1c2038068803f007c143854f008e310c88f80d703e1007e2008057003e002401f84b30079015e2a78405050e0bd40344055807a011425a803e801b0034619401f801a007a029c00d070901460068ef6809f00343b3404d801a3a3a024c00d146501160068c14808700345bd403f801a30aa01ec00d188100ee0068338806b003461e400181a209b4000403392b203f4623402f890e009a016ccc513ca2d3c5d584fd14c100a601385290a4230e426a8609004600942888029075215b42704029804e14a42908c390a22002c77483a50d3215b477680711299008e1b4822a802729cc12a8401009e00a4027840104aa0dcc00982eb0ef60c0a00fc1670e66153c00f4005800a0ab200fc0050561004e002837680030fb40004009802600245398c19184612d4606401585220c1430d400f8a4e10040134009801a003c00f8b99002a003c004800d173211cc1cd851b1729007e0098007001211cc00f8a4f0736146c528401f801211cc00f839b1839007e6118023003e146c4b040238a362cf200fc00904762a942de830105261b040fa83d302d20ba200bc35f004d00560038b92801300246118a2b096a2902004c0150012001c60d4009802a283c00a8c230bba16ac00b80230d12184486986950d6200242ac819f023a0a44858841f08de02f40fa801f07363262004c02321a61ac434486952112308c00b8547154a0a441828dd70cd642c4195832907da068413b80d10012146c2b04023820a2a9200fcc230bba16ac00f877d156611bc1cd851b1599005e0078b70802b30640068c23096a31da007c00f00270034610400f85ba0034610897108e63d44013800f000e149c527400f800e003c009801518e22b2c3ea8960802b3a840038c5080273a841708f51004e004c3a3851918a5004e0078c231ea2009c4b8844b06be0acc0f080ac801f3a8408e8f51004e28ac4af8ac9180201fc63740098baa1744047809700c60aba002c00f002a00242d780050b0a04d42f984cd0f2200342c485ad0b620eec28980131872146c0194009800a003c1e28009002e38ec1088df2802f354400b8005002a003c0948023080212fa00bc0050776003a009ce110b1216142d68e6b0a26004a002c00f001217d42f880170236001200bc1c7001d0016007877b001e00540978135004e00342f985f50b5a16c40c68017000a00b46d68d291be605bc1908d50805b00342d785ad005d00160048d4b1aaa08f40024017804e16b42d889cd007e358c22789d4802b003c00a8017078a00d200bc0150b5a)) (q (ReplayFast.packedGroup 5 0x2b8200ac01100160a4402c8149081a112c00e8c1080030064485897500520002009c013002200bc01a4013807e00ca008c0130a360042009c00f0032002c28d801b00260054554401b8a3630d200ac291060a006a005c047002a146c517400980420022002c0230015000e022803d008200fc0228025003a008c08e80b7007a0104001802b0aa6001401384b500610016002804314550016182803d0bba0a4401b85450ae209ec19486b30c8642c40f985110ea60012022c045002630ba022c013006a00ac0098a2f00770a4408281e10a4500ae009802b15ba00e60128ad3096a2afa015c0131556005601e8041007d004e00c80130aaa003c28d8ade8027004c2aa8a308027146c2aa8015060a02bc14885550aba157c2a981f5002a0c147e380130d2e190c0cb90d30d3e1acc441832903b609ec140800f102e1e1c1aa86e513390056007803a800300e4479829100020054441868b1ece3a1c0d681b3098a12dc344806104da023c3b886950baa383c7e38560805323cc0f08946800300543458f671d0e065c0308000802f005c61a400d805200aa004c0090019010e25a8a4480230044021402d802200b2001c011000500364d6800c80834324006403d8b8e003201dc011175100e60088924806b00445bb403380222dd2018c011173900be0d1800c8057322c2598c7a800f001c4a8402780222dba011c46f0019007e239800c800f2ff400f8007096a3002003c00d00222db400f8c010362006455c8a3f0522001c60181e105a2186a00fc0110032008c51f82d1001a2ae4013801f1f3231a2013c00d0d2e434c0828007180500967cc800c80472ff400684bb005611cc2664019941e0032008c00d05c20034003800d01623d4400c80250046004401782dd004e00e4608896f18c21f54656402f801a3d4401f4029896212ec6164025801a02c401282dd012a3d7419140259ea20032011c00d1ea20034003800d016228ac01f8a45096a298200cc74700190046750800c8017003485c85930016004400c400b801a42e42e48971000e07ac2e38201001630c40a8400b8016003200ec39b00190066201843516d2003400785fb0bee25c400e800d073600bc20c8031031d003e003800d80aa0064007800c803707d412e4013852216fc1744011802213e4019401186ba008c008801300360034028803500760102009c00d03c20122008c033004a0efc1b683b30e6e004419d807300260b8c07c401380260bdc8138306804b008c01f800c8047006401989bb1eba39b439b8025007a008c288856d005100f60198011038a439c14f835b063e260a014c4d503a20702012c0331376) (q (ReplayFast.packedGroup 2 0x3c0094001801e00fc0008019005a002c00d82910026000c0034001800a007400f8001001200fc0064005802230ec00c800b0026000c002801b0522001e7598f670406281a002c0190016004c01d80111555000601f8005000e004c00580190002006c42c80150d12005c84480031bad006e0088add0072) (ReplayFast.packedGroup 1 0x18001005e00440008401000e002c61d80190009001e000802f002230ec000802f002212d46084005801e32b401d8ad48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30348 : (runProg 6 (evenMask 217) (s30348,get4 s30348 0) p30348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h47 h52 h64 h76 h80 h84 h87 h90 h93 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30348 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4407 u93 93) u117 117),(R Z7353 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5338 u90 90) u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5710 u38 38) u102 102),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u47 Z3230 47),(R Z6412 u28 28),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4595 u107 107),Z7793,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1199 20),Z5431,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u47 Z2306 47),(R Z5800 u107 107),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3533,Z6715,Z3533,Z3533⟩⟩,⟨⟨(R u76 Z467 76),Z4953,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1557,(R Z5519 u93 93),Z1557,Z1557⟩,⟨(R u52 Z2623 52),(R Z5990 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3806,Z6833,Z3806,Z3806⟩⟩,⟨⟨Z696,(R Z5056 u127 127),Z696,Z696⟩,⟨Z1770,Z5612,Z1770,Z1770⟩,⟨(R u57 Z2947 57),Z6204,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4219 u107 107),Z6983,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4453 u117 117),(R Z7502 u28 28),(R u65 Z25 65)⟩,⟨Z1041,(R Z5361 u90 90),Z1041,Z1041⟩,⟨Z2151,(R (R Z5730 u38 38) u102 102),Z2151,Z2151⟩,⟨Z3341,Z6464,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z302 7),(R Z4633 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5453 u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),(R Z5828 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3593,(R Z6749 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4975 u93 93) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5540 u38 38) u93 93) u102 102),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6036,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3863,Z6870,Z3863,Z3863⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5231 u93 93) u117 117),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u52 Z1821 52),(R Z5634 u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2963 121),Z6260,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4270 u38 38) u90 90) u102 102),Z7064,(R (R (R Z4270 u38 38) u90 90) u102 102),(R (R (R Z4270 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4520 u38 38) u102 102) u107 107),(R Z7589 u28 28),(R u1 Z42 1)⟩,⟨(R Z1097 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u47 Z2196 47),(R (R (R Z5752 u38 38) u102 102) u127 127),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3413,(R Z6536 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z331 71),(R Z4690 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z5476 u107 107),Z1373,Z1373⟩,⟨Z2454,(R Z5856 u127 127),Z2454,Z2454⟩,⟨Z3641,Z6773,Z3641,Z3641⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5003 u38 38) u102 102) u107 107),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1666 1),(R (R Z5562 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2744,Z6086,Z2744,Z2744⟩,⟨(R (R Z3931 u38 38) u102 102),Z6905,(R (R Z3931 u38 38) u102 102),(R (R Z3931 u38 38) u102 102)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5263 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1857 104),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3032 57),(R Z6318 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4328 u38 38) u102 102),(R Z7173 u80 80),(R (R Z4328 u38 38) u102 102),(R (R Z4328 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4551 u38 38) u102 102) u127 127),Z7656,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R (R Z5407 u90 90) u127 127),Z1126,Z1126⟩,⟨(R Z2264 u12 12),Z5774,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3469,Z6602,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z389 1),(R Z4921 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1439 76),(R Z5498 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u52 Z2561 52),Z5956,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3725,Z6807,Z3725,Z3725⟩⟩,⟨⟨(R Z649 u93 93),Z5030,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1734 u38 38),Z5591,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2848 u56 56),Z6148,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4100,(R Z6937 u80 80),Z4100,Z4100⟩⟩,⟨⟨(R u20 Z879 20),Z5298,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1977,Z5685,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6364 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4366 u127 127),(R Z7293 u80 80),(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4418 u93 93) u127 127),(R Z7412 u80 80),(R u1 Z13 1)⟩,⟨(R u20 Z976 20),(R Z5342 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5715 u38 38) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3318,Z6422,Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4603 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),Z5435,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2320,(R Z5805 u107 107),Z2320,Z2320⟩,⟨Z3563,Z6720,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z479 76),Z4959,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1564,(R Z5526 u93 93),Z1564,Z1564⟩,⟨Z2657,Z5998,Z2657,Z2657⟩,⟨Z3823,(R Z6844 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z702 u80 80),(R Z5200 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1789,(R Z5619 u107 107),Z1789,Z1789⟩,⟨(R u121 Z2951 121),Z6218,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4231,Z7016,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4467 u127 127),(R Z7522 u28 28),(R u65 Z29 65)⟩,⟨Z1049,(R (R (R Z5365 u38 38) u90 90) u102 102),Z1049,Z1049⟩,⟨Z2161,(R (R (R Z5734 u38 38) u102 102) u117 117),Z2161,Z2161⟩,⟨Z3355,Z6480,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z308 7),(R Z4648 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1352,(R (R Z5458 u38 38) u102 102),Z1352,Z1352⟩,⟨(R u126 Z2386 126),(R (R Z5834 u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,Z6753,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z580 76),Z4983,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5545 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6046,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,⟨Z3873,Z6887,Z3873,Z3873⟩⟩,⟨⟨(R u71 Z748 71),Z5239,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1828 52),(R Z5639 u117 117),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6280,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4279 u90 90) u107 107),(R (R Z7072 u28 28) u80 80),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4528 u38 38) u102 102),(R Z7596 u28 28),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u47 Z2207 47),(R Z5756 u107 107),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3425,(R Z6546 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z336 7),Z4704,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,Z5481,Z1378,Z1378⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5868 u127 127),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3647,(R Z6782 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z609,(R (R Z5007 u38 38) u102 102),Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z5570 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2781 62),(R Z6112 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4064,Z6920,Z4064,Z4064⟩⟩,⟨⟨(R u65 Z845 65),(R Z5268 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5665,Z1871,Z1871⟩,⟨(R u121 Z3048 121),(R Z6326 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4335 u107 107),(R Z7195 u80 80),(R Z4335 u107 107),(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4560,(R Z7733 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5417 u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2281 76),(R Z5782 u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3500,Z6632,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z415 65),Z4931,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5504 u117 117),Z1461,Z1461⟩,⟨(R u52 Z2576 52),Z5964,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3739,Z6811,Z3739,Z3739⟩⟩,⟨⟨Z653,Z5036,Z653,Z653⟩,⟨Z1746,Z5596,Z1746,Z1746⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6174 u80 80),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4114,(R Z6942 u80 80),Z4114,Z4114⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5308 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5691,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6372,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7298 u80 80),(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4428 u38 38) u102 102),(R (R Z7424 u28 28) u80 80),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R (R Z5351 u90 90) u127 127),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u57 Z2095 57),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z6434,Z3322,Z3322⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4618 u107 107) u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1239 57),(R Z5439 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2346,(R (R Z5810 u107 107) u127 127),Z2346,Z2346⟩,⟨Z3569,Z6732,Z3569,Z3569⟩⟩,⟨⟨Z493,Z4964,Z493,Z493⟩,⟨Z1569,(R (R Z5531 u93 93) u127 127),Z1569,Z1569⟩,⟨(R Z2662 u116 116),Z6006,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3833,Z6850,Z3833,Z3833⟩⟩,⟨⟨(R u7 Z707 7),Z5216,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,Z5625,Z1797,Z1797⟩,⟨(R u121 Z2955 121),Z6238,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4250 u127 127),Z7054,(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4491,(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨Z1076,(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),Z1076,Z1076⟩,⟨Z2177,(R (R (R Z5739 u38 38) u102 102) u117 117),Z2177,Z2177⟩,⟨Z3375,Z6500,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z318 71),Z4667,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R Z5464 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2402 47),Z5841,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3615,Z6758,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z587 76),(R Z4990 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1643,(R (R Z5552 u93 93) u107 107),Z1643,Z1643⟩,⟨Z2729,Z6056,Z2729,Z2729⟩,⟨Z3877,(R Z6891 u28 28),Z3877,Z3877⟩⟩,⟨⟨Z774,Z5253,Z774,Z774⟩,⟨(R u52 Z1838 52),(R (R Z5649 u117 117) u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6298 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4296 u90 90),(R Z7076 u80 80),(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4535 u38 38) u102 102),Z7604,(R u65 Z66 65)⟩,⟨Z1113,(R Z5392 u90 90),Z1113,Z1113⟩,⟨Z2245,Z5762,Z2245,Z2245⟩,⟨Z3441,(R Z6568 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z342 7),(R Z4715 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,(R Z5487 u127 127),Z1387,Z1387⟩,⟨(R u57 Z2512 57),Z5890,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,Z6793,Z3665,Z3665⟩⟩,⟨⟨Z623,Z5015,Z623,Z623⟩,⟨(R u65 Z1698 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),Z6120,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4079 u38 38) u102 102),Z6925,(R (R Z4079 u38 38) u102 102),(R (R Z4079 u38 38) u102 102)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5278 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u38 38),(R Z5671 u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6346 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨Z4344,Z7220,Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4572,(R Z7740 u28 28),(R u20 Z160 20)⟩,⟨(R u7 Z1143 7),(R (R Z5422 u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2286 76),(R Z5790 u107 107),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3519,Z6652,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z424 65),(R Z4937 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2607 u116 116),(R Z5972 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3762,Z6818,Z3762,Z3762⟩⟩,⟨⟨(R Z676 u30 30),(R Z5043 u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1758,(R (R Z5600 u38 38) u102 102),Z1758,Z1758⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6182,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4120 u127 127),Z6962,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5697 u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3204 126),Z6380,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R (R Z4386 u93 93) u107 107),(R Z7303 u80 80),(R (R Z4386 u93 93) u107 107),(R (R Z4386 u93 93) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4443,Z7490,(R u65 Z21 65)⟩,⟨Z1025,(R Z5356 u90 90),Z1025,Z1025⟩,⟨(R u121 Z2126 121),(R (R Z5725 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3331,Z6452,Z3331,Z3331⟩⟩,⟨⟨Z294,Z4624,Z294,Z294⟩,⟨(R u121 Z1276 121),Z5447,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2354 62),Z5818,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3575,Z6740,Z3575,Z3575⟩⟩,⟨⟨Z519,(R Z4969 u93 93),Z519,Z519⟩,⟨Z1585,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1585,Z1585⟩,⟨(R u52 Z2669 52),Z6026,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3858,Z6859,Z3858,Z3858⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u107 107),Z5630,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2959 121),Z6248,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4256 u90 90),Z7059,(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4511 u127 127),Z7579,(R u1 Z38 1)⟩,⟨Z1083,(R Z5375 u90 90),Z1083,Z1083⟩,⟨Z2186,(R (R Z5745 u38 38) u102 102),Z2186,Z2186⟩,⟨Z3385,Z6512,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z324 71),(R Z4679 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1368,(R Z5472 u127 127),Z1368,Z1368⟩,⟨(R u47 Z2412 47),(R Z5848 u117 117),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3619,Z6767,Z3619,Z3619⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4997,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z5558 u93 93) u107 107) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2738,Z6068,Z2738,Z2738⟩,⟨Z3881,Z6895,Z3881,Z3881⟩⟩,⟨⟨Z782,(R (R (R Z5259 u38 38) u102 102) u107 107),Z782,Z782⟩,⟨(R u104 Z1849 104),(R (R Z5655 u38 38) u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z3021 57),(R Z6308 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4310 u90 90) u127 127),Z7139,(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4546 u38 38) u102 102),Z7622,(R u65 Z70 65)⟩,⟨Z1121,(R Z5397 u90 90),Z1121,Z1121⟩,⟨Z2253,Z5768,Z2253,Z2253⟩,⟨Z3451,Z6580,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4719 u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z5906,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z6797,Z3708,Z3708⟩⟩,⟨⟨Z632,(R Z5023 u107 107),Z632,Z632⟩,⟨(R u65 Z1704 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2839,(R Z6130 u28 28),Z2839,Z2839⟩,⟨(R Z4088 u107 107),(R Z6932 u80 80),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z864,Z5290,Z864,Z864⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5675 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6354,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨(R Z4354 u117 117),(R Z7251 u28 28),(R Z4354 u117 117),(R Z4354 u117 117)⟩⟩⟩,⟨⟨⟨Z194,(R Z4587 u127 127),Z7772,Z194⟩,⟨(R u7 Z1149 7),(R Z5426 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,(R (R Z5795 u107 107) u127 127),Z2295,Z2295⟩,⟨Z3525,Z6698,Z3525,Z3525⟩⟩,⟨⟨Z436,(R (R Z4948 u90 90) u117 117),Z436,Z436⟩,⟨(R u126 Z1546 126),(R Z5514 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2612 u116 116),Z5980,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3780,(R Z6829 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z685,Z5049,Z685,Z685⟩,⟨Z1762,(R (R (R Z5604 u38 38) u102 102) u117 117),Z1762,Z1762⟩,⟨(R u57 Z2940 57),Z6192,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4196,Z6973,Z4196,Z4196⟩⟩,⟨⟨Z958,(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),Z958,Z958⟩,⟨(R u71 Z2022 71),(R (R Z5704 u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),Z6402,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4394 u93 93),Z7323,(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4408 u93 93) u117 117),(R Z7356 u28 28),(R u1 Z5 1)⟩,⟨(R u20 Z971 20),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z2074 104),(R (R Z5711 u38 38) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u47 Z3231 47),Z6416,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4596 u107 107),Z7799,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5432 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u47 Z2308 47),(R (R Z5801 u107 107) u127 127),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3534,(R Z6716 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4955 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1558,(R (R Z5520 u93 93) u127 127),Z1558,Z1558⟩,⟨Z2632,(R Z5992 u28 28),Z2632,Z2632⟩,⟨Z3809,(R Z6839 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R Z699 u80 80),(R Z5193 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1773,(R Z5613 u117 117),Z1773,Z1773⟩,⟨(R u57 Z2948 57),Z6206,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4224,(R Z6997 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4455 u117 117),Z7503,(R u65 Z26 65)⟩,⟨Z1044,(R (R Z5362 u90 90) u127 127),Z1044,Z1044⟩,⟨Z2154,(R (R (R Z5731 u38 38) u102 102) u127 127),Z2154,Z2154⟩,⟨Z3351,Z6468,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z304 7),(R Z4636 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1312 u28 28),(R (R Z5454 u38 38) u102 102),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2377 126),Z5830,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3594,Z6750,Z3594,Z3594⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4978 u93 93) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2680 52),Z6040,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3864,Z6884,Z3864,Z3864⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z5233 u93 93),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R u121 Z2964 121),Z6264,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4271 u38 38) u90 90) u102 102),(R Z7068 u80 80),(R (R (R Z4271 u38 38) u90 90) u102 102),(R (R (R Z4271 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4523 u38 38) u102 102),(R Z7590 u28 28),(R u1 Z43 1)⟩,⟨(R Z1098 u30 30),(R (R Z5383 u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2198,(R Z5753 u107 107),Z2198,Z2198⟩,⟨Z3415,(R Z6538 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4691 u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1375,(R (R Z5477 u107 107) u117 117),Z1375,Z1375⟩,⟨(R u47 Z2455 47),(R Z5858 u117 117),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3642,Z6775,Z3642,Z3642⟩⟩,⟨⟨Z599,(R (R Z5004 u38 38) u102 102),Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z5564 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2745,Z6100,Z2745,Z2745⟩,⟨Z4055,Z6911,Z4055,Z4055⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,(R (R Z5661 u38 38) u102 102),Z1859,Z1859⟩,⟨(R u57 Z3033 57),(R Z6320 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4331,Z7175,Z4331,Z4331⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4552 u38 38) u102 102) u127 127),(R Z7688 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R Z5411 u90 90) u127 127),Z1127,Z1127⟩,⟨(R Z2267 u12 12),(R Z5775 u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3470,Z6608,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z392 1),(R Z4923 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5499 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u52 Z2563 52),Z5958,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3727,(R Z6808 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R Z650 u93 93),Z5031,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1735 u38 38),Z5592,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2849 u56 56),Z6154,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z4104,(R Z6938 u80 80),Z4104,Z4104⟩⟩,⟨⟨Z882,Z5301,Z882,Z882⟩,⟨(R u7 Z1990 7),(R Z5686 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6366,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4367 u127 127),(R Z7294 u80 80),(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4419 u93 93) u127 127),(R (R Z7413 u28 28) u80 80),(R u1 Z14 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5343 u90 90) u107 107),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2083,(R (R (R Z5716 u38 38) u102 102) u127 127),Z2083,Z2083⟩,⟨Z3319,Z6424,Z3319,Z3319⟩⟩,⟨⟨Z247,(R (R Z4607 u107 107) u117 117),Z247,Z247⟩,⟨(R u120 Z1228 120),Z5436,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2342 u111 111),(R (R Z5806 u107 107) u127 127),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3564,Z6722,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z481 76),Z4960,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1565,(R Z5527 u93 93),Z1565,Z1565⟩,⟨Z2658,Z6000,Z2658,Z2658⟩,⟨Z3824,(R Z6847 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z703,(R Z5201 u90 90),Z703,Z703⟩,⟨Z1790,(R Z5620 u107 107),Z1790,Z1790⟩,⟨(R u121 Z2952 121),Z6220,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4232,Z7023,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4470 u38 38) u102 102),(R Z7523 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z5366 u38 38) u90 90) u102 102),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2162,(R (R Z5736 u38 38) u102 102),Z2162,Z2162⟩,⟨Z3359,Z6492,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z309 7),Z4651,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1358,(R (R Z5459 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u126 Z2390 126),(R Z5837 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,Z6755,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z581 76),Z4984,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5547 u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u52 Z2687 52) u56 56),Z6048,(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩,⟨Z3874,Z6888,Z3874,Z3874⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5243 u117 117),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u52 Z1832 52),(R Z5642 u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6292,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4284 u90 90),(R Z7073 u80 80),(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4530 u38 38) u102 102),Z7598,(R u65 Z63 65)⟩,⟨Z1103,(R (R Z5388 u90 90) u107 107),Z1103,Z1103⟩,⟨Z2242,(R Z5759 u107 107),Z2242,Z2242⟩,⟨Z3427,(R Z6548 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z337 7),(R Z4706 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,Z5482,Z1379,Z1379⟩,⟨(R u104 Z2491 104),(R (R Z5871 u117 117) u127 127),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3651,(R Z6785 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z618,(R (R (R Z5008 u38 38) u102 102) u117 117),Z618,Z618⟩,⟨(R u65 Z1692 65),(R (R Z5571 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),Z6114,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z4067 u93 93),(R Z6922 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R u65 Z847 65),Z5270,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z5666,Z1885,Z1885⟩,⟨(R u121 Z3059 121),(R Z6328 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4336 u107 107),Z7203,(R Z4336 u107 107),(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R Z7734 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5419 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2282,(R (R Z5785 u117 117) u127 127),Z2282,Z2282⟩,⟨Z3501,Z6638,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z418 65),(R Z4933 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,(R (R Z5505 u117 117) u127 127),Z1464,Z1464⟩,⟨Z2585,Z5966,Z2585,Z2585⟩,⟨Z3741,Z6812,Z3741,Z3741⟩⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨Z1752,(R Z5597 u127 127),Z1752,Z1752⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6176 u80 80),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z4116,Z6947,Z4116,Z4116⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5309 u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z5692 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),Z6374,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7299 u80 80),(R (R (R Z4380 u38 38) u93 93) u102 102),(R (R (R Z4380 u38 38) u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4434 u107 107),(R Z7435 u80 80),(R u1 Z18 1)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u121 Z2115 121),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,Z6436,Z3323,Z3323⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4619 u107 107) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 Z1242 57),Z5441,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2347 u111 111),(R (R Z5812 u107 107) u117 117),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3570,(R Z6733 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R Z514 u12 12),(R Z4965 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1574,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1574,Z1574⟩,⟨(R Z2663 u116 116),Z6008,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3835,Z6855,Z3835,Z3835⟩⟩,⟨⟨(R u7 Z710 7),Z5217,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u107 107),Z5626,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2956 121),Z6240,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4251 u127 127),Z7055,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4500 u117 117),Z7569,(R u65 Z34 65)⟩,⟨Z1077,(R (R (R Z5371 u38 38) u90 90) u102 102),Z1077,Z1077⟩,⟨Z2180,(R (R Z5741 u38 38) u102 102),Z2180,Z2180⟩,⟨Z3376,Z6502,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z319 71),(R Z4670 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),Z5465,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2404 47),(R Z5842 u127 127),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3616,(R Z6764 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4991 u38 38) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1654 u128 128),(R (R Z5553 u93 93) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2731,Z6060,Z2731,Z2731⟩,⟨Z3878,Z6892,Z3878,Z3878⟩⟩,⟨⟨Z778,Z5256,Z778,Z778⟩,⟨(R u104 Z1845 104),(R Z5652 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3018,(R Z6300 u80 80),Z3018,Z3018⟩,⟨(R (R Z4300 u90 90) u117 117),(R Z7078 u80 80),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4536 u38 38) u102 102),Z7612,(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5393 u90 90) u117 117),Z1114,Z1114⟩,⟨Z2247,Z5763,Z2247,Z2247⟩,⟨Z3443,Z6572,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z361 71),(R Z4716 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z5488,Z1389,Z1389⟩,⟨(R u57 Z2518 57),(R Z5894 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,Z6794,Z3666,Z3666⟩⟩,⟨⟨Z625,Z5019,Z625,Z625⟩,⟨(R u65 Z1700 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z6124,Z2825,Z2825⟩,⟨(R (R Z4080 u38 38) u102 102),Z6926,(R (R Z4080 u38 38) u102 102),(R (R Z4080 u38 38) u102 102)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5280 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1895 u38 38),(R Z5672 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6348 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨Z4348,Z7223,Z4348,Z4348⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4576 u117 117),(R Z7741 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5423 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2287 76),(R Z5791 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3521,Z6658,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),(R Z5511 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2608 u116 116),Z5974,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3763,Z6820,Z3763,Z3763⟩⟩,⟨⟨(R Z677 u30 30),Z5045,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1759 u102 102),(R (R Z5601 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2933 57),Z6184,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4191 u90 90),Z6964,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z917,(R Z5321 u90 90),Z917,Z917⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5700,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3205 126),Z6386,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R (R Z4387 u93 93) u107 107),Z7308,(R (R Z4387 u93 93) u107 107),(R (R Z4387 u93 93) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4447,(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨Z1027,(R Z5357 u90 90),Z1027,Z1027⟩,⟨(R u121 Z2128 121),(R (R Z5726 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,(R Z6454 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z295 u102 102),Z4628,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 Z1277 121),Z5449,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2358 62),(R Z5819 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3579,Z6741,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z520 76),(R Z4971 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5536 u38 38) u93 93) u102 102),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6028,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3859,Z6863,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z719 7),(R Z5227 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),(R Z5631 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2960 121),Z6252,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4259 u90 90) u93 93),Z7060,(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4514 u38 38) u102 102),Z7581,(R u1 Z39 1)⟩,⟨Z1086,(R Z5376 u90 90),Z1086,Z1086⟩,⟨Z2187,(R (R (R Z5746 u38 38) u102 102) u127 127),Z2187,Z2187⟩,⟨Z3386,Z6518,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z326 71),(R Z4680 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R Z5473 u107 107),Z1369,Z1369⟩,⟨(R u47 Z2413 47),(R (R Z5849 u117 117) u127 127),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3620,Z6768,Z3620,Z3620⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5000,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5559 u93 93),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2740,Z6070,Z2740,Z2740⟩,⟨Z3882,Z6897,Z3882,Z3882⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5260 u38 38) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u104 Z1851 104),(R (R Z5656 u38 38) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z3022 57),(R (R Z6310 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4311 u90 90) u127 127),Z7145,(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4547 u38 38) u102 102),Z7634,(R u65 Z71 65)⟩,⟨Z1123,(R Z5401 u90 90),Z1123,Z1123⟩,⟨Z2254,Z5769,Z2254,Z2254⟩,⟨Z3454,Z6586,Z3454,Z3454⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4720 u117 117) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u76 Z1426 76),(R Z5493 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2547 121),Z5918,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,Z6799,Z3710,Z3710⟩⟩,⟨⟨Z638,(R (R Z5025 u107 107) u117 117),Z638,Z638⟩,⟨Z1706,(R (R Z5587 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2840,(R Z6132 u28 28),Z2840,Z2840⟩,⟨Z4092,(R Z6933 u80 80),Z4092,Z4092⟩⟩,⟨⟨(R u20 Z866 20),Z5292,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5678 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3124,Z6356,Z3124,Z3124⟩,⟨(R Z4355 u117 117),(R Z7253 u28 28),(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4590 u107 107),Z7778,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R Z5427 u93 93) u117 117),Z1182,Z1182⟩,⟨(R u47 Z2297 47),(R Z5796 u107 107),(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3527,Z6700,Z3527,Z3527⟩⟩,⟨⟨Z440,(R Z4950 u90 90),Z440,Z440⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5515 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2613,Z5982,Z2613,Z2613⟩,⟨Z3799,Z6830,Z3799,Z3799⟩⟩,⟨⟨Z686,(R Z5050 u127 127),Z686,Z686⟩,⟨(R Z1763 u102 102),(R (R Z5606 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2941 57),(R Z6194 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4211 u38 38) u102 102),Z6975,(R (R Z4211 u38 38) u102 102),(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5331 u90 90) u93 93) u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 Z2061 104),(R Z5707 u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3209 126),Z6404,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R Z4399 u93 93),Z7325,(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4415 u93 93),Z7364,(R u1 Z7 1)⟩,⟨(R u20 Z973 20),(R Z5340 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5712 u38 38) u102 102),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R Z3233 u64 64),Z6418,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4600 u107 107),Z7822,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5433,Z1222,Z1222⟩,⟨(R u47 Z2310 47),(R Z5802 u107 107),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3545,Z6718,Z3545,Z3545⟩⟩,⟨⟨Z473,Z4956,Z473,Z473⟩,⟨Z1560,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1560,Z1560⟩,⟨Z2652,Z5994,Z2652,Z2652⟩,⟨Z3821,(R Z6840 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R Z700 u80 80),(R Z5196 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1787,(R Z5616 u127 127),Z1787,Z1787⟩,⟨(R u121 Z2949 121),Z6208,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4227,Z7003,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4464,(R Z7512 u28 28),(R u65 Z27 65)⟩,⟨Z1046,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1046,Z1046⟩,⟨Z2157,(R (R Z5732 u38 38) u102 102),Z2157,Z2157⟩,⟨Z3352,Z6472,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z305 7),(R Z4646 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5456 u38 38) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),(R Z5831 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,Z6751,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4980 u38 38) u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1606,(R (R Z5542 u93 93) u107 107),Z1606,Z1606⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z6042 u80 80),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨Z3866,Z6885,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5236 u38 38) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u52 Z1826 52),(R Z5637 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6268,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z4272 u38 38) u90 90) u102 102),(R Z7069 u80 80),(R (R (R Z4272 u38 38) u90 90) u102 102),(R (R (R Z4272 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4524 u38 38) u102 102),(R Z7591 u28 28),(R u1 Z44 1)⟩,⟨(R Z1100 u30 30),(R (R Z5384 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u47 Z2200 47),(R Z5754 u107 107),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3422,(R Z6542 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z334,(R Z4692 u127 127),Z334,Z334⟩,⟨Z1376,(R Z5479 u107 107),Z1376,Z1376⟩,⟨(R u47 Z2458 47),(R (R Z5859 u117 117) u127 127),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3644,(R Z6780 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z605,(R (R Z5005 u38 38) u102 102),Z605,Z605⟩,⟨(R u1 Z1677 1),(R (R Z5565 u93 93) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2772,Z6104,Z2772,Z2772⟩,⟨(R Z4059 u90 90),Z6918,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5266 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1862 104),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z3034 57),(R Z6322 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4332,(R Z7178 u28 28),Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4554 u107 107),Z7714,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R (R Z5413 u90 90) u117 117),Z1128,Z1128⟩,⟨Z2279,Z5777,Z2279,Z2279⟩,⟨Z3471,Z6614,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z398 1),Z4929,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1458,Z5501,Z1458,Z1458⟩,⟨(R u52 Z2572 52),Z5960,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3729,Z6809,Z3729,Z3729⟩⟩,⟨⟨(R Z651 u93 93),(R Z5032 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1740,Z5593,Z1740,Z1740⟩,⟨(R Z2850 u56 56),Z6168,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4107 u117 117),(R Z6939 u80 80),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨Z897,(R Z5302 u127 127),Z897,Z897⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5687,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6368,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4368 u127 127),(R Z7295 u80 80),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4420 u93 93) u127 127),(R Z7414 u80 80),(R u1 Z15 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5347 u90 90),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u57 Z2086 57),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,Z6426,Z3320,Z3320⟩⟩,⟨⟨Z261,(R (R Z4608 u107 107) u117 117),Z261,Z261⟩,⟨(R (R Z1229 u84 84) u87 87),Z5437,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2344 u111 111),(R (R Z5807 u107 107) u117 117),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3566,Z6724,Z3566,Z3566⟩⟩,⟨⟨Z484,Z4961,Z484,Z484⟩,⟨Z1566,(R (R Z5528 u93 93) u117 117),Z1566,Z1566⟩,⟨(R Z2660 u116 116),Z6002,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3825,Z6848,Z3825,Z3825⟩⟩,⟨⟨(R Z704 u80 80),(R Z5206 u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1791,(R Z5623 u107 107),Z1791,Z1791⟩,⟨(R u121 Z2953 121),Z6232,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4236,Z7026,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4478 u107 107),(R Z7524 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5367 u38 38) u90 90) u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2164,(R (R (R Z5737 u38 38) u102 102) u127 127),Z2164,Z2164⟩,⟨Z3372,(R Z6494 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z315 7),(R Z4659 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1359,Z1359⟩,⟨(R u126 Z2393 126),Z5838,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,Z6756,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z582 76),Z4986,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5550 u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2722,Z6050,Z2722,Z2722⟩,⟨Z3875,Z6889,Z3875,Z3875⟩⟩,⟨⟨Z768,(R Z5246 u127 127),Z768,Z768⟩,⟨Z1833,(R Z5646 u127 127),Z1833,Z1833⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6294 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4291 u90 90),(R Z7074 u80 80),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4531 u38 38) u102 102),Z7599,(R u65 Z64 65)⟩,⟨Z1105,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1105,Z1105⟩,⟨Z2243,(R (R Z5760 u107 107) u127 127),Z2243,Z2243⟩,⟨Z3428,(R Z6554 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z339 7),(R Z4707 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1381,Z5483,Z1381,Z1381⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z5874,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3661,(R Z6786 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z620,(R (R Z5010 u38 38) u102 102),Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5575 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6116,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z4071,Z6923,Z4071,Z4071⟩⟩,⟨⟨(R u65 Z849 65),Z5275,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z5667,Z1888,Z1888⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6334 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨Z4340,(R Z7217 u28 28),Z4340,Z4340⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4567,(R Z7735 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2283 76),(R Z5788 u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3503,Z6640,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z421 65),Z4935,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),(R Z5508 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2596,Z5968,Z2596,Z2596⟩,⟨Z3754,Z6814,Z3754,Z3754⟩⟩,⟨⟨Z657,(R Z5041 u127 127),Z657,Z657⟩,⟨Z1753,(R (R Z5598 u38 38) u102 102),Z1753,Z1753⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6178,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z4118 u127 127),Z6960,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5312 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z5693,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 Z3198 126),Z6376,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4382 u93 93),(R Z7300 u80 80),(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4435 u107 107),(R Z7455 u80 80),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5353 u90 90),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u121 Z2117 121),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z6446,Z3326,Z3326⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4620 u107 107) u127 127),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u57 Z1245 57),(R (R Z5443 u38 38) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2348,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2348,Z2348⟩,⟨Z3572,Z6735,Z3572,Z3572⟩⟩,⟨⟨(R Z515 u12 12),(R Z4966 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1577,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z1577,Z1577⟩,⟨(R Z2664 u116 116),Z6014,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3840,Z6856,Z3840,Z3840⟩⟩,⟨⟨(R u7 Z713 7),Z5220,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,Z5627,Z1814,Z1814⟩,⟨(R u121 Z2957 121),Z6244,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4252 u127 127),Z7056,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4506,Z7572,(R u1 Z36 1)⟩,⟨Z1079,(R (R (R (R Z5372 u38 38) u90 90) u102 102) u127 127),Z1079,Z1079⟩,⟨Z2183,(R (R (R Z5742 u38 38) u102 102) u127 127),Z2183,Z2183⟩,⟨Z3382,Z6506,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z320 71),(R Z4671 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),Z5466,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u47 Z2407 47),Z5845,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3617,Z6765,Z3617,Z3617⟩⟩,⟨⟨(R u76 Z592 76),Z4994,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2732,(R Z6062 u28 28),Z2732,Z2732⟩,⟨Z3879,Z6893,Z3879,Z3879⟩⟩,⟨⟨(R Z779 u12 12),(R Z5257 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1846,(R (R Z5653 u38 38) u102 102),Z1846,Z1846⟩,⟨(R u57 Z3019 57),(R Z6302 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4307 u90 90),Z7096,(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4539 u38 38) u102 102) u117 117),Z7614,(R u65 Z68 65)⟩,⟨Z1116,(R Z5395 u90 90),Z1116,Z1116⟩,⟨Z2248,Z5766,Z2248,Z2248⟩,⟨Z3445,Z6576,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4717 u117 117) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z5489,Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z5899,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,Z6795,Z3668,Z3668⟩⟩,⟨⟨Z626,(R Z5021 u107 107),Z626,Z626⟩,⟨(R u65 Z1701 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,Z6126,Z2836,Z2836⟩,⟨Z4084,Z6928,Z4084,Z4084⟩⟩,⟨⟨(R u65 Z856 65),(R Z5283 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5673 u107 107),Z1897,Z1897⟩,⟨(R (R Z3119 u116 116) u128 128),Z6350,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨Z4352,(R Z7228 u28 28),Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4584,(R Z7753 u28 28),(R u76 Z182 76)⟩,⟨(R u7 Z1146 7),(R Z5424 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2288 76),(R (R Z5792 u107 107) u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3522,Z6660,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4943 u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R (R Z5512 u93 93) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2610 u116 116),Z5976,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3776,Z6822,Z3776,Z3776⟩⟩,⟨⟨Z683,(R Z5046 u127 127),Z683,Z683⟩,⟨(R Z1760 u102 102),(R (R Z5602 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2935 57),Z6188,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4192 u90 90),Z6965,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5323 u90 90) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2016 71),(R Z5701 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),Z6398,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4390 u93 93),Z7320,(R Z4390 u93 93),(R Z4390 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4448,Z7494,(R u65 Z23 65)⟩,⟨Z1032,(R Z5358 u90 90),Z1032,Z1032⟩,⟨(R Z2131 u107 107),(R (R Z5727 u38 38) u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3337,(R Z6456 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z296 u102 102),Z4630,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5450 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2360 62),Z5821,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3589,Z6744,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z522 76),(R Z4972 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z5537 u38 38) u93 93) u102 102),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2674 52),Z6030,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3860,Z6865,Z3860,Z3860⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5229 u93 93),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1818,Z5632,Z1818,Z1818⟩,⟨(R u121 Z2961 121),(R Z6254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4260 u90 90) u93 93),Z7061,(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4516 u38 38) u102 102),Z7584,(R u1 Z40 1)⟩,⟨Z1088,(R Z5380 u90 90),Z1088,Z1088⟩,⟨Z2188,(R (R (R Z5748 u38 38) u102 102) u117 117),Z2188,Z2188⟩,⟨Z3388,Z6520,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z327 71),Z4687,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R Z5474 u107 107),Z1370,Z1370⟩,⟨(R u47 Z2425 47),(R Z5852 u127 127),(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3632,Z6770,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z596 76),(R Z5001 u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,(R Z5560 u93 93),Z1659,Z1659⟩,⟨Z2741,Z6074,Z2741,Z2741⟩,⟨Z3883,Z6900,Z3883,Z3883⟩⟩,⟨⟨Z811,(R (R Z5261 u38 38) u102 102),Z811,Z811⟩,⟨Z1853,(R (R Z5657 u38 38) u102 102),Z1853,Z1853⟩,⟨(R u57 Z3029 57),(R (R Z6312 u28 28) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4312 u90 90) u127 127),Z7148,(R (R Z4312 u90 90) u127 127),(R (R Z4312 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4548 u38 38) u102 102),(R Z7643 u28 28),Z88⟩,⟨Z1124,(R Z5403 u90 90),Z1124,Z1124⟩,⟨Z2256,Z5772,Z2256,Z2256⟩,⟨Z3456,Z6588,Z3456,Z3456⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4730 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1427,Z5494,Z1427,Z1427⟩,⟨(R u121 Z2548 121),Z5930,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,Z6800,Z3713,Z3713⟩⟩,⟨⟨(R Z646 u93 93),(R Z5027 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,Z5588,Z1712,Z1712⟩,⟨Z2842,Z6136,Z2842,Z2842⟩,⟨Z4095,(R Z6934 u80 80),Z4095,Z4095⟩⟩,⟨⟨(R u20 Z875 20),Z5293,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5679 u107 107) u127 127),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6360,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4356 u117 117),Z7258,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4592 u107 107),Z7781,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1187 20),(R Z5429 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u47 Z2299 47),(R Z5797 u107 107),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3528,Z6713,Z3528,Z3528⟩⟩,⟨⟨Z459,(R (R Z4951 u90 90) u127 127),Z459,Z459⟩,⟨Z1553,(R Z5516 u93 93),Z1553,Z1553⟩,⟨(R u52 Z2619 52),Z5984,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3801,Z6831,Z3801,Z3801⟩⟩,⟨⟨Z687,(R Z5052 u117 117),Z687,Z687⟩,⟨(R Z1764 u102 102),(R Z5608 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2943 57),(R Z6196 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4212 u38 38) u102 102),Z6976,(R (R Z4212 u38 38) u102 102),(R (R Z4212 u38 38) u102 102)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5334 u90 90) u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6408,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨(R Z4400 u93 93),Z7326,(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4416 u93 93),(R Z7399 u80 80),(R u1 Z12 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3317,Z6420,Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5434 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2313,(R (R Z5803 u107 107) u117 117),Z2313,Z2313⟩,⟨Z3550,Z6719,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z477 76),Z4958,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1563,(R Z5524 u93 93),Z1563,Z1563⟩,⟨Z2655,Z5996,Z2655,Z2655⟩,⟨Z3822,(R Z6841 u28 28),Z3822,Z3822⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5197 u38 38) u90 90) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1788,(R Z5618 u107 107),Z1788,Z1788⟩,⟨(R u121 Z2950 121),Z6212,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4229,Z7009,Z4229,Z4229⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4466 u127 127),Z7515,(R u65 Z28 65)⟩,⟨Z1047,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z1047,Z1047⟩,⟨Z2159,(R (R Z5733 u38 38) u102 102),Z2159,Z2159⟩,⟨Z3353,Z6478,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z306 7),(R Z4647 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,(R (R Z5457 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u126 Z2384 126),(R Z5833 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3596,Z6752,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z576 76),Z4981,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1614,(R Z5544 u93 93),Z1614,Z1614⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6044 u80 80),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,⟨Z3868,(R Z6886 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z745 71),(R Z5238 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z5638,Z1827,Z1827⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6272,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7070 u80 80),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4526 u38 38) u102 102),(R Z7593 u28 28),(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),(R (R Z5385 u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u47 Z2206 47),(R Z5755 u107 107),(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3424,(R Z6544 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z335 7),(R Z4696 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1377,(R (R Z5480 u107 107) u127 127),Z1377,Z1377⟩,⟨(R u47 Z2461 47),(R (R Z5865 u117 117) u127 127),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3645,(R Z6781 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z606,(R (R Z5006 u38 38) u102 102),Z606,Z606⟩,⟨(R u1 Z1678 1),(R Z5566 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2777 62),Z6108,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4060 u90 90),Z6919,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u116 116),(R Z5663 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z3046 121),(R Z6324 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4334 u107 107),Z7179,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4555 u107 107),Z7719,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2280,(R Z5778 u127 127),Z2280,Z2280⟩,⟨Z3472,Z6628,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z405 1),Z4930,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1459,(R Z5502 u127 127),Z1459,Z1459⟩,⟨(R u52 Z2573 52),Z5962,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3733,Z6810,Z3733,Z3733⟩⟩,⟨⟨Z652,(R Z5035 u127 127),Z652,Z652⟩,⟨Z1741,(R Z5594 u117 117),Z1741,Z1741⟩,⟨(R u120 Z2857 120),Z6172,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4108 u117 117),(R Z6940 u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z909,Z5305,Z909,Z909⟩,⟨(R u7 Z1993 7),Z5688,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3191 62),Z6370,(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R Z4372 u93 93),(R (R Z7297 u28 28) u80 80),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4427 u38 38) u102 102),(R Z7416 u80 80),(R u1 Z16 1)⟩,⟨(R u20 Z982 20),(R (R Z5348 u90 90) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2089 57),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z6428,Z3321,Z3321⟩⟩,⟨⟨Z268,(R Z4614 u107 107),Z268,Z268⟩,⟨Z1235,Z5438,Z1235,Z1235⟩,⟨(R Z2345 u111 111),(R Z5809 u107 107),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3568,Z6725,Z3568,Z3568⟩⟩,⟨⟨(R Z491 u90 90),(R Z4962 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1568,(R Z5530 u93 93),Z1568,Z1568⟩,⟨(R Z2661 u116 116),Z6004,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3830,Z6849,Z3830,Z3830⟩⟩,⟨⟨Z705,(R (R Z5211 u38 38) u102 102),Z705,Z705⟩,⟨Z1794,(R (R Z5624 u107 107) u127 127),Z1794,Z1794⟩,⟨(R u121 Z2954 121),(R Z6236 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4240 u117 117),Z7037,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4484,(R Z7530 u28 28),(R u65 Z32 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5368 u38 38) u90 90) u102 102),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2173,(R (R Z5738 u38 38) u102 102),Z2173,Z2173⟩,⟨Z3373,(R Z6496 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z317 7),(R Z4660 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5463 u38 38) u102 102) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2396 u102 102),(R Z5839 u117 117),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3614,Z6757,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z586 76),(R Z4987 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1637,(R (R Z5551 u93 93) u107 107),Z1637,Z1637⟩,⟨Z2723,Z6052,Z2723,Z2723⟩,⟨Z3876,Z6890,Z3876,Z3876⟩⟩,⟨⟨Z773,(R (R Z5247 u38 38) u102 102),Z773,Z773⟩,⟨(R u52 Z1834 52),(R Z5648 u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6296 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4292 u90 90),(R Z7075 u80 80),(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4532 u38 38) u102 102),Z7601,(R u65 Z65 65)⟩,⟨Z1108,(R Z5391 u90 90),Z1108,Z1108⟩,⟨Z2244,Z5761,Z2244,Z2244⟩,⟨Z3430,(R Z6566 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z340 7),(R Z4708 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,(R Z5484 u117 117),Z1384,Z1384⟩,⟨Z2507,Z5886,Z2507,Z2507⟩,⟨Z3663,(R Z6787 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z621,(R (R (R Z5011 u38 38) u102 102) u127 127),Z621,Z621⟩,⟨(R u65 Z1695 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6118,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R Z4078 u38 38) u102 102),Z6924,(R (R Z4078 u38 38) u102 102),(R (R Z4078 u38 38) u102 102)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5277 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1893 u38 38),Z5670,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3071,(R Z6336 u80 80),Z3071,Z3071⟩,⟨Z4343,Z7218,Z4343,Z4343⟩⟩⟩,⟨⟨⟨Z141,Z4568,(R Z7737 u28 28),Z141⟩,⟨(R u7 Z1141 7),(R Z5421 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2284 76),(R Z5789 u107 107),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3517,Z6650,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z422 65),(R Z4936 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),(R Z5509 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2605,(R Z5970 u80 80),Z2605,Z2605⟩,⟨Z3756,Z6817,Z3756,Z3756⟩⟩,⟨⟨Z663,Z5042,Z663,Z663⟩,⟨Z1754,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1754,Z1754⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6180,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨(R Z4119 u127 127),(R Z6961 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5317 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5696,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3199 126),Z6378,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4384 u93 93),(R Z7301 u80 80),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4440,Z7489,(R u65 Z20 65)⟩,⟨Z1023,(R (R Z5354 u90 90) u107 107),Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R (R (R (R Z5724 u38 38) u102 102) u107 107) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,Z6448,Z3328,Z3328⟩⟩,⟨⟨Z287,Z4623,Z287,Z287⟩,⟨(R u57 Z1248 57),Z5444,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),(R (R Z5816 u107 107) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3574,Z6737,Z3574,Z3574⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1579,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1579,Z1579⟩,⟨Z2665,Z6016,Z2665,Z2665⟩,⟨Z3854,Z6857,Z3854,Z3854⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5222 u93 93),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R Z1815 u107 107),(R Z5628 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2958 121),Z6245,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4255 u90 90),(R Z7058 u28 28),(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4510 u127 127),(R Z7578 u28 28),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5373 u90 90) u107 107),Z1082,Z1082⟩,⟨Z2185,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2185,Z2185⟩,⟨Z3384,Z6508,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z322 71),(R Z4672 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1366 u28 28),(R Z5469 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u47 Z2409 47),(R Z5846 u127 127),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3618,Z6766,Z3618,Z3618⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4996,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5557 u93 93) u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2735,(R Z6064 u28 28),Z2735,Z2735⟩,⟨Z3880,Z6894,Z3880,Z3880⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5258 u38 38) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1848,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1848,Z1848⟩,⟨(R u57 Z3020 57),(R Z6304 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4308 u90 90),(R Z7097 u28 28),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4540 u38 38) u102 102) u117 117),Z7619,(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5396 u90 90) u127 127),Z1119,Z1119⟩,⟨Z2250,(R Z5767 u127 127),Z2250,Z2250⟩,⟨Z3446,Z6577,Z3446,Z3446⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4718 u117 117) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1391,(R Z5490 u117 117),Z1391,Z1391⟩,⟨(R u121 Z2541 121),Z5902,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z6796 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z629,(R Z5022 u107 107),Z629,Z629⟩,⟨(R u65 Z1703 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2838,Z6128,Z2838,Z2838⟩,⟨(R Z4086 u107 107),Z6931,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨Z859,(R Z5288 u117 117),Z859,Z859⟩,⟨(R Z1919 u102 102),(R Z5674 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3120 u128 128),Z6352,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4353 u117 117),Z7241,(R Z4353 u117 117),(R Z4353 u117 117)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4586 u127 127),Z7769,(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),(R Z5425 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2289 u107 107),(R Z5794 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3524,Z6672,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z431 65),(R Z4947 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R Z5513 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2611,Z5978,Z2611,Z2611⟩,⟨Z3778,Z6823,Z3778,Z3778⟩⟩,⟨⟨Z684,(R Z5047 u117 117),Z684,Z684⟩,⟨(R Z1761 u102 102),(R (R Z5603 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2938 57),Z6190,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4195,(R Z6972 u28 28),Z4195,Z4195⟩⟩,⟨⟨Z943,(R (R Z5328 u90 90) u93 93),Z943,Z943⟩,⟨(R u71 Z2019 71),(R Z5703 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3207 126),Z6400,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4392 u93 93),(R Z7322 u28 28),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4452,Z7501,(R u65 Z24 65)⟩,⟨Z1038,(R (R Z5359 u90 90) u117 117),Z1038,Z1038⟩,⟨Z2136,(R (R (R Z5728 u38 38) u102 102) u117 117),Z2136,Z2136⟩,⟨Z3339,Z6460,Z3339,Z3339⟩⟩,⟨⟨(R Z297 u102 102),Z4632,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5452,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),(R Z5824 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3591,Z6748,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z525 76),(R Z4973 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6032,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3861,Z6868,Z3861,Z3861⟩⟩,⟨⟨(R u7 Z722 7),(R Z5230 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,Z5633,Z1820,Z1820⟩,⟨(R u121 Z2962 121),(R Z6256 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4263 u90 90),Z7062,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4518 u38 38) u102 102) u107 107),(R Z7588 u28 28),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z5381 u90 90) u127 127),Z1095,Z1095⟩,⟨(R u47 Z2194 47),(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3390,Z6532,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z329 71),Z4688,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R Z5475 u107 107),Z1372,Z1372⟩,⟨(R u47 Z2427 47),Z5855,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3633,Z6772,Z3633,Z3633⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5002 u38 38) u102 102),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1663 1),(R Z5561 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2743,Z6080,Z2743,Z2743⟩,⟨Z3886,Z6901,Z3886,Z3886⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5262 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1855 104),(R (R Z5658 u38 38) u102 102),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z3031 57),(R Z6316 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4316 u93 93),Z7154,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4550 u38 38) u102 102) u127 127),(R Z7646 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R Z5406 u90 90),Z1125,Z1125⟩,⟨Z2259,(R Z5773 u127 127),Z2259,Z2259⟩,⟨Z3458,Z6600,Z3458,Z3458⟩⟩,⟨⟨Z387,(R Z4732 u127 127),Z387,Z387⟩,⟨(R u76 Z1430 76),(R Z5495 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2560,Z5954,Z2560,Z2560⟩,⟨Z3715,Z6806,Z3715,Z3715⟩⟩,⟨⟨Z647,Z5029,Z647,Z647⟩,⟨Z1726,(R Z5589 u107 107),Z1726,Z1726⟩,⟨Z2843,Z6138,Z2843,Z2843⟩,⟨Z4099,(R (R Z6936 u28 28) u80 80),Z4099,Z4099⟩⟩,⟨⟨(R u20 Z877 20),Z5296,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1923 u117 117),Z5680,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4364,Z7261,Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4594 u107 107),Z7783,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1193 20),(R (R Z5430 u93 93) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2304,(R (R Z5798 u107 107) u117 117),Z2304,Z2304⟩,⟨Z3531,Z6714,Z3531,Z3531⟩⟩,⟨⟨(R Z462 u12 12),(R Z4952 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1554,(R (R Z5517 u93 93) u117 117),Z1554,Z1554⟩,⟨(R u52 Z2620 52),Z5988,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3803,Z6832,Z3803,Z3803⟩⟩,⟨⟨Z695,(R (R Z5053 u117 117) u127 127),Z695,Z695⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R u57 Z2944 57),Z6200,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4215,Z6978,Z4215,Z4215⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5709 u38 38) u102 102),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3229,(R Z6410 u28 28),Z3229,Z3229⟩,⟨(R Z4404 u93 93),(R Z7333 u28 28),(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30348 ok30348)
