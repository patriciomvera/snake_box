import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959400) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1026915280154820652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 1103492968776024076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800631) (lf 7453151215494289850380) (lf 8523800631) (lf 8523800631))) (node (node (lf 684626317392527492) (lf 119856096428122) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819243183) (lf 900825485704495168) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 1103492969715548186) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 101165002522644) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 1116976278525345816) (lf 1543675923) (lf 1543675923)) (node (lf 21072527386) (lf 109959619362888) (lf 21072527386) (lf 21072527386)) (node (lf 6510288977) (lf 1103489672657010736) (lf 6510288977) (lf 6510288977)) (node (lf 3375425) (lf 792724799788285990) (lf 3375425) (lf 3375425))) (node (node (lf 1279072873453092876) (lf 7114227752) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907840311491) (lf 1035951068054077536) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355938164705535475786) (lf 828743704423596040) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3252619))) (node (node (node (lf 1335429) (lf 981884783653765174) (lf 1335429) (lf 1335429)) (node (lf 7181033515) (lf 7527172402059630149686) (lf 7181033515) (lf 7181033515)) (node (lf 14966972619) (lf 1103475377126588436) (lf 14966972619) (lf 14966972619)) (node (lf 893021) (lf 693631314334793740) (lf 893021) (lf 893021))) (node (node (lf 5167751181) (lf 1117018061242564708) (lf 5167751181) (lf 5167751181)) (node (lf 11215908654132681343016) (lf 8486484164185122619456) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12765570287405265141786) (lf 1130507971080994852) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 882802288551657494) (lf 3326231) (lf 3326231))) (node (node (lf 5704425477) (lf 1116976278525526040) (lf 5704425477) (lf 5704425477)) (node (lf 105565935550638) (lf 9150593979034708475980) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789603) (lf 16443179088) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 891806190613872682) (lf 3293515) (lf 3293515))) (node (node (lf 532511) (lf 1117018059967332392) (lf 532511) (lf 532511)) (node (lf 8486430125394151096454) (lf 1103463281693196296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 8191047997842755108872) (lf 15906676909) (lf 15906676909)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 109960223162440) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 1008906378532257846) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933443) (lf 1130534358286712852) (lf 5704933443) (lf 5704933443)) (node (lf 9445858999802391134396) (lf 101165002047508) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 81605370723245044590002182) (lf 1008889885857480728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2523156) (lf 1116998268758081600) (lf 2523156) (lf 2523156)) (node (lf 761947) (lf 134702523793446) (lf 761947) (lf 761947)) (node (lf 3457321) (lf 7453250302382673575962) (lf 3457321) (lf 3457321))) (node (node (lf 48929945346069) (lf 100061195714600) (lf 48929945346069) (lf 48929945346069)) (node (lf 9445602264933595545776) (lf 123152416637012) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208400242012121219142) (lf 1130534361105285182) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 891820484265033796) (lf 3490139) (lf 3490139))) (node (node (lf 12013854883) (lf 8412580083304722071596) (lf 12013854883) (lf 12013854883)) (node (lf 110514207752328) (lf 1130507969201946632) (lf 110514207752328) (lf 110514207752328)) (node (lf 2105583) (lf 792708307113869320) (lf 2105583) (lf 2105583)) (lf 981868290979348504))) (node (node (node (lf 1105927) (lf 112159515033676) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 1008906380545622070) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544182333624451366932) (lf 16442392598) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3219847) (lf 738671708118220820) (lf 3219847) (lf 3219847))) (node (node (lf 1187857) (lf 864774698452910104) (lf 1187857) (lf 1187857)) (node (lf 855785096552530086) (lf 8412697192288196706376) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12913153249393756454942) (lf 138001058709546) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473717) (lf 828759099465662500) (lf 3473717) (lf 3473717))) (node (node (lf 253979) (lf 109956800512040) (lf 253979) (lf 253979)) (node (lf 15235326147) (lf 9150593986731289870426) (lf 15235326147) (lf 15235326147)) (node (lf 16711999717) (lf 1130534361910591562) (lf 16711999717) (lf 16711999717)) (lf 3539301)) (node (node (lf 94569074278532) (lf 981879282807242796) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 134699569823756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 909801897425715208) (lf 2023635) (lf 2023635)) (lf 5637472263)))) (node (node (node (node (lf 548869) (lf 900814492534374444) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 1035922480751755308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 1103503963892465676) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 8781316788803793485836) (lf 2023655) (lf 2023655))) (node (node (lf 900803498022609030) (lf 1026943869403299936) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452267) (lf 8412634137495366893632) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 137999044771866) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 7453367392674450538516) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 8486484142194890063896) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 1026932871938080844) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 134701986218032) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567))) (node (node (lf 516127) (lf 1026940568519524392) (lf 516127) (lf 516127)) (node (lf 918844288368394372) (lf 1035953265735155812) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13355938164155175485482) (lf 666607517010395144) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3449251))) (node (node (node (lf 1597575) (lf 1116992772206690358) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 8486403093894271664182) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 138001058529300) (lf 16040845519) (lf 16040845519)) (node (lf 2056413) (lf 828753600296828940) (lf 2056413) (lf 2056413))) (node (node (lf 774698310208405636) (lf 1117019160485757030) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751783085) (lf 8412724209487914467392) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066955) (lf 1103492970386636836) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 12348751894) (lf 3522845) (lf 3522845))) (node (node (lf 10201768082) (lf 900814488306286632) (lf 10201768082) (lf 10201768082)) (node (lf 105015575691422) (lf 1026932873683042380) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603340847750594596) (lf 134705074077790) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3260753) (lf 104465953390654) (lf 3260753) (lf 3260753))) (node (node (lf 532497) (lf 136347495776296) (lf 532497) (lf 532497)) (node (lf 40136939708425) (lf 1103466580228128776) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 738665111048454152) (lf 61030076833871) (lf 61030076833871)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 1035937874518523976) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 1116992771199762486) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12470404363979179180050) (lf 137999849668630) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1720444884563640414) (lf 6125012668180596998164) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433745) (lf 774702704428941336) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 8043699260418551283784) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820749) (lf 1130511269750145062) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 891813891624452122) (lf 3260715) (lf 3260715))) (node (node (lf 1677893641) (lf 1035927976698888232) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620096901296) (lf 125351439925332) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007367) (lf 134703328460868) (lf 15504007367) (lf 15504007367)) (node (lf 3277151) (lf 999907975236354118) (lf 3277151) (lf 3277151))) (node (node (lf 8338730055520019054755) (lf 8265042159511796252716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 1103492968507588616) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753462198448) (lf 101164197216264) (lf 140753462198448) (lf 140753462198448)) (lf 1116976279532273688))) (node (node (node (lf 581639) (lf 123154362794068) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1026920779055136822) (lf 3288719403) (lf 3288719403)) (node (lf 16577716423) (lf 138004682096662) (lf 16577716423) (lf 16577716423)) (node (lf 3285391) (lf 7010510426915794632724) (lf 3285391) (lf 3285391))) (node (node (lf 5435957261) (lf 8412616101106624823320) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 981894678385999944) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321435) (lf 1130512369530224682) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 882806693040783396) (lf 3408183) (lf 3408183))) (node (node (lf 86871821664394) (lf 109958276907048) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161633475) (lf 1026940570264436826) (lf 14161633475) (lf 14161633475)) (node (lf 16711999689) (lf 138004682096720) (lf 16711999689) (lf 16711999689)) (lf 3457383)) (node (node (lf 125355869642884) (lf 94565114216492) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162635) (lf 1103472078054785036) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056371) (lf 1071931485487562760) (lf 2056371) (lf 2056371)) (lf 123154362794024)))) (node (node (node (node (lf 548875) (lf 1026915279751708679) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 7527136373262611120182) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 134700106694676) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 6125012663782550487052) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 352267) (lf 1117015861950873696) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1008911876090396736) (lf 1450033) (lf 1450033)) (node (lf 52233044189267) (lf 1130494776941264932) (lf 52233044189267) (lf 52233044189267)) (node (lf 3244303) (lf 909808493958610964) (lf 3244303) (lf 3244303))) (node (node (lf 945853788618653843) (lf 8486511163792654336024) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8523341879) (lf 112158642438220) (lf 8523341879) (lf 8523341879)) (node (lf 1859683) (lf 1130534360165761072) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 1071957877524906022) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 119855223881768) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878649892996) (lf 125352782151780) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315742765) (lf 792708304429301768) (lf 7315742765) (lf 7315742765)) (lf 3187075))) (node (node (node (lf 1335443) (lf 105558753935371) (lf 1335443) (lf 1335443)) (node (lf 95668988559498) (lf 8043699250522946633782) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750363153) (lf 1130511268542185492) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105565) (lf 882806691430170636) (lf 2105565) (lf 2105565))) (node (node (lf 918828891447050372) (lf 136348770959466) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460909) (lf 1008911878103760960) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029675162) (lf 134701180977188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195173) (lf 6272631660065350516762) (lf 3195173) (lf 3195173))) (node (node (lf 84022336846697872777953286) (lf 1008900880973791272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691421881) (lf 112158642618444) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789637) (lf 1130511271360757822) (lf 15369789637) (lf 15369789637)) (node (lf 3375445) (lf 909835988728627270) (lf 3375445) (lf 3375445))) (node (node (lf 10625756967207314849808) (lf 7527091331768779194412) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 48933703852101) (lf 1103473177297993736) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291535) (lf 7231871349203642138632) (lf 69826438291535) (lf 69826438291535)) (lf 83571943604235))) (node (node (node (lf 11074084997) (lf 1117002667811340360) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 8486484158687564480566) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 16845832214) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 7010456383720266088468) (lf 2105593) (lf 2105593))) (node (node (lf 1695883) (lf 7527091320773662916632) (lf 1695883) (lf 1695883)) (node (lf 1396180759832092710) (lf 981894675970031688) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 14832853197) (lf 134701315129382) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 7453376403172240179226) (lf 3457325) (lf 3457325))) (node (node (lf 101715094446217) (lf 105558753935400) (lf 101715094446217) (lf 101715094446217)) (node (lf 5570601027) (lf 1117019159478976596) (lf 5570601027) (lf 5570601027)) (node (lf 16577781959) (lf 138001997496390) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 3020234789) (lf 900814491930394668) (lf 3020234789) (lf 3020234789)) (node (lf 99740291233317385788735498) (lf 134699301928968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 203417570787410) (lf 855758701360300040) (lf 203417570787410) (lf 203417570787410)) (lf 94560953106443))) (node (node (node (lf 1122313) (lf 9329000532) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1116992771199942710) (lf 3154468903) (lf 3154468903)) (node (lf 16510501062) (lf 1130496975293464602) (lf 16510501062) (lf 16510501062)) (node (lf 3350935) (lf 747678907372978196) (lf 3350935) (lf 3350935))) (node (node (lf 401425) (lf 918817892505059352) (lf 401425) (lf 401425)) (node (lf 136902151184537) (lf 9150593976835685220424) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967070927) (lf 138000118448170) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 882795692824231972) (lf 3359035) (lf 3359035))) (node (node (lf 981871590588432522) (lf 1008918473160097832) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505183301) (lf 1117012562409242714) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040009) (lf 1130534363252768862) (lf 2040009) (lf 2040009)) (lf 3457387)) (node (node (lf 56628003282983) (lf 981879283881033772) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 1130496974353940492) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 6051198665889813790732) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 126452897726504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819990092513334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732491784) (lf 8412580088802280210486) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6375989319) (lf 1103472078591655956) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 7010456379322219577356) (lf 16712130745) (lf 16712130745))) (node (node (lf 1400971) (lf 1035953265466703879) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 1116998268757901376) (lf 35737416605737) (lf 35737416605737)) (node (lf 50033349713947) (lf 1130500274499485732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 891797393312530454) (lf 3162391) (lf 3162391))) (node (node (lf 204821) (lf 1026904285038542872) (lf 204821) (lf 204821)) (node (lf 96114251527134608588390430) (lf 9150566957436944203852) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 134703463465030) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 891803991053746214) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106405347334) (lf 1117019159881777254) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941733) (lf 74772696449032) (lf 1941733) (lf 1941733)) (lf 3416479))) (node (node (node (lf 1089541) (lf 1116998269764829248) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 918834386655871030) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 134700107169812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 693635708220522516) (lf 2007229) (lf 2007229))) (node (node (lf 253963) (lf 136348771008632) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 1026926276613275712) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 1130534359360454692) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 7305658335394219212826) (lf 3227943) (lf 3227943))) (node (node (lf 10256632915856606773254) (lf 1116987273641295912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197744817) (lf 1117012562409111636) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074083391570215076) (lf 138001460625470) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227993) (lf 882809985938522174) (lf 3227993) (lf 3227993))) (node (node (lf 2886000675) (lf 819749697295401004) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 1103478674856214536) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538181550126) (lf 8191102041038283653128) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 819738704393715736))) (node (node (node (lf 13221601413) (lf 112155823800327) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 8412724203990356328502) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 134703730999318) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105537) (lf 693635712381304852) (lf 2105537) (lf 2105537))) (node (node (lf 1433759) (lf 864774696976515096) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 109958277005384) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 1130525563401519142) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 7305658340891777351716) (lf 3309873) (lf 3309873))) (node (node (lf 101165338624136) (lf 1035933474257109032) (lf 101165338624136) (lf 101165338624136)) (node (lf 6644392003) (lf 136347898544212) (lf 6644392003) (lf 6644392003)) (node (lf 131407143297191) (lf 134703731048522) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)) (node (node (lf 6778298373) (lf 8412634126500250615852) (lf 6778298373) (lf 6778298373)) (node (lf 8043708269824413548682) (lf 1103512759717183496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 882780299124572168) (lf 2007251) (lf 2007251)) (lf 105562176487464))) (node (node (node (lf 79791760533807327459983364) (lf 8456405003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 8043681241621995257920) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 1103489671180615706) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 792714903646765076) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 1008889885857841176) (lf 11879456909) (lf 11879456909)) (node (lf 4228210715) (lf 9150611991234194735176) (lf 4228210715) (lf 4228210715)) (node (lf 6510338141) (lf 1103512761998884906) (lf 6510338141) (lf 6510338141)) (node (lf 3506491) (lf 828755801064947750) (lf 3506491) (lf 3506491))) (node (node (lf 1812111373) (lf 119852807913512) (lf 1812111373) (lf 1812111373)) (node (lf 97926090784102505085681668) (lf 1026943867457142880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930564976683) (lf 5682263782215928414216) (lf 59930564976683) (lf 59930564976683)) (lf 3342703)) (node (node (lf 88858040197222780681601030) (lf 8486511174787770613804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 1130507969470382092) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 828743704692031500) (lf 8523817079) (lf 8523817079)) (lf 9060565032))))) (node (node (node (node (node (lf 90117) (lf 8456044555) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 9150611975841031946284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097464460) (lf 1130514566540247052) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986798647) (lf 666609716033650700) (lf 7986798647) (lf 7986798647))) (node (node (lf 7379382255801213173892) (lf 1117012563684425818) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 9150485886046581620800) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 1130514567479771162) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 7305766418486741418004) (lf 3326217) (lf 3326217))) (node (node (lf 5570207763) (lf 83571340115992) (lf 5570207763) (lf 5570207763)) (node (lf 12953559213) (lf 1117002667207360584) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1130512369932877872) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 855785095410728998) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 136347495596072) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1117015860944126048) (lf 125907840344261) (lf 125907840344261)) (node (lf 13355938164705535475754) (lf 7010429355525432049672) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3375481))) (node (node (node (lf 1597573) (lf 1008906381418037302) (lf 1597573) (lf 1597573)) (node (lf 7181000739) (lf 900819986669961270) (lf 7181000739) (lf 7181000739)) (node (lf 16040714443) (lf 1130496974890811412) (lf 16040714443) (lf 16040714443)) (node (lf 25502253148) (lf 6125057699778824273932) (lf 25502253148) (lf 25502253148))) (node (node (lf 81000834017446539126980612) (lf 125352782102539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 981890278997311552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610379350219) (lf 1103489671851704356) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375389) (lf 891809487940616214) (lf 3375389) (lf 3375389))) (node (node (lf 696341) (lf 83571340296216) (lf 696341) (lf 696341)) (node (lf 105565935550622) (lf 1008918475173527628) (lf 105565935550622) (lf 105565935550622)) (node (lf 1035953273856082082) (lf 16845832272) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 882809992917844030) (lf 3178833) (lf 3178833))) (node (node (lf 794655) (lf 125352782102568) (lf 794655) (lf 794655)) (node (lf 1646665) (lf 1130484879457419272) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 828752500516749320) (lf 15906480301) (lf 15906480301)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 1008916276754251848) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 1026920777310175286) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5704933395) (lf 137999044263958) (lf 5704933395) (lf 5704933395)) (node (lf 69826975227999) (lf 855765297221779476) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1187979) (lf 1026904284635398168) (lf 1187979) (lf 1187979)) (node (lf 20669825044) (lf 105561572851776) (lf 20669825044) (lf 20669825044)) (node (lf 6510321749) (lf 138001058676774) (lf 6510321749) (lf 6510321749)) (node (lf 3162411) (lf 765696604417376282) (lf 3162411) (lf 3162411))) (node (node (lf 1677910025) (lf 981884780365135912) (lf 1677910025) (lf 1677910025)) (node (lf 1153027620231151800) (lf 1117015860944044116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13208400242012121219110) (lf 1103490773510832196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539291) (lf 107758045757508) (lf 3539291) (lf 3539291))) (node (node (lf 15235080355) (lf 8486367059599694495788) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1103489669972656136) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 855785093397463048) (lf 1958065) (lf 1958065)) (lf 1008889888475185176))) (node (node (node (lf 73735) (lf 1117004865827602439) (lf 73735) (lf 73735)) (node (lf 8707709974640019669132) (lf 8486529194683838267446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544200348022960848916) (lf 16845045782) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3227907) (lf 738671708655091732) (lf 3227907) (lf 3227907))) (node (node (lf 1140957193) (lf 9150449835259330035736) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974287311026) (lf 8486484168583169130568) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 105785658228184424664121374) (lf 1130507971483648042) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506485) (lf 7305703376888051138596) (lf 3506485) (lf 3506485))) (node (node (lf 221203) (lf 1008916274136809512) (lf 221203) (lf 221203)) (node (lf 13624729795) (lf 1008926171754922074) (lf 13624729795) (lf 13624729795)) (node (lf 15504023753) (lf 16442392656) (lf 15504023753) (lf 15504023753)) (lf 3359079)) (node (node (lf 125355869642914) (lf 1008900880974118956) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 137998104707084) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 8191264170624869285896) (lf 2023603) (lf 2023603)) (lf 9060384808)))) (node (node (node (node (lf 286727) (lf 94567328809004) (lf 286727) (lf 286727)) (node (lf 8486322024707295297670) (lf 1116987273641803820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 1130525561656688652) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 693631310174011404) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 1035951068658057312) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 918839884214009920) (lf 12819226791) (lf 12819226791)) (node (lf 12691792317210304249880) (lf 1130525562596212762) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326221) (lf 882786896194338836) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 981868288764755992) (lf 14161191059) (lf 14161191059)) (node (lf 8523358271) (lf 1035940071327039564) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 138000521101360) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178821) (lf 101166210482214) (lf 3178821) (lf 3178821))) (node (node (lf 778271) (lf 1035947767908483112) (lf 778271) (lf 778271)) (node (lf 8412634141899923931268) (lf 9150621013826612281444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 666607517547266056) (lf 1941613) (lf 1941613)) (lf 3473785))) (node (node (node (lf 1204363) (lf 1116992772475125814) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 900819988146356278) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1071978770998051014) (lf 1103486372243030036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056381) (lf 828755799320117260) (lf 2056381) (lf 2056381))) (node (node (lf 918813498284261508) (lf 1117019160754192486) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702701) (lf 8486511185782886891584) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 1130514568150859812) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 108857557303318) (lf 3178785) (lf 3178785))) (node (node (lf 83572884127876) (lf 918828887084204072) (lf 83572884127876) (lf 83572884127876)) (node (lf 1581121) (lf 9150621000632472748108) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 138003608961118) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293521) (lf 891820490707484740) (lf 3293521) (lf 3293521))) (node (node (lf 794641) (lf 8456585256) (lf 794641) (lf 794641)) (node (lf 48933703852103) (lf 1130488177992351752) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833839) (lf 738665111585325064) (lf 61030076833839) (lf 61030076833839)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 109958276907015) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 100064014532662) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 138000118136854) (lf 1794259) (lf 1794259)) (node (lf 1720444884563640382) (lf 6272586620770541846548) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695889) (lf 8043555118842196099096) (lf 1695889) (lf 1695889)) (node (lf 65425170161703) (lf 918844282260521032) (lf 65425170161703) (lf 65425170161703)) (node (lf 761941) (lf 1130512369261789222) (lf 761941) (lf 761941)) (node (lf 3309867) (lf 909828290133966874) (lf 3309867) (lf 3309867))) (node (node (lf 5972893717) (lf 100062672109608) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 1117018059967332436) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 1103512763743715396) (lf 15504007335) (lf 15504007335)) (lf 3318163)) (node (node (lf 1351717) (lf 8412616112101741101100) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1130514566271811592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 101164197281800) (lf 974947) (lf 974947)) (lf 83571944439832))) (node (node (node (lf 1122439) (lf 125353386082388) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 1035927976967716918) (lf 3288719399) (lf 3288719399)) (node (lf 135254830104774) (lf 1103472078994309146) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293443) (lf 7231871355800711905300) (lf 3293443) (lf 3293443))) (node (node (lf 139273) (lf 900803495471939608) (lf 139273) (lf 139273)) (node (lf 106115288719513) (lf 8412724213885960978504) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025195679) (lf 1103492970789290026) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424567) (lf 101166076264484) (lf 3424567) (lf 3424567))) (node (node (lf 981871590588432522) (lf 1117002666804314152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 1035947768177016922) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 134705073340504) (lf 2040037) (lf 2040037)) (lf 3359083)) (node (node (lf 1368103) (lf 1116987273641623596) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1130493675819008012) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 8781650052977196253192) (lf 1859795) (lf 1859795)) (lf 125353386082344)))) (node (node (node (node (lf 286739) (lf 1026915282100977708) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 864791189650931766) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 137998641578004) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 6272586616372495335436) (lf 25233924214) (lf 25233924214))) (node (node (lf 614411) (lf 1117015862219309152) (lf 614411) (lf 614411)) (node (lf 26941189365801) (lf 1026926274868314176) (lf 26941189365801) (lf 26941189365801)) (node (lf 52233044189211) (lf 1103475378200330276) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 909808494495481876) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 1008889886529028120) (lf 1220629) (lf 1220629)) (node (lf 8523341871) (lf 8412697194487219961932) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 134702926594110) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 7305793449980110340134) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 1026943867054456872) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1117018060370149476) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 101164196741128) (lf 7315693645) (lf 7315693645)) (lf 3219847))) (node (node (node (lf 1597587) (lf 1026926277217255488) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 8265060179407863906358) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1130512368053829652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105533) (lf 891813890684928012) (lf 2105533) (lf 2105533))) (node (node (lf 139271) (lf 8456585227) (lf 139271) (lf 139271)) (node (lf 11879686289) (lf 8486529200181396406336) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029609626) (lf 1103503965503078436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227941) (lf 6493992588950267789338) (lf 3227941) (lf 3227941))) (node (node (lf 10256524826167014998022) (lf 1026915279751708712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691421873) (lf 1008926169741606996) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789605) (lf 1130512370872401982) (lf 15369789605) (lf 15369789605)) (node (lf 3391829) (lf 108863999836230) (lf 3391829) (lf 3391829))) (node (node (lf 1335331) (lf 819749695819005996) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1130494775062216712) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 7305658325498614562824) (lf 69826438291503) (lf 69826438291503)) (lf 9060024331))) (node (node (node (lf 13221568645) (lf 1117002668079775816) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 981884781439172662) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972369429) (lf 138001460477974) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018081) (lf 7231817312605183361044) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302663) (lf 819738700702728216) (lf 1302663) (lf 1302663)) (node (lf 1396180759832092694) (lf 1008916274136907848) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 15101305037) (lf 137999850012710) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 891797393983979546) (lf 3522861) (lf 3522861))) (node (node (lf 101165338624136) (lf 981890277923356712) (lf 101165338624136) (lf 101165338624136)) (node (lf 5033746499) (lf 126452293746772) (lf 5033746499) (lf 5033746499)) (node (lf 16577781927) (lf 134703462678598) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 55528357437477) (lf 918828887621337132) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 137997836812296) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023669) (lf 855758701897170952) (lf 2023669) (lf 2023669)) (lf 94567328481320))) (node (node (node (lf 40134926016521) (lf 136348502523988) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243499) (lf 100064014712886) (lf 4228243499) (lf 4228243499)) (node (lf 16510599366) (lf 1130500273828397082) (lf 16510599366) (lf 16510599366)) (node (lf 3449251) (lf 747678907909849108) (lf 3449251) (lf 3449251))) (node (node (lf 663569) (lf 8486421091800106762264) (lf 663569) (lf 663569)) (node (lf 105565532897432) (lf 1008916276150272072) (lf 105565532897432) (lf 105565532897432)) (node (lf 14967070879) (lf 134701583630378) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 891802891542118436) (lf 3391803) (lf 3391803))) (node (node (lf 221205) (lf 1026932871938015272) (lf 221205) (lf 221205)) (node (lf 55531042054213) (lf 119855224012890) (lf 55531042054213) (lf 55531042054213)) (node (lf 136354878750920) (lf 5460866824533992112136) (lf 136354878750920) (lf 136354878750920)) (lf 3244399)) (node (node (lf 56628540153895) (lf 9150566939844758159404) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849541) (lf 1130500272888872972) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053)) (lf 126450682626059)))) (node (node (node (node (lf 1106053) (lf 918834388870463542) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 8486367065097252634678) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1130493676355878932) (lf 7449731143) (lf 7449731143)) (node (lf 17249018041) (lf 7231817308207136849932) (lf 17249018041) (lf 17249018041))) (node (node (lf 1663115) (lf 1035953267681312868) (lf 1663115) (lf 1663115)) (node (lf 26941055115281) (lf 105561572671552) (lf 26941055115281) (lf 26941055115281)) (node (lf 12765570287955625000986) (lf 134702523777060) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 792723697592205334) (lf 3227927) (lf 3227927))) (node (node (lf 5704458261) (lf 9150611964845915668504) (lf 5704458261) (lf 5704458261)) (node (lf 106115691372719) (lf 981896877409255500) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181459491) (lf 138001998348358) (lf 7181459491) (lf 7181459491)) (node (lf 3342663) (lf 891803991590617126) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 123153758814248) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 136347898544234) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941709) (lf 999873890375352328) (lf 1941709) (lf 1941709)) (lf 3441021))) (node (node (node (lf 872488965) (lf 105561572507659) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 9150503894947532996662) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644407632368042000) (lf 134700107235348) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941725) (lf 738671705165316116) (lf 1941725) (lf 1941725))) (node (node (lf 385055) (lf 774702701744554008) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 1035933474525855808) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 1130496976098770982) (lf 6510321755) (lf 6510321755)) (node (lf 3260711) (lf 6494019610548032061466) (lf 3260711) (lf 3260711))) (node (node (lf 1253401) (lf 94566456066088) (lf 1253401) (lf 1253401)) (node (lf 106115557171377) (lf 119855223881812) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 134702925807678) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 891817185193279550) (lf 3342681) (lf 3342681))) (node (node (lf 11208532131) (lf 9150404810258172526636) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 1130500272620437512) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 8781415865796572561416) (lf 16040911055) (lf 16040911055)) (lf 900803497418096664))) (node (node (node (lf 11074183301) (lf 112159514853452) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 8486511180285328752694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132995510293) (lf 138002265882646) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248821441) (lf 6125057704176870785044) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695903) (lf 8043645190834743672856) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 1117002666804412488) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701903) (lf 1130534359494672422) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375413) (lf 747687704002871332) (lf 3375413) (lf 3375413))) (node (node (lf 12349284488) (lf 105560230330408) (lf 12349284488) (lf 12349284488)) (node (lf 13356277955) (lf 8412724223781565628506) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 138002265931850) (lf 135805189808295) (lf 135805189808295)) (lf 3424613)) (node (node (lf 88255274378863047984037892) (lf 918828889097732140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927853687049044106) (lf 1130534357481406472) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 882780299661443080) (lf 2007219) (lf 2007219)) (lf 109955994943495))) (node (node (node (lf 79791760605864921497911300) (lf 9329164372) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 8265042170506912530496) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 1130511268944838682) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 792714904183635988) (lf 3211529) (lf 3211529))) (node (node (lf 11879456905) (lf 1026904284635758616) (lf 11879456905) (lf 11879456905)) (node (lf 21072691242) (lf 1026930674659786824) (lf 21072691242) (lf 21072691242)) (node (lf 53332690018385) (lf 1130534359763107882) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 8781415882289246978086) (lf 3522875) (lf 3522875))) (node (node (lf 6241345549) (lf 123151745450024) (lf 6241345549) (lf 6241345549)) (node (lf 97926681079912863791333380) (lf 9150612004428334268512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076801099) (lf 6051198663690790535176) (lf 61030076801099) (lf 61030076801099)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 1008900881645305900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 1103489670241091596) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495)) (lf 7113867275))))) (node (node (node (node (node (lf 155653) (lf 819749699509993516) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 1026915281496997932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 134699570298892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040055) (lf 666609716570521612) (lf 2040055) (lf 2040055))) (node (node (lf 900799099506311300) (lf 119855828156506) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 918839882737614912) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 137999044706330) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 855765298966937620) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 8265123213309972791320) (lf 1812127763) (lf 1812127763)) (node (lf 12886450348) (lf 981896874993287244) (lf 12886450348) (lf 12886450348)) (node (lf 140752589668572) (lf 1103492971191943216) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440961) (lf 882806693175001126) (lf 3440961) (lf 3440961))) (node (node (lf 253979) (lf 8456405032) (lf 253979) (lf 253979)) (node (lf 125907840311429) (lf 123153758896224) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355938164705535279146) (lf 7231790284410349322248) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408249))) (node (node (node (lf 1204359) (lf 1035927978913873974) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 8265042165009354391606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1103478675661520916) (lf 14966972615) (lf 14966972615)) (node (lf 2105595) (lf 6272631652368769122316) (lf 2105595) (lf 2105595))) (node (node (lf 112711552868493) (lf 126453166194790) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 9150566950839874437184) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610379350171) (lf 1103490771363348516) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 96762392346646) (lf 3440925) (lf 3440925))) (node (node (lf 83572884127876) (lf 819749693805658152) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565935485086) (lf 1026932872340865100) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876069) (lf 16443179096) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 909831590682116158) (lf 3211601) (lf 3211601))) (node (node (lf 532505) (lf 126450951569448) (lf 532505) (lf 532505)) (node (lf 44535120453701) (lf 134699301388296) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 7231862342004387381256) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 1026930675263766600) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 1035927976699134006) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586627) (lf 134701180551190) (lf 6107586627) (lf 6107586627)) (node (lf 69826975227967) (lf 81369766215700) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1187975) (lf 83569997578264) (lf 1187975) (lf 1187975)) (node (lf 20669825044) (lf 1116998269160849472) (lf 20669825044) (lf 20669825044)) (node (lf 6510321741) (lf 1130507971215212582) (lf 6510321741) (lf 6510321741)) (node (lf 3195179) (lf 8191120065332397817882) (lf 3195179) (lf 3195179))) (node (node (lf 5972893719) (lf 1008906378532012072) (lf 5972893719) (lf 5972893719)) (node (lf 1153027620231151792) (lf 123153758814292) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13208400238163494748198) (lf 1103492972534120516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162463) (lf 8781560015069509140550) (lf 3162463) (lf 3162463))) (node (node (lf 12013887651) (lf 7527172396562072010796) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 1103490769484300296) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941681) (lf 882806691161735176) (lf 1941681) (lf 1941681)) (lf 1035911486239457304))) (node (node (node (lf 188423) (lf 1117004867103031372) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 1026920777712959542) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544200349672429617172) (lf 138003608223766) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3252619) (lf 6494001592850987663380) (lf 3252619) (lf 3252619))) (node (node (lf 139277) (lf 900803493995544600) (lf 139277) (lf 139277)) (node (lf 1107986675685277862) (lf 981894677043822664) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12913288357932668928030) (lf 1103489672254357546) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522869) (lf 792723700276658212) (lf 3522869) (lf 3522869))) (node (node (lf 745499) (lf 1026930672914726952) (lf 745499) (lf 745499)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 138003608223824) (lf 2040039) (lf 2040039)) (lf 3408231)) (node (node (lf 1026915284114751620) (lf 1026915279752036396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1103466580496564236) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056419) (lf 74772696924168) (lf 2056419) (lf 2056419)) (lf 5637472267)))) (node (node (node (node (lf 155659) (lf 981879286095626284) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 94566456573996) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 1103512759985618956) (lf 5436465223) (lf 5436465223)) (node (lf 2023607) (lf 792710503452557324) (lf 2023607) (lf 2023607))) (node (node (lf 106507) (lf 123152416636939) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 9150503900445091135552) (lf 16040452263) (lf 16040452263)) (node (lf 12691900407449987383320) (lf 1130534358689366042) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162383) (lf 882786896731209748) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 9150566928849641881624) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 112157300260940) (lf 69823350956087) (lf 69823350956087)) (node (lf 17181712606) (lf 134701986283568) (lf 17181712606) (lf 17181712606)) (node (lf 3195205) (lf 101166210547750) (lf 3195205) (lf 3195205))) (node (node (lf 2080595991) (lf 119853881704488) (lf 2080595991) (lf 2080595991)) (node (lf 1026930679425286276) (lf 1035953267077333092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742821) (lf 738665108095549448) (lf 7315742821) (lf 7315742821)) (lf 3506553))) (node (node (node (lf 1335435) (lf 900825487650652224) (lf 1335435) (lf 1335435)) (node (lf 95669055742090) (lf 9150485880549023481910) (lf 95669055742090) (lf 95669055742090)) (node (lf 53331750412361) (lf 1130507970007253012) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105589) (lf 765688908372852748) (lf 2105589) (lf 2105589))) (node (node (lf 7527046280383705464964) (lf 126452897923174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 1008911876761583680) (lf 12953460911) (lf 12953460911)) (node (lf 122610245001371) (lf 134701180911652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 5906235414) (lf 3244321) (lf 3244321))) (node (node (lf 10000416900) (lf 94563637493800) (lf 10000416900) (lf 10000416900)) (node (lf 4362592305) (lf 1035940072937799756) (lf 4362592305) (lf 4362592305)) (node (lf 13134568224772871192612) (lf 134706147819630) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342673) (lf 909834889216999492) (lf 3342673) (lf 3342673))) (node (node (lf 794689) (lf 136347898544168) (lf 794689) (lf 794689)) (node (lf 44535120453641) (lf 1103472077786349576) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324303) (lf 828753600028393480) (lf 69826438324303) (lf 69826438324303)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 109960223342664) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 8265123229802647207990) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728707) (lf 134701985955862) (lf 1728707) (lf 1728707)) (node (lf 1720444884563509310) (lf 6493947549655459119124) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302667) (lf 8412490000317058220056) (lf 1302667) (lf 1302667)) (node (lf 65425170161687) (lf 9150503904843137646664) (lf 65425170161687) (lf 65425170161687)) (node (lf 761933) (lf 1103492970520854566) (lf 761933) (lf 761933)) (node (lf 3326251) (lf 101165405175834) (lf 3326251) (lf 3326251))) (node (node (lf 48929945329673) (lf 1116992771199516712) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 125352782102612) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 1130514570432561222) (lf 16040911047) (lf 16040911047)) (lf 3342687)) (node (node (lf 2751766563) (lf 900814490588217388) (lf 2751766563) (lf 2751766563)) (node (lf 99740291179273090748661770) (lf 134699301863432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 7231979435594699227144) (lf 974931) (lf 974931)) (lf 83572212875288))) (node (node (node (lf 1368199) (lf 126452897726548) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 9150620988537844842550) (lf 4228259887) (lf 4228259887)) (node (lf 14899888326) (lf 1130493676758532122) (lf 14899888326) (lf 14899888326)) (node (lf 3318163) (lf 7305658332095684329492) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 9150485864056349065240) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 8486511190180933402696) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321423) (lf 1130514568553513002) (lf 15101321423) (lf 15101321423)) (node (lf 3473719) (lf 7305793448880598712356) (lf 3473719) (lf 3473719))) (node (node (lf 119857371897994) (lf 109959619084328) (lf 119857371897994) (lf 119857371897994)) (node (lf 1613893) (lf 9150621008329054142554) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 138003608223832) (lf 1876169) (lf 1876169)) (lf 3391851)) (node (node (lf 30239321546787) (lf 94566456393772) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 1103473177566429196) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 666609712141336588) (lf 1859763) (lf 1859763)) (lf 125353654517800)))) (node (node (node (node (lf 548883) (lf 1116987274916986924) (lf 548883) (lf 548883)) (node (lf 1333091880732508196) (lf 8043645207327418089526) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989323) (lf 1103466581033435156) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 6493947545257412608012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1155211) (lf 123154363039840) (lf 1155211) (lf 1155211)) (node (lf 35737416622125) (lf 1035933474257272896) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133398212635) (lf 1130496975964553252) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 738675003700232214) (lf 3293455) (lf 3293455))) (node (node (lf 172051) (lf 9150593950447406153752) (lf 172051) (lf 172051)) (node (lf 69823216672815) (lf 8486484170782192386124) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181475939) (lf 138001461477438) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 882796791798988838) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 1035951066443415592) (lf 6375596055) (lf 6375596055)) (node (lf 12027628456416746422278) (lf 1117019159479009382) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315693613) (lf 891787497707847688) (lf 7315693613) (lf 7315693613)) (lf 3375485))) (node (node (node (lf 1597603) (lf 1035933476472012864) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 8412634131997808754742) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 1103492969312894996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007277) (lf 909828289194442764) (lf 2007277) (lf 2007277))) (node (node (lf 253969) (lf 9329164394) (lf 253969) (lf 253969)) (node (lf 12953460881) (lf 1026926275271098432) (lf 12953460881) (lf 12953460881)) (node (lf 9224362949183415074970) (lf 1130525563267301412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 6272640667264605274138) (lf 3162407) (lf 3162407))) (node (node (lf 10256632912558071889926) (lf 1035922479140667432) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691389105) (lf 1026940568519524436) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 1103492972131467326) (lf 15906676933) (lf 15906676933)) (node (lf 3490133) (lf 111063023091786) (lf 3490133) (lf 3490133))) (node (node (lf 2617548835) (lf 8043600165833586163756) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 1103475376321282056) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 747672310303211528) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064886702087))) (node (node (node (lf 10000375941) (lf 109960223506504) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 9150566945342316298294) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995625029) (lf 134703328296982) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018049) (lf 7305604288900155785236) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433735) (lf 8043600154838469885976) (lf 1433735) (lf 1433735)) (node (lf 1396180759362191382) (lf 1026930672914825288) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 123160135155916) (lf 134701315194918) (lf 123160135155916) (lf 123160135155916)) (node (lf 3178801) (lf 6494001601647080685604) (lf 3178801) (lf 3178801))) (node (node (lf 10268868744) (lf 1008911876090232872) (lf 10268868744) (lf 10268868744)) (node (lf 5570617411) (lf 136347495776340) (lf 5570617411) (lf 5570617411)) (node (lf 15503777959) (lf 1130525565549002822) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 6778331173) (lf 8043699245025388494892) (lf 6778331173) (lf 6778331173)) (node (lf 120410416455883) (lf 1103503963624030216) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056437) (lf 8191210127429340741640) (lf 2056437) (lf 2056437)) (lf 100064618266664))) (node (node (node (lf 40134926082057) (lf 136347495596043) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449468971) (lf 1116992771602710582) (lf 7449468971) (lf 7449468971)) (node (lf 135254830104774) (lf 138001058578458) (lf 135254830104774) (lf 135254830104774)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 9150503878454858579992) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 8486529204579442917448) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 138000118513706) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 891802892078989348) (lf 3440955) (lf 3440955))) (node (node (lf 221197) (lf 1117004865827602472) (lf 221197) (lf 221197)) (node (lf 55530236715013) (lf 1117012562812010586) (lf 55530236715013) (lf 55530236715013)) (node (lf 61030211084363) (lf 5682227753418909384712) (lf 61030211084363) (lf 61030211084363)) (lf 3285391)) (node (node (lf 56628540137507) (lf 981879285223211052) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713566560397) (lf 134702523580428) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269)) (lf 126453166161960)))) (node (node (node (node (lf 1138821) (lf 100064618512438) (lf 1138821) (lf 1138821)) (node (lf 3020251171) (lf 864791191127326774) (lf 3020251171) (lf 3020251171)) (node (lf 7449862223) (lf 1103473178103300116) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 7305604284502109274124) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1155085) (lf 125351439925259) (lf 1155085) (lf 1155085)) (node (lf 35737416572945) (lf 8265123235300205346880) (lf 35737416572945) (lf 35737416572945)) (node (lf 12765570287955624935450) (lf 138001058660388) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 101166210138134) (lf 3277079) (lf 3277079))) (node (node (lf 5704458261) (lf 1026904286380720152) (lf 5704458261) (lf 5704458261)) (node (lf 106115691372703) (lf 8412724216084984234060) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 134703731900490) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 91265371340838) (lf 3162443) (lf 3162443))) (node (node (lf 14966841503) (lf 1035953265466703912) (lf 14966841503) (lf 14966841503)) (node (lf 13893181639) (lf 1103458883646619656) (lf 13893181639) (lf 13893181639)) (node (lf 1941677) (lf 7305604282303086018568) (lf 1941677) (lf 1941677)) (lf 3473789))) (node (node (node (lf 1409359877) (lf 918844280247222279) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 918834387998048310) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 137998642118676) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 747678904554274836) (lf 1941693) (lf 1941693))) (node (node (lf 647199) (lf 900803493189976088) (lf 647199) (lf 647199)) (node (lf 100067571941522) (lf 9150620994035402981440) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869909) (lf 1103478676869480486) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 828755800259641370) (lf 3309863) (lf 3309863))) (node (node (lf 1677910037) (lf 864791188308672552) (lf 1677910037) (lf 1677910037)) (node (lf 141300197695665) (lf 1026943867054456916) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365607) (lf 138001460691006) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359067) (lf 891817185730150462) (lf 3359067) (lf 3359067))) (node (node (lf 11476967587) (lf 7379562415175108132908) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 134702523547656) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 828759097586614280) (lf 16040911023) (lf 16040911023)) (lf 83571944095768))) (node (node (node (lf 13221666949) (lf 981896878281670732) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1008906379203444790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544200349672429731908) (lf 16442327062) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3187075) (lf 6272631656766815633428) (lf 3187075) (lf 3187075))) (node (node (lf 1695919) (lf 8412580072309605793816) (lf 1695919) (lf 1695919)) (node (lf 135802505339063) (lf 109959619182664) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451407) (lf 1130500274902138922) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391797) (lf 765702102512386084) (lf 3391797) (lf 3391797))) (node (node (lf 101165338624136) (lf 1116998268757737512) (lf 101165338624136) (lf 101165338624136)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 134703731114058) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 125905692565667) (lf 9150503889449974857772) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300426) (lf 1103463281961631756) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056439) (lf 891787498379329544) (lf 2056439) (lf 2056439)) (lf 109960223064104))) (node (node (node (lf 79791760605869320014209030) (lf 1008926172627337306) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879702699) (lf 8412616123096857378880) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 1103490770692259866) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 882806691967041556) (lf 3227913) (lf 3227913))) (node (node (lf 96766755176584) (lf 1035911484024717336) (lf 96766755176584) (lf 96766755176584)) (node (lf 21072691226) (lf 1035937873914544200) (lf 21072691226) (lf 21072691226)) (node (lf 6510338137) (lf 138001058758704) (lf 6510338137) (lf 6510338137)) (node (lf 3244351) (lf 828759099599880230) (lf 3244351) (lf 3244351))) (node (node (lf 172045) (lf 125351037141032) (lf 172045) (lf 172045)) (node (lf 112713432342723) (lf 1026943868799320160) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076801067) (lf 6124985639985762959368) (lf 61030076801067) (lf 61030076801067)) (lf 3359091)) (node (node (lf 88859811120682653817520134) (lf 9150593961442522431532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 1103490769752735756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147447) (lf 7231790286609372577804) (lf 8121147447) (lf 8121147447)) (lf 9329000488))))) (node (node (node (node (node (lf 286725) (lf 900814488306286599) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 9150620983040286703660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097415308) (lf 134699570364428) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712130743) (lf 8191020978444014092300) (lf 16712130743) (lf 16712130743))) (node (node (lf 900803497552822404) (lf 119856096591962) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226795) (lf 8265060184905422045248) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 134700509888538) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 8412697165899917639704) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1008918473160163404) (lf 1564735) (lf 1564735)) (node (lf 15101313244) (lf 1130514568956166192) (lf 15101313244) (lf 15101313244)) (node (lf 3522881) (lf 891813892429758502) (lf 3522881) (lf 3522881))) (node (node (lf 253975) (lf 1008926169741606952) (lf 253975) (lf 253975)) (node (lf 1026932878649893058) (lf 1117015861346893920) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13355929156955920744490) (lf 7305577260705321746440) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3424633))) (node (node (node (lf 1335431) (lf 100064887128118) (lf 1335431) (lf 1335431)) (node (lf 96218878664867) (lf 8412616117599299239990) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714439) (lf 134702523645972) (lf 16040714439) (lf 16040714439)) (node (lf 2056429) (lf 738667310608580620) (lf 2056429) (lf 2056429))) (node (node (lf 112711552835717) (lf 1117019159478976519) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681310224) (lf 981890280339488832) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510733439131) (lf 1130512369127571492) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490077) (lf 96762929217558) (lf 3490077) (lf 3490077))) (node (node (lf 83572884127876) (lf 864785690750451752) (lf 83572884127876) (lf 83572884127876)) (node (lf 864796144030826654) (lf 9150611993433217990732) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603340847750594628) (lf 16845832280) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3244369) (lf 104465953325118) (lf 3244369) (lf 3244369))) (node (node (lf 794649) (lf 1117019159478976552) (lf 794649) (lf 794649)) (node (lf 48933166964805) (lf 137997836271624) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324327) (lf 7305649318299359805448) (lf 69826438324327) (lf 69826438324327)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 1035937872303685639) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 100062672355382) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107586579) (lf 137999715434518) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 6051225691885624573972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302673) (lf 1116976278524985368) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 918844280784126024) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 1103489671985922086) (lf 794717) (lf 794717)) (node (lf 3244331) (lf 7305703371390492999706) (lf 3244331) (lf 3244331))) (node (node (lf 48929945346057) (lf 1026920777309929512) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231119024) (lf 1035953265466703956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13208400242012120989734) (lf 134703328395332) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244383) (lf 108857557385286) (lf 3244383) (lf 3244383))) (node (node (lf 15235113123) (lf 900814489111822380) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1130512367248523272) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105521) (lf 891813890416492552) (lf 2105521) (lf 2105521)) (lf 83569997447179))) (node (node (node (lf 319495) (lf 119855827861588) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 9150611981338590085174) (lf 1433647) (lf 1433647)) (node (lf 14967005383) (lf 134706147213334) (lf 14967005383) (lf 14967005383)) (node (lf 3260675) (lf 828753600833699860) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 8265042148516679974936) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287311014) (lf 9150566955237920948296) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12913288357382577569822) (lf 1130511270018580522) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359031) (lf 855785095276511268) (lf 3359031) (lf 3359031))) (node (node (lf 6107160603) (lf 1035937872303685672) (lf 6107160603) (lf 6107160603)) (node (lf 15235342531) (lf 9150612001129799385178) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 134706147213392) (lf 1892553) (lf 1892553)) (lf 3424615)) (node (node (lf 125355399856260) (lf 1035922479140995116) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140427) (lf 1130488178260787212) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056403) (lf 999873890375893000) (lf 2056403) (lf 2056403)) (lf 119856096297000)))) (node (node (node (node (lf 286731) (lf 1008900883859898412) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 1116987274044571692) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 1130534357749841932) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 6051225687487578062860) (lf 2039929) (lf 2039929))) (node (node (lf 221195) (lf 123154631311456) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 981890277923520576) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 1103473179177041956) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 891794095449096212) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 8412724187497681911832) (lf 14161240211) (lf 14161240211)) (node (lf 4228309039) (lf 1117004865827668044) (lf 4228309039) (lf 4228309039)) (node (lf 17181712604) (lf 1130525564072607792) (lf 17181712604) (lf 17181712604)) (node (lf 3227973) (lf 999900283486847014) (lf 3227973) (lf 3227973))) (node (node (lf 4228112411) (lf 1117012562409111592) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878448541828) (lf 1117018059967381604) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742797) (lf 747672307484508168) (lf 7315742797) (lf 7315742797)) (lf 3539321))) (node (node (node (lf 1597579) (lf 105558753935367) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 918834385179476022) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750395977) (lf 1103489670777962516) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 792710506137124876) (lf 2105581) (lf 2105581))) (node (node (lf 918828891648401546) (lf 126452293746699) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106114751766673) (lf 9150593972437638709312) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675210) (lf 137999715794980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 6125057707475405668378) (lf 3277089) (lf 3277089))) (node (node (lf 10201768068) (lf 981879282806915112) (lf 10201768068) (lf 10201768068)) (node (lf 175926223028272) (lf 1117004865827848268) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603340847750348836) (lf 138004682702958) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3342675) (lf 107764488208452) (lf 3342675) (lf 3342675))) (node (node (lf 6510092313) (lf 7379517379178834346028) (lf 6510092313) (lf 6510092313)) (node (lf 48933166964745) (lf 1130493675550572552) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324271) (lf 7010510420318724866056) (lf 69826438324271) (lf 69826438324271)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 109960491778120) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 8412697182392592056374) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 138000520839190) (lf 1728659) (lf 1728659)) (node (lf 1720444884026638398) (lf 828747003763834900) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1433739) (lf 9150359763266782461976) (lf 1433739) (lf 1433739)) (node (lf 1396149973036613654) (lf 918844283602698312) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 15101305051) (lf 1130514568285077542) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 7305793443383040573466) (lf 3391789) (lf 3391789))) (node (node (lf 5972893705) (lf 900825483422728232) (lf 5972893705) (lf 5972893705)) (node (lf 5033730115) (lf 126450951569492) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 134703462613062) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 6778298403) (lf 9150485875051465343020) (lf 6778298403) (lf 6778298403)) (node (lf 99740291233317385855918090) (lf 137997836746760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 7305766411889671651336) (lf 811091) (lf 811091)) (lf 94560953106439))) (node (node (node (lf 1630343) (lf 126450682986507) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1035927978309894198) (lf 7449485359) (lf 7449485359)) (node (lf 16510599378) (lf 1130494776270176282) (lf 16510599378) (lf 16510599378)) (node (lf 3326211) (lf 7453232284685629177876) (lf 3326211) (lf 3326211))) (node (node (lf 5435957257) (lf 900803496814116888) (lf 5435957257) (lf 5435957257)) (node (lf 136901614297241) (lf 1008916274808094792) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321375) (lf 134701583564842) (lf 15101321375) (lf 15101321375)) (node (lf 3522871) (lf 882795692287361060) (lf 3522871) (lf 3522871))) (node (node (lf 119857170497674) (lf 112155823800360) (lf 119857170497674) (lf 119857170497674)) (node (lf 46734412161093) (lf 1035947769519194202) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711983305) (lf 138004682096728) (lf 16711983305) (lf 16711983305)) (lf 3441003)) (node (node (lf 30239724216359) (lf 8412697176895033917484) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 1130494775330652172) (lf 59928551710733) (lf 59928551710733)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691)) (lf 126450682626055)))) (node (node (node (node (lf 548899) (lf 864791188308672523) (lf 548899) (lf 548899)) (node (lf 1333088032240467976) (lf 8265006136212335362102) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731147) (lf 1130488178797658132) (lf 7449731147) (lf 7449731147)) (node (lf 25233924184) (lf 828747003226963980) (lf 25233924184) (lf 25233924184))) (node (node (lf 1269899) (lf 123154631475296) (lf 1269899) (lf 1269899)) (node (lf 35737416622121) (lf 105560230494272) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232909840411) (lf 1103478676735262756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 765696601867108374) (lf 3326223) (lf 3326223))) (node (node (lf 5704425491) (lf 8486529178191163850776) (lf 5704425491) (lf 5704425491)) (node (lf 69823216672799) (lf 981896876067078220) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778806307) (lf 134703329247300) (lf 6778806307) (lf 6778806307)) (node (lf 3260743) (lf 882796792335859750) (lf 3260743) (lf 3260743))) (node (node (lf 6375858207) (lf 123152416636968) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 126452293779558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 74772159578120) (lf 7315497005) (lf 7315497005)) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 105560230330379) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 8486421108292781178934) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 1130514567077117972) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007261) (lf 101164465651724) (lf 2007261) (lf 2007261))) (node (node (lf 647185) (lf 136348502573176) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 9150611986836148224064) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956382669815962) (lf 1103512761596231716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 828753601236353050) (lf 3211559) (lf 3211559))) (node (node (lf 10256632915856673923078) (lf 94565113888808) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 141300197744825) (lf 119853881704532) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 1130514569895690302) (lf 15369543845) (lf 15369543845)) (node (lf 3539285) (lf 7305793463174249873470) (lf 3539285) (lf 3539285))) (node (node (lf 2885984291) (lf 8412535047308448284716) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 1130496974085505032) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584176538449985582) (lf 747672310840082440) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 819738704125280280))) (node (node (node (lf 11074117765) (lf 109960491941960) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 981884782781349942) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995624981) (lf 138001997414422) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105569) (lf 693635711844433940) (lf 2105569) (lf 2105569))) (node (node (lf 1695879) (lf 819738702179123224) (lf 1695879) (lf 1695879)) (node (lf 105015777091763) (lf 1035937872303784008) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 137999850078246) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 828753601907441700) (lf 3244337) (lf 3244337))) (node (node (lf 12349284500) (lf 1026926274868150312) (lf 12349284500) (lf 12349284500)) (node (lf 5570650179) (lf 8456585300) (lf 5570650179) (lf 5570650179)) (node (lf 127008828350631) (lf 1130534361642156102) (lf 127008828350631) (lf 127008828350631)) (lf 3375461)) (node (node (lf 6778363941) (lf 8265060173910305767468) (lf 6778363941) (lf 6778363941)) (node (lf 120410282221763) (lf 1130525561388253192) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 7305793433487435923464) (lf 2007267) (lf 2007267)) (lf 100059182333963))) (node (node (node (lf 79790579942186610048679940) (lf 136348770959444) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243495) (lf 900825484228100160) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 1130507970409906202) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 7305676346494193844244) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 981868287690965016) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261784) (lf 1026930673317609544) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 1130525563669954602) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 90165859713060) (lf 3473723) (lf 3473723))) (node (node (lf 761883) (lf 112158642372648) (lf 761883) (lf 761883)) (node (lf 55531042086981) (lf 8486529217773582450784) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030211084331) (lf 666607513118081032) (lf 61030211084331) (lf 61030211084331)) (lf 3309935)) (node (node (lf 56628540203047) (lf 8412724198492798189612) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 138001058463756) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 6493920523659648335884) (lf 2023543) (lf 2023543)) (lf 7113867271)))) (node (node (node (node (lf 1204357) (lf 100064886947894) (lf 1204357) (lf 1204357)) (node (lf 7181017131) (lf 9150449851752004452406) (lf 7181017131) (lf 7181017131)) (node (lf 13893198023) (lf 1130494775867523092) (lf 13893198023) (lf 13893198023)) (node (lf 2056411) (lf 693631313797922828) (lf 2056411) (lf 2056411))) (node (node (lf 3020005381) (lf 125353654567012) (lf 3020005381) (lf 3020005381)) (node (lf 91880723694654925561987088) (lf 8412697187890150195264) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12765561280206010400794) (lf 1103486373316771876) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 91265370996758) (lf 3293463) (lf 3293463))) (node (node (lf 172037) (lf 9150620972045170425880) (lf 172037) (lf 172037)) (node (lf 864796144030826654) (lf 1008918473831350348) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 138002266783818) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 792726998811541546) (lf 3195211) (lf 3195211))) (node (node (lf 122058542669978) (lf 125351439925288) (lf 122058542669978) (lf 122058542669978)) (node (lf 15503794375) (lf 1130480481410842632) (lf 15503794375) (lf 15503794375)) (node (lf 15906676941) (lf 693629115311538184) (lf 15906676941) (lf 15906676941)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 918844284206678088) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 981884780365381686) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1103512760522489876) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 765693303332192276) (lf 1810621) (lf 1810621))) (node (node (lf 647215) (lf 83568521183256) (lf 647215) (lf 647215)) (node (lf 2523172) (lf 1035933475868033088) (lf 2523172) (lf 2523172)) (node (lf 6241869901) (lf 1130500274633703462) (lf 6241869901) (lf 6241869901)) (node (lf 3408169) (lf 7010528444612839030810) (lf 3408169) (lf 3408169))) (node (node (lf 13745439023113) (lf 900819985864507432) (lf 13745439023113) (lf 13745439023113)) (node (lf 869299194305118384) (lf 1035951066443415636) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808136231) (lf 1130525565012131902) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 891820483728162884) (lf 3391835) (lf 3391835))) (node (node (lf 11476983971) (lf 864785692092792876) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 138001058430984) (lf 13490495625) (lf 13490495625)) (node (lf 131407076245678) (lf 7305703361494888349704) (lf 131407076245678) (lf 131407076245678)) (lf 83572212531224))) (node (node (node (lf 13221798021) (lf 1008918476045942860) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 9150593966940080570422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544200349672429731860) (lf 16844980246) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3195139) (lf 6493992585651732906004) (lf 3195139) (lf 3195139))) (node (node (lf 7600842271574581133446) (lf 8486367048604578218008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 8265123239698251857992) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451359) (lf 134702523826218) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424565) (lf 8781415881189735350308) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 918844280247222312) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1008926170412744794) (lf 14161584323) (lf 14161584323)) (node (lf 1892581) (lf 1130525565817438282) (lf 1892581) (lf 1892581)) (lf 3506533)) (node (node (lf 125905692565637) (lf 918828890439909420) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 1130484879725854732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 891787498916200456) (lf 2023651) (lf 2023651)) (lf 109955994943499))) (node (node (node (lf 110511187435657) (lf 1026940570868416602) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702695) (lf 8486403099391829803072) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 1130512368456482842) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 891813891221798932) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 83569997938712) (lf 1204243) (lf 1204243)) (node (lf 172627486654490) (lf 1117002666804592712) (lf 172627486654490) (lf 172627486654490)) (node (lf 6510338129) (lf 1130507971886301232) (lf 6510338129) (lf 6510338129)) (node (lf 3350935) (lf 7305703377987562766374) (lf 3350935) (lf 3350935))) (node (node (lf 761877) (lf 126450682986536) (lf 761877) (lf 761877)) (node (lf 125907571876035) (lf 9150621011627589025888) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 6493920521460625080328) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)) (node (node (lf 88859811120685952419553286) (lf 8486529189186280128556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990904631520952460) (lf 1130512367516958732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 7305577262904345001996) (lf 8523800679) (lf 8523800679)) (lf 136348502523944))))))
set_option maxRecDepth 524288 in
private def p32419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc4110823304a2095402b8cfb1a2202441348fe101a6060c0ce81991ae231a46468feb00ca03c406086910cca1ae47e78cdb20063fdc7fc832b058e0c82801c21117b6020409d901e9fc340bc11082550c5618947f0828b06520c9416d83489fc340bc11082551a223f845ed825119f6336c033903d04d202441198ffb202e0c8419590028ce719cc35a4fe1a05e3ffc64680571fe23f8281ecfff191a40bc11082551a22015c7f88fcf19b608445ed8fe19a5e01ac04081511fc13f3e036828b03763f3c101503b831a04c281cc56303cd40de32e86990265405e817822104aa3444108825119f606e413482c7202e31a281ac29f1f2207e2819c7910d6940c60358080a05f303c8188199205d40c6110902d05024034192502f82ea3232816c62b0c4e09841328099050e40aa7f8c2210c56189c06180c701920c941578ff104c20994815c1bd04613fc611080c701920c941578d1106563f7c06580c3046618ac312861f014a03dc1ee8d6906922f6c6b08ffb05b6018c0498cdb04d608447f850298f221c42813c0c10d22199438a8394a0431e4c3474221844234ba80fc10500ca408280dcff30d553f9e2f485dd00da0b947f34221a03608846888335064a404e06382b6844307a467d8221046a32e411b8c0f00ae0254134861f1ff6407c5ed80a9018e3f7c0b682c705b632346348cdb020a06e48095025820a408e06090218d22199434d8132a03f015c04a80f7015140760cc8fcca03708840f48cfb0192033c1408d11046a08dc65c8c0f2033015c054501780ce07e435a865d0cf203b47fd90130286001403b501582a20202809c0670286084409881f920231a743ba86baa00b04c403b8fef8d3219ce3c886788443401469783351a223fbc110867303c632e41068cdb20220b6c19450059fde40441924fefa00a3fba808c2210ce60a2c1408cdb1a2208340f18cb89fdf187c40680c703323fba807c7a50ef9403619a8d2e83d302640f44f7f81363dfa803c66d0d79401630f85e70bba4012110c61f0bce17744978221200b06740cc8d71191a125c6b083239f2e11d2110c9370fa607a467d8221044619cc191858d0a2a1f3c3e8861f125e24ec7fd8307200a0c8419282c705160a0466d8d1103f21ae43328691200e402e07880c0a013013404050079fd60f2432785810f4e1db63cc876ca00b34bc19589370fa607a467d82210f9e1f447fd83351a22400e7f88d68a0031af4060866d0d2907a6143822c83c7078c01081e89fff187c7fec09702d93fee0c38c689ff306e40fc4ff7853e3fd606086d51fe71e443464ff18c3e03d414f86d50cba1a34060840b081a3fa27f7cc8d02e605d46208c0f1fdb01540544feb8c3e106420a8fe99aae3e5c6b04fe781a603541944fe5865206747f1c5e71ed53f860b98c409fbf031c7eec0c906513f6e0dd82029fb301ac0434a0986920c92339ca090ad619cc5054fd7804600d40f04673941215b46b789cf141e157c50385ff0a323f5c3d486730ece15041d58d689faf283c183864a9fab17fc3258fd38f4619dc3cac7950c453f3630f8a0d812e05c2504c3070bce17747aa8a0d1f9a27442b18a090a3217ec30987830cee1d8c2a08fd1872611c27e6cd6f08fa27b27aac5f91ea90c8e1838a050646280c2fc864b0f4619dc3c18fcc9f9f0b6c6974fcd940a27fe2fc86128ddf179c2ee847086470c8c31285dd0baa18746b782ef119a051463443238dde3f341918a028ddf187c4f78a0513ee13646b8819d0dde037427a43238c5218941918329033a1422191c321136e0324145828119b634444ff8cdb102615a449982111a5e2f6c178808886430c8c06c83209f9b26dc50283070c023d527e5c4bd1f513ed630682eb05720b8a377c19d1f6a0ca233ac6750ddd3f2617e8fc78de219dc3c186129f573eac3784fc58382070c2f84fb5860e27dc26b8fb5140628142fc8fc10f4619dc3c1861508f227927e1c5fb0c213f062fc864c9f473e8c3784fbf8f0a3ef63cc86dc9f771e1c3398705065d3ed64fb8fb91382181c2f981af1f6a23327dcc6070be61954176861c9f6f17e430a4fb585de194430e4fb38cee1c027d8c6010c991b9e3d286e69f5f17f43094fad8f463eae3d286da9f070b0436fc6231f061b7a4ffc9ff03e624ca7d4c43f08bd3e9e2cd86409f4b07cc16847318e621cf63d2873c9f471e943c14fa18f121b7a7cfc2b5055a037a114c28704513e76300830d05a13e6e00f803307113e6603580fb01013db61b18f6c9f2f026c20f836307c13e56092803103cd3e4e1518f918d6a1e4436a4f8f860619027c6c06f0c120e827c5c7171f131dd434e4551874215242a885f09f0f034406b80369f0b188c3ad8f838f121e6a236c60908da01bc20f83a09f03026c5eb8f7f88420f827bec42901bd3dee26984029ef3177c2f5846e9eef102c21b47458f221d127bac4d3080d3dce03580fb01093dc603583bf01093dbe3c887229edb026c20f83d89ed71774237447388e617842364f698c460cbc3cb87990e053d9e311873d1ecb1e943ca4f63851208b27b0c6130a523d7e3c287598f321d627aec6230da21dec3ce4f5b8bce17642d18f5989a619027abc4bb09353d56309864b1ea71e0c7a8c7a50f4505ae087816a9e9f120c30b4f4d8bfa18527a5c30905f5082e0df82850415) (ReplayFast.packedGroup 6 0x14ec83c8ceca18b187c0c18ffd2181430e31385c8a183061c0c28c42a17f15747cb9078a02b405485d50bd826204140808c16a177019c34986bb018216c410050b9852242ca85bc2250182408436250b5812209ac0339057054a16b436a82250d871e4436150b38c4e18942e450b18286310a857c61f19da3e5c67450ad81320a1c1168231046606cc7f050ab837214fc100505da0ba3fe2854c7810d71429e6258c23176e429609f8130a14708341088baea12705cc611508b8f0219f2825c0670422422a66bc173183d19963308cd701e231240c3866499af022c047809118de32ec0cc904a8ccb198462480650442427413780c10d22199434d9093028a335a849d09321430194099509f8afe333a84ec61f082e106c84dcccf1f2e332a82cc06520b1424e07f81052125426615f8fab05f9425e3d286f0a12b0d742035093a03a31ba848c61f211f3e5c6a8508d857e3efe7df8612a11700f403b50898dba0afa843cccf0a7e3532343c7930d0d42167fa82a2a1070b1c7fc50818c3e31bc641853f1f2e31fa7b2c5d10c463d943be4fd39fa6193283fcfd31f8119de33b87a30c99403e29485d1201e1d5a83ec7930d89417682e86b8a0f7019c8325079999e2f2c83280ed1f2541de34687910d09415604a90548cbb00ec336807b03f619e400b865d0e220e5a83ac41708363532824c71b0ce3030433886968cdb1ad435e865d0cda19e438c9048a0e71a44060507181821a34348865d0cca19e438a9049a09201ea837c7810e2941b635e874b0e3141ae36c82a2a0d3019c0348ccaa0cf06cc1185065837207ea82dc62b0c4a17a42ee82e506920c82829c3530735412e7e68287208b00c41184d238c3e105c20d8d071f2e340a614cf971aa91986691902d03d208843308c2919c1347e34d8130985308846918661051601b431586250122347c1a48321064a0b1c0638183033a0664628904b20a604ec09e8081009e30a2817c10520713f3e03b8005026134be7ff8c749a3f0884691866119f92fae02780808cc340b40f4828b00da187c16d83211fbe0ca4101832b019a036c0c1819d0332008401a81b303760f847e7866118e605d45f9466180ca41048058d1f0cc208d411b8bea9a3f09bc0328cab1906357c69780f1083a347c812813d186d402e5f8817518e13f3e06681e9205e312a691c28b00da348c0dd90451a460a2c110862b0c4a3f3c8058183033a06641a48321058e416a831d05f018140e681c80c0a0c31e0434d505b812a40348208cfd20b6015c03680810276412e1378c5118ea019408280f10262412c82fc69b20bb1e04348505ba0823144829cbbf00ca09bc0768c752096050c08290398d2640567c48130a0170a2c7e78d230376015c04a900d00da088419280df06563ffc8058233208208148298cfd037601b481c901518a1416606086910cca1a6c09c501580ca1024137901520af030434a82a50db319b436c505398a2063463a504980120e5a81cd03901094106047809118e1405607a80ed179d402e0dd805703c1348e1458095201a01b4110900b064a0ca419582db1f9e037c7ff9015208233846288cfd18ea09d40c6808f081201947fb80f51a45410667e90411939410e04a8feca08308d4670503f8f221a6280ac28b06520b6c821804d2081402e805862b0c4e0a2c04a900d04ba01b411080c7030606740cc9015012209d4829904904060b6c81f9055809a02a2829c06d1932311c6368cb501e21074812813b027a050c60d8baf00aa0202824c22105160254806900b202a09d40488199033a060c063904918e6313c687841d20a22eec0269053204a03cc685502580ca4092829c06d02760202828c065007e03ac0a1904f80ee41360608ff39fe619e2824c22105160254806900b202a06740c1806d046a411407882750122412436a865d0d1a412e6288d2b00ca1074060504984ea0a8a823c28b00da411616d8202a02b0a2c036820305b63382805c62b0c4e0a2c04a900d04ba008482180c70151347e10982350cc2347c80a8bca8cc309d404884170afe089436286610d1e402a821c62b0c4e0a2c04a900d04ba0ca416d8fcf0151410664e903f99fa084c5df502f8062407401a861f01b606741f08c4f188e310c62d8c65046a15fc24b89f09f9f18ac31280c7141134be13a80911a0e32ac6af823501e210747fb42218c56189c110902f012a3f3c334828b1a5e0974806c1bf046134be3348ff11a5d400e29d839a9fe30cd416d83208cd33f3c65c902f1fe2179c2ee8cdb0cd2083c5ed806b009a02147fdc3bd08e119a67fd8fcf1972336c0da8067205e02547f8822120063444140824f19f602441388669201a0ca419282c7066a07e435c87811fce1a4406f840901814036110902f049e33ec138809100ce06746b88feb01821a4433286b91ff20b1c806466999b6088481790031a22093c67d82711f9e32e40da8ff101d62f6c026903d033231a464681050cd2403680683208cd301ac03382c703f21aec040866902761a74098503d850217a42ee901f86520c9480bc33505c9400e7e78cb919b606d48178095044208cc315862705220974143823100624074646808f200603c47f05003850e40bc04a8231004e3fc42048feb01be06746b84fe184d6019c0608ff70d220cac33283210d720b1c0fc4fcfa05e)) (q (ReplayFast.packedGroup 6 0x50c5e942cd8c2a433446b8c43022631d417882cd14e629c468acd1505810b3630a8311059a2e6c7e4cfbf0581235e30a90cd060e18ac3128c4311ae3f245d5806b009e020407d83449f93051c64448d791ae0c444914f6b8c5218942854d158dca1c243c789fe8fef09fc7ed416d82da1d0e2f3819b1ed51bc619a83208c2b18540e590988c2b1bc430a87431a2a1fdc0cc8329050e287419a82950c56189c12e89b91f8f074484c47f7943a0cd47ef882714e60a546398fe5050e0a2c1478c710fa206e410687f718d934be0ce846e9a2b1bc463a81991a5d1bc668a8c530c2a1d0c50e8a7305fa1bc43d286db0f060b044ff8a7105e204f446b4cfd8a1e13d23fbc22118e631c407882111756430402890b5046608dc0548be68fa3199465f47878aaa082239fc7990e7d1d0e3a1860105fa1bec38487af0e0219323a1c743173617f47e447438c2a2b0c14a82fd0de21e9436d87431a2a31d40cc832905160a04661878719f91d0e1788923058204745ab4615852a185417e86f10df61e9438486db0f061ebc7d787430fa20afc0ea856b17211f4617e86f50f121bac37887a50db60a548628f9d0f0f083415f474397363ec4380c5dd0bce1cca30ac61514e21c0417e473389ae11ba380ca730bf23f1a30ac29505fa1bc43d286db057e07542b58a6489431e243c343438d2a030214ac9ab0c5618a43128295060e0c2c188895b12960d0c17682eb135223142fc84a105821b94384878f0c2a121c287899689430464462429589420a543fe861f188606640b644a1852a12844628145027a32243e88c3c8c9f1e6439944a1852a12841958321058e26ac0c3861f131a1fec2f485dd0c9e0c94133828b05ca0bbc17e89a90de21bec2fc87a50e121b6c38087af05820cbc326810101e21fda327c61f131a26ac3148625033206743a18c8a89430a544ad84a10c9e2fae3d387f98f321bcc17e464f8c3e26344d586290c4a193c4d48fc109ae1d0e26c8509132d193e2ea85dd0c4a1872250c2fd0de2193c3d289a90db6402c462813d05810a56315862518a60a5414884a112b60d0c3a182f113520bf4327c9ab0de21e943c1864f129618047e447438ff223140a1813d178230b407d8bea8c9f0bb417589a9118a17e40a2861489433ecc17e429598ee314c0c3861f131a26ac3fd862b0c4a0d1467f895b01e2128414a9079185a040417e86fb0e121ebc32785a52165128667f80f118ee314c0c3861f131a26ac3fd874319c609a483c8c2d02020bf437d84a10e121ebc327c64b0c9e18043fbc4dd20b11d0e4d587fd0bd2177410d82ff0df61c243d784a11a82192c1448601201a0ba44a544a18df61c243d787430c3e26344d587f7083a105c32685cd09411fde13787fb0fee421286bc3e11a6d43561188ce2a1a70cac86650d198ee17a42ee82e92199433e19a8c74a19b4334184831115854336539830b1439431660d8fb3865e3ecc37850b99a6e105c6a0509b812e426a858c1990651426e117822d006203647e65079812e416e30f8c229fdb025c30f803d185a308e083816e98370c4417e47a38f4a1e8c7e04a0998e215fc64147cfa1721f3c148862b0c4a0a3c504828f0f9e0a442ee85e701b606742df901d20b524de134826b19751f3e14889370cca0a3c61187cf1fda306c84d82db189231bc0438bb3028641e2043c04f010d426e49b82910cca308c3e78fed051e43040f490410c3e0c84194832b01b606742df854f189232ec0788cd900ca09a482b90558832105484d4c1b851e17742f38c1b00da0b6c1948209033a40762ac84749fdb0a44332828f033240741948031003e0b6c0438bb303c2084c64847cf98460a4449b8665051e22ec3e78fed03324074194801f05b6021c624814317653fb630f892f02ca27d47f680f720a93fb68588baa8fa3041c80e47cf852224dc33280f102261f3c3e8861f125e24ec2d2830705821b9436d87090f4a1ebc37882fb05fa09a40b3908509ba193a611c291126e199414790cd01b606640ce85bf1846335c7f681750a9e31ba7f6c54f17dd335e06380cd1fd9308e2ee85e708ea156460dccd718dd27d64fa8bdf02e62f9a4fac17d02ea305a49bd0b9218a24dc60d8151201603c42d283070c3e308c10689f5219627ca611c1e90fa224b47f08123184527d630f820d1eaa27d4865c1652131402e17882ef0641306e49b90c521720a3c0f48087003e013c028901d01e2402c60d9041041a432a60dcc1b027a311a865c1e91fc224b408d8c22a01722ec106900a810f01ac04080870196159c2df500b8c3e232c028816518d924de86290b903d203c449b801f203a4104865900b1fc20844851805700b62e7c0be8ba2a19742e414790ca926f42e414789372197432c866c32905d60c92865c28f0bba179c06d819d0b7e43262a68474926f07a449b901d208242e407890c520163f841088ba7175641e40a28bd2a18f16fc2049056a0f3187c0b288caa0172edc6258211028622ea7f0c28f04d6019c0dc8fe1081216fc29d8f9320c924de85c828f01e2431413581eb00ce07a430f8031005600cc86380c701b616fc1f0853b033202a482081e12146402c30f892f126e42141e49078a18f00cc015803121720a3c07890c504d607ac03381e90c3e0c9419581e1214624bc49b87d11fee10241e485bf07c2) (ReplayFast.packedGroup 6 0x5ba609c0db01b229862a785be902f033430f8a61102e41e46098be2a03703640668ff903f2419c625481783322984629827701d6406c2f485dd03d60ba4031862b0c4a0d146278211065a205c8884a6181d6298480d815f052a066c0c180db01b2018c82d8211041e426c64c505ba036060c82d8277028640160318fcf0e961af40fc8013000e4012530d01b0336060c06c80cd00c6298482d827701d644640a18fcf0e961af47fc81f920ce33da7e7c0630d021a7c7e7511994c2416c13b901b0306036c06c806322361dd434986bb03f207fc007853b018216fc868c41d1fd5416e80d81990306018c7f680eb0286434403b4a6182be0a540cc820f20b6298488c8ca0a137442c3ba909aa22b187c1858a5694c3018c10780eb02be0a5406c80db0306066c80d81990bd217740f582e9222a298288dd01b21371a740c18caf80c6050c09b4a618c52189488e86290c4a32d42e18cb914c232ba82dc20f01d6406c0cc85e90bba07ac174905b2236447c64a82b12135447e0cd86290c4a447680e8cf70b8633ec6788a618a16191c27f8a60a237406c0af82950336060c06d80d900c6445688587750d3a0c4e0c180cd00c6187c0a18312a0b7406c0af8295033606640c180db01b20334031861f194203ac0a1901d19c6442c3ba869d06270c4c098501b82be0a540cd81990306018c88a82c920b634fc108820f03de03ac0a18cff19424074671809122320cac2e18d411a72107427f80c1203606c288cd01d19c6036c06c80cd0c52187c31390ef0b8635042bf8d37212b0f7484a83e0a22b0664031862b0c4a314c0758277222a0d148868211065a4444188883aa2230664629832d033631948888183222f030434687910daa0a9a88ad07917c6033430f8c13982605ba889c233056d304e083817d182541e60cd8c6522220664629827701d6060c03180d92226030434687910cf241e4609803d029201dc10790e7188d444e048808d189644045f151118c3e105420c8c5b1f2e315a82dc19900c60b247f680eb028601dc33c87910d32416a485c90b0461416e0cc81430306018c82d8c2d020204ca887c4150181416e066905aa21b33fc1648c4ea21709c40dc80910d261aec06082010a7616a42df8feb1ae1442614090b09a4f051c693502180320304810865e9933326466e902b813240aa80ec1bd2039441e1f08d068e1f1e043875105837a0982881c6ff0e3543f61339101197609d487e5101812a093c11650ffa13a43f62e18cdaa1f741dc06050f98d1e03027b7c0c11ede10ca87bc0c108723dbe7b7868ca1d73374872c2f919fd438604c90dea11303e415b504782ea439c5fb501d8132092c117500d8376411a46bcc6311ad3dae0ba8bee9a5f05d45f14c23a1161a22491c10502611fde03687f6922706641408324921700c40b748e18f3242223fcc30b065d1f1e13e8230852b021c038829520f2055214ac087012e187c14a81490286308c60942cda03a16fa14ac0870ff2066c0cc818301b60a54195861f1246242c1668c6509b23dac48942cd810e025c30f82cd062703fc0b742cd81d6187c48587c71246018c0438097059a0b1c09886990d3a1e443ba86ab0d2606c426c816f1a7e00cc18983e10182357c2058d648ff33ffc04347018f4e1bce3cc86f2852b021c14a870121c223843fc832f042643923fcc7f90e051c060a4814320f2304a043c2cd052a18ac312870118e634bc0438bab042231d463782db18ee0d14621814321c1021e6978701201a305c312862700d6013c04080c9010e172285ec7850dbb1e6436e82c09a5f0a54166900d182e1c0409d8c73058e310c8608065026e1a643c886791a5e2eac109821118da31bc02d81bb1912079c8758537008231ea697c15118e91c068068c17059a18a430f85e90bba18942f390bd00d6013c07d8085010205441718d2f063a1c046458471073a33f285ecbab217a433c85e900d059a17a42ee8c4305c60bac17681431246345449050f385620782876c6ff0d15434633c87910d3204da85ecc891a5e42f48684d2f8bba179c1408d2f0649434664490d100c609fc87990ed21ee01e40a38c42a1ef19f43c087270b863214646841121eb140421c50f3807600fc5f390f198da43be07c8255056d43b60778c84a1d703b403c90bd876e3212806d0c121d631cc0898c75059a185417589f521ce31b407c809502760b1c8778c7721e209fc621900d056e019485e8c71208208cc34e8273036e1dd487650f1859a185463a82eb21a143be8758c73022631d4166861505d627d48738c6d01f204ec16382db050231bc62182b700ce06d485e8233049e1a7463890410eea09c4876c6c9044943ae0788113059a185463a82eb02760b1c4fa809521d20cb40d681a118ee0b6c6378c4302aa019c85e806b009a03dc34c808501561e441d183e3190a1c8c21d50e982462a5a873c09501f2095480c46718ce21cb2872c92311c2438e1859098a1c3248c18588e0a1bf06fc1428230a0171e144ff46158232048c47f42cd859a05b430a90df0622402c60b50df859a05b460b8123148d05b630f809702d9437613f8202a1b7184c86cc6230f0a1e643cb50c58dc21b063bd86c0a16b155423a500b82462d5a7f9c5dd0bce11aa7edc0c11fe601e2166c61f059a025c6114c63828a053c5d348d798c6))) (q (q (ReplayFast.packedGroup 6 0x32760f782cd188606746298a15942a324617c8c4a97ef170c6344a15859a310c06c91011a5d242e04782770306036c06c80cd0c3e406c35e874b0d2a030417c8c4b046200d41f08c5b0816317a332c66503fd205e13c806301da445a356c23517f24064650469d84d6036c06c85bf0a7607ec332cf91054d0c8e3cc877f0ba10c4e184911483fb187c50a8311154d07be189832303de07f433282c70de2330a332c313064607bc0ce8cd9059a31bc0a180eb0306018c49186990f221aac0d884ff19a507f6191819d062607bc06d80d9197e19942df85dd0bce43220f7c19d028603ac166818301b60334031861f03fa1a7440b86ad0d5e1e043ba86630cfa1a6c349890b00ee08440f781ed18e6343c04781050182006420a834b220d242e0a1818300c6001409948178d3a06740a180eb030606c440b86990f221b545fb890b04d60a9a5fbc19d0422242e68784ff1a15205e0c180eb028606c40ce82cd00c6205c64584fd1911205e0c1810502651a760fe82c7028603ac166818300c61bc463a81050d3a32747f58c1e8d3b0b348238c7483fb0b340c1890b0d3a31cc63a833503f91a760c1890b028603ac031808f12461a6434e81750f221dd40fe86790d261aec60f8817066a2fda60fc063041e00fc03b4bf797ee439c64e4323828603ac166818300c60c8c60f890b192231dc67f89230d3205d43c88cc917f219e403c90e7007e3282648c1830646307c485814301d60364066862b0c4a09dc802820f192208b481b817503fa0d1417c8bf121ce325281bc2cd01b2033411690410306018c14a8c7318e206e42e18c85191a10442bf80c121021a4485482009923307c191862b0c4a07f41588344983f0b34189814301d6036460f4323859a0c4c0a180eb01b20c8c60fcc6f198a40dc5f78173183e335c64882f91975324611980632202094465f8c9104da084c01f829f00ee415684586d6a06f0b340ba8c6e86470b341648c77011e03ac0c180c7019a018c6648d39206e00e401d803f00822fe46508d31015202ac873823307ea443469b821104d6102c7fb4313828603ac1668183018e0334031832b06260b1c1908323059231dc0478cc91a7240dc01c803b007e01045fc8ca11a6202ac87383f5221a34dc108826b0816413403e5037859a31dc082814301d6060c03180791fd740dc33c4fcf81b203340d981b921a9332669c8bf3876e34f2191c32b06260b1c190830919890c4e195814301d60b340c1806303fa31bc04789230d321a743c887750cf21a4c18980c10646324401f8077042632fc87e8f6a864703ac06380cd00c60c8c03b803900762fbc87380a9197e094449b4323859a31bc14b8cbf21ce3daa189d05519b20674662832d21fe32fa0fec2cd0306036c06686290c3e189c189890b064631cc14a81fd18da40742e18c8d212a28220fec14301d60b340c180db01b2018c10781b5200a3f3c13c874b191a1af40fe43238306242c189814301d6018c04789230d321a743c887750cf21a4c35d832317e6205c01d820f00ed242e0a180eb042209ac802432380c6050c0c189230d3a1dd435d86990f2219e418980eb01b60364191890b200a01dc13c8007007e1b240fec1fd197314ec2df490b81d6018c1078cb9121609e42e186c89973036406681b3046232660ba8bf092171a4c047818301821aec06d80d90c3e080429d85bf0d9216a485d816516e51b2667d901d19710c8e03181430306248c34e87750d921aec349808f01d6036c06380d9037209c406082010a760adc2df8233044a442c2d482f9033a3502189c14301d6060c06380d900c60c4c04789230d321a743c887750cf21a4c35d86c906460844107881722020adc8778233192a06e413885c3044a030410085a91971205e0c180db01b232640dc827101820804691853b0b7e3442191c14301d6060c06d80d900c6401403b826b04e209e4003803f193207f4880853b0b7e33ea189c14301d60b340c180d906264014135827118e644046384313859a0364108820f21e231ca166c0d9019a187c0cd8817059a242c66c42cd833643841898323059a10746098fea8647187c2ee85e70122024c1918cec859b43840cd81990306018c6648ce301d60b3482d80c0859b438406d80d90bba179c13d82cd19f5416e833814320b53326833814301d6332483381990306036c06c80d3019a018c30f816f006200cc07f83e102621a743ba86930e2e03041398275040a34dc6a0853b0ab2414c699511b84e609a467f505b9992419c0c180630d221e0434d8136862743846649067033606640c180631a7e33dc075809104e6416c06086910f021a6c189505b8336036c066861f2232416c6af511981b6036420984171aaa35c485ac5590b7d3326664819b058e205c66c90e119ee057c14a80db01b2034c066861f040600d460983e11ae215fc6af4cc9902e0364066861f216a242e664890b1975332640b905503323314075815f052a060c06d80d900c6024413980c10d221e0438a8cc9199e15fc66d85bf0a76414c2a68cca9993205c82a80db019a018c30f8f9707c2332c1a5835d072a0ea466450558c3e4152888c27b19f542d6163819b01b2034c2ee85e7216a082284dc53b040941e627f8438a0cf205c62490e11896057c14a80db019a187c6098c690afe316c82dc3e10066) (ReplayFast.packedGroup 6 0x457e03186910f021c541ca915d831e023c1a982f91825456e35581b0a07b067c81e501f8502407a8acc61f09ea18a4312850e9853314c69e8105031a051c8114665833e018c1478325065216fc19582c70a7615346148ccb042219928a8c0090729453e1d6840d00c64544147914f072a0d2c1a991551a6d455e1c986eea2a310342df853b22a1455630f915381360f828a8c399229f1c443c88723087145361d6806306a60e528a5c26f04f232fa8a4c4251aa1451e036827f01bd303e67d9101181d45162088a611fd1450e1d98432a283026c30f83e106ba00a41ee862704fe037c07c8f74a16b0a3485a413380c631a40828133028e35ba89fc0630a7616a41088c28a0cf063c0479066a27b10942148d56a27710a46b45139878642bc89bc40d19e144d662581050266051c67a5133a1c20d4c0318395075e33d2898c6290c3e18942128cfca24f09ec047818f224d44be34887810d7233ec04c90df19b60c1c50a80630d92083c0da81f9059231a2890c429224229861468a60a24310a40c785c3225244848959125197633d466e8c4b028e0844896c2c9200944ae8958d4d08163542895c413081a356a894c26d04ee32fa890c5c30852063c047806301821a443c087150d7244848948ce922460a2465c51298852063c0479125224f32ec8338c4aa24b0a242a685bea247018c6658ce91a0602641448231042206cc0fd51218852018c609835307360e5429d83af0b7e0a2467a5067820a0b2482c4d2b9ae2419c13a841b011e018c0dc8d2b0a7e16a41088d0ea20309f4880506799b2419c3304d2b833e0a046958324a23f0be467b511d81821a343c887230d221e0438a809b0c3e0eb421a83e3072a0d2c1ef511986ba03e42034cc999920f826a0c2211a81445e01d80a2a2231d2c3bb85b8a1af102c031835321ad43de03190d7875a0e5a695c3351a551e1e03190df046233640de82770f0e32d2166c2cd018142463c8872308693f9e7cf83351fcd3fae03183ad0731332601480de992b02641448231006a187c21183e09827018c6768d5b01d6026486f828904620eb466781bd04ee32ac3c3c0c1041e00fc166c691211601ea0f7d0b51aa1067e07581ef059a036c06c861f192a067c63f8f97216a435a0cfcc13033e067464a861f0f0e332466b8f9705f242e266bcd571f2210448484cc98f0e304c06c80db03de32540cf819d220e059416690e12082060c031861f01821a3434787910f2619e438f911119ae3e5c7f582f91a6e33240a190cd001201e27f5c2f918a5335e17c8d328f0f304c06c80db03de32540cf819d220e438487e8786833f07bc870819f1826036406d8c95220e088413a8feb1fe233820cfcc1303de3fac64a90f7059a067c7f88221059a07bc87090410306018c060868f0f261c7c0b2861f222e44647cb8cd7002a04148668c5a99af0b3466b81eea233325468d511783de44568708ce0a2230be46a046978d2e0302886cc65092e316a885cc69082e316a883d10704e609d469990b51a81441e8708ce319d242d486450ff8f02198a87ed0af082e33ea84ad0c921291e1e16681ef21c241040c1806301821a443c0869b192a03640698ce91896050c49182c70f0d43de06d80d90c3e43dc8688d552232406a87bd0b51aaa103c6a84fe98c3e3fa283ac61f1a6634fc7cb84971a6d325616681ef21c241040c18063182641d464a8c8d18e243dc13a80c0a12b338c13a8d40a0330f8484a835d1a6132560b18c95033a426a66bd0e12082060c03180c10d221e0434d90f118a1325664a907518263fac16681ef21c241040c1806319c6350413a817302ea03046168bf90d1e439c66b8793194208cc32f86c52031139e32384e6992b07bc60982cd21c2410483a818300c643240608c9521ef41d460981ef059a036c06c80d3019a187c86b83e1212a0d7463d4c9583de438464a82f92125325617c82cd03de438482090750306018c60990c901821a343c887230cf23fac06380cd19e20eb40ba8bf121ce01540558c9507c600fc21981a700f143c603181430265435e0f790e1059a435614a90d394123232866c57f07a143261399110a177135c84dc3931fe5425634887810e2a0d2c01a80630752426c1cb50759826106c2068d68a0e313fc87b50679fe234aa82dd08b0e4d411e0319070a06f41241cc501b9f2e357a80cc1ef21c2338c166904101b60334031861f007e06dc00c8225069615fc86b4d1f8f02347a7f5c6250c4e304c2e44fe38286248a7c8d0751aae104c6b04c9d8d1a0302627c55f03c5304e60981ee988f410463881b90b5130a62a68d0297ef170c6394a15942a09e413d8cc4942b336c13b8d40902f30a46af46b584660a8a34ac17517f107be0f78fe28b5340040fd41ef83de0b340ce8c53188631242d48211041e313c623901d192116a60f78c49033a314c2f485dd05d216a419690d30626313c5fb890b059a310c047827701d6060c03186b50d7a1d2c34a80c10792104420d909118b51ad613b830903f116a60f78c4912160b34621819d18a609dc2f485dd05d2018c35a81fb0b52285462745a992160b34621808f01d6314c0c180630c5618941488345219a1a7463485a9102d242e06c80cd036606e41188c4a8d6b018c0f7819d18a60b346218c4901d6242c13b86b50f221b5464e82a72219)) (q (ReplayFast.packedGroup 6 0x438434cccf109cf0be469c44e39ad2109c6a843e78182329c34743cf830a0f9c099827f21c2067c314861f0c4a0f3c19482c709c629841108cfd011e018c67b871b04ea418a271c3cf0266067c13f832507ce0594314861f0c4a135c2858698879f0f9c099827f011e067c03184e7220e030434887810d360f3c2718d3f226234ca271d0e105f2018c89a43cf811e018c1f3813304fe139c88380c10d1e1e4c38f90e102ca187c2e184e319c635046998f97079e34da273c3e7026643840b2808f033e018c30f84e70b864254060868f0f261c7c46b8ce31a8234fc69584f5228234da46bc13321c2067c30f911f09ea450417c88d689cf0f9c099827f21c201b40b2808f00c6187c2e1909501821a3c3c9871f09c6338c6a08d2b1a6e026c80c44e38d261dd43a4816509c643b21f3c13304fe43840cf83e706523fc40c282c709ce190c49182208e37018c38d4923811e018c670827501821a443c0869b18a2349c4914643884e346a273c3e70266067c13f8329058e0614870808f00c60eb41f482212176139c210864304ea030434887810e2a1a6c52b4d2b86a6433252bc395002a0d4c09c8c5a8c8704cc7f8911489cf34ac67b43e98bce17741c9842908e90f9e52b83e7031e22142128d3287cf295c09990e10f0e42540b2808f00c6187c060868f0f261c7c2738ce31a6635047cb84251a6e34fc1e7c57f1abe2dcc1e7835706b2190c1f383e91ec9139e09990e10f0e4254047806301821a4c3ba874914ae059487684e705f233dc2128ce894af295c631c18f031a314a52bc13321c21e1c84a8165011e018c06090bb0d1e1e4c38f8a571a7e35042108d3706a6357a52bc13321c21e1c84a808f00c6030485d82f921c233dc21088d78d221e0438a90e1226633b2442c18f032234fa3c3c42708523fca38dcfe318c91aae34887810e2a435c87b915d1a6d04ce0cf85e90bba407c099469989fe21f47f341338e3634e438d8165033e187c2f485dd031e1aac204878709ea170c27b888519ae3e5c174910b062604cc84e82c914ae16b4529413380e204cc6b7869918c61e448ad4885883635a23c3c4090c3e170c8688d710836105c80d88848d571e1c38d8d6d031e023c031819f02ca170c50a80c10d1a1e44355861f09ea13dc03885e90bba0ba446b8313036135b60b2861f0bca177406880dd084a10a4210913b2292334c6ad855d0a7e2dac5b7857f0616449c5508c29856208b23c3c18f011e018c38d85c3142a030434987750e9235a46b2818f02ca139a38dc7870e36023c03185c3142a30a267ac713194f1e4c38f471b8e361e1e20684110816170c7f4471b8e36067c314861f0c4a1e1c67e4c0b813209f406f4bf381360f723c3c18f0e36023c03184250852108450a80c10d221e0438a8787199645346674787811e063c03180c10d1e1e4c38f868d0f221a14210842501ba03440b28787075a44f46a69163079e0f2c2bf800922c91e1e047818f00c6030434787930e3e1a343c886790852109421081650f0e35348b1903707951e1e17c808f031e018c06086910f021c5489791270a7e407482390d7041e32aa38dc165011e018c30f871b102e1e1c69f8cc51a6606447cb8d370b8628546a080c10d1a1a3c3c887930cf21c7c6af8bf3194d205e30f840f0816205a3c3c7870e3605940cf85c3142a302c44244e38c8e13fc2714c0b811e063c03180c118160edc047818f00c6030434987750e92059417c8d6d225d302e8b482f90c3e3e5c03786930eea1d2434787930e3e063c0b2808f033e44bc605864709c613ec8b38cf4a2d31a343c887230cf245a2442c61f1aaa355c323888505f233a48b3c27d013208b45fcc2b301bd1e1e38d8165011e018c30f80d101ba10243c38d3f1a6606447cb84271a6e28546a080c10d1a1a3c3c887930d0a1b1438f8d5f0012005c1ab835917f2338c2bf8b73044a0f3c321859707ce3d925fcd101045a2fe411983eb0145357e86683cb19c60fac8808bf8994f187c7cb8d3700c618a4313834b00120d3c03d8d31041e32841dc853700be439c201838a9817357c67b83cb22020fac60547878e36018c0b291670812023c0c78a15018243b465386930eea1d243c383b7031e10246b6c4e71ad91e1e8b5861f1f2e1a4c3ba87490d1e1e4c38f90ed031e102406e80d102ca023c27387871abe433467b516b8d1a1e443918679081245a6031800900f2069c21c4ca782ca187c6aa8ccb1aae191c17c8ce9203a329c1078990a2cf063c20480dd01a2023c21184271a9a332c13b80c10d1a1a3c3c887930d0a1c7c8b183cb00120be48b2cce9220208b45ff82330145458e1f58bff2202458617c8ce8a06f018c00482f900f633a4107901d194d1c6e0478063081a0eb438d85c3142a458469f8191206d458638d85c3142a0eb4206808f00c6063c81bc0c10d221e0438a903697df32ec8808beea1db0be4897503787260e541cc834b06a645548438d608e370eb4206808f00c61c6c69f8cc50322170c6a08a150a7e40da609cbf92202338a38dc40d0726023c031818f0e36285421580c10d221e0438a868d0f221c8c33c80d1075a1034031861f072a0d2c00483df00f20f8c0d384328e37108c0c780dd01a20eb4206808f00c6457c060827304ee304c65d8353220208b41ca8bef04661c6c1f590ed222d) (ReplayFast.packedGroup 6 0x138c32190e12192035c87086610c3e03440cf8171006203fc20490dd058e1c6c62f8cf10d37024482c466182663212321c1330856197427180dd01a2170c0cf861f142a426c6428171006203fc0838231211e1c6c321465d81ba03440998295033e187c89d8421190a356c0b8857f006208c4678442b8812037406b80d10b86067c031861f01de197433084e30d36438486486ad02e200c407f8107040a10ac1e18f97215e315c6198091027e030486e8691058e347a215c55508551a6e32e866109c6170c50a869a8cc303740688133052a067c89e9131084219842bf8d4c8d3703bc20480dd01a2067c031861f0d5a05c401880ff020e08c432183c31f2e42bc6658c5718660244164813f2071190e2048133052a018c321809101821a443c0869b126e15fc6678c5b124630da49bc06318d231044918cda8c87102406e80d100c601c43218cbb1896024c16480c120be429a356c0ef081203740688133052a018c30f8c7f191a3e5c5048c83203a4404116809318da2f9c11980c1007e0fac83b80a28cbb037406b80d10b8604cc14a819f0c3e19740b88031020e08c486486ad040a14ec84d8421126e0eb4077840901ba034403183130c86316c61b8091007a04fc7ed46ad81ba034430f819f02e200c4118810701fe04cc14a85e90bba0ba484d84210d5a24de0c98c6918b6235e2bf8c4a8d5b4324077840902660a5403188d7115e024406086910f021a6c35680630a7e31a462089238592429246bc3930bba17942ae80ef08120374068806306263584667864318b630dc0dc8091059204fc80a8a6e915f33ec29f8cba8cbb03bc2048133052a018c646827b0cba43848208a090842138c88e465d8266323413d83ad01de102414a8c6f0a7e19745048421115d19760998063203a44046368be7041e1972457c133191a31bc29f83930bba17942ae827b01de102403184e31916191c457888581821a443c087151fd5205e13b8cba8fa342d47ff8c7e8e3704cc0cf80ef1ffe3212355d0290cf1139e099819f0c3e31dc671809709cd1986099819f0c3e31fc2738ce88c8704cc0cf861f190633b4273d04502e1138e0c9819718c90f3e06090910d190c4e03180932092435a099c0eb026507be6628d410c3e17942ee855d1a6614fc5b541338d5604cc0f783cf0626138c20480bd02ca023c30f8d0b14c2334c1088fe1043e2632271c71b1a150c4e27384e283fb0c4c0fe44e3879e04cc0b2862b0c3e17a42ee862509c6190c330841b082e43f404c90df19ae0d147cb82e91a6e1c7e19681fc8cc318ac30f86251a8233ec04c90df19b60d14108832d12a5190e6918d1089c70f3c1f48ce3226e42bc1e18415224233da1f4c409192a449489543cf8266059432183cf0e3e088433084e30fa20fa403180710c3e17942ee8991131a169c10f857f217e262a3e8c3cf0c8607bc38dccf1050e1c6a38fc3cf0c8607bc0cf828f06521c7c13482c7011e317c082818d20b11c7e1e7828f0c8607bc38dc19f06520b1c192832b00c633c404c90df03d208c46698233036608441359034879f07bc38d83ce8d5b427c66d43cf879e1aae09990b28ccb06cc117823321090f3e1e784e783de139a1e7c64303de334c6788d3904ee02641448231045a063c0d98233079d190e0f781331a1507be099861f03de102405f840d0822102c40b8fe9228a19943218f971a6e0be48904643882210342058fe91a66353464a82f9227107be09986250c4e07bc2e443e984221f421e7c08f00c6030434887810d7205941088ff703f20b1c18941ef83de067c1f4828f06520f3c53082db0c850f3e09983cf0d56199449b826b224a332a355c19f051e0ca4163808f00c610a42138ccb1aaa08441358191215a030482e8ce8879f340c2139125216a19941e78cdc87d307bc1f490e114c2109c8b08d3287d3318c0f783e90d5604cc04780630e3e34cc6629125042209ac67181b9227e16fc06780c9210a08cc11b86ac8e3f0be4099808f00c607bc1f4826d01821a443c086b90d562214674871f00de15341d183b307420d6c6734885851244942df853b22451aae0b2808f00c6034406e8429084e22146658d3304ee0844060868d0d221e443c086d50d7242141538233062608b41638ff919d10fa60998d03084e449487541ef8266189431385c907d20eb40b2861f0b4a07bc183828f0b7e159c2b28ae91eaa2b9a0f7c3e914c2067c30f81ef031e221427a84f7229d07be1d68133011e018c0f7911b01821a3434887910f0219e438a86ab05f23314108915100f51aae09990e483df04cc0f786ab225209ac66246ab83de0fa41d6808f00c6030438f8c95051232e4355471f811e018c06086910f021ae434687910daa19e465d8ce3042201ec00381f906120a9a0f7c13319fe337464a81ee87d304cc312862707d21722271ca15229619a21e7c271197d07be1d68133011e018c894915f018104ce0cf813321c209fc1e7840909c6235c0f790d11246350420b871e924743440cf911f2262335a46bc4e30812104c20c871f8c3e35946ad914109e9138e204861f081a104420588171fd213d485a91411a990f3e0c283cf026609fc870808f033e018c8ab871f06520b1c27181ef0442235c67844e3811e018c67884e311af09d406086910f021a6c0318fe318bd1c7e1e781330e37)))) (q (q (q (ReplayFast.packedGroup 6 0x1a720fec027004204cc3328bba83df189c3158099051208b411881bd04ca06cc01382332252063c047813307d207bc21480df01ee1ab45dd41ef8c4a18ac1a29129031e023c314861f0d321ab407b80df084e142c83481fd19a607bc66c41fd811e063c89483dd0d221e0435c86250c560d142f485dd05d207f424b8499196a08340fc46ad82662ecc07890a300ce0cb47fb46998c52187c3128d0f092e142c68584ff153a0c2c5b146458cbe067c17c91290c891a3602686658ace021232fc2f919d9139e34980c089c70ba438f43dd87ba342c6b280f1221d0f7620583dc83df0cb424b84ff1539067e0cf80cd01b2060c0f78c77190631bc049806704ee138c1f08c8d203a4404116841718da2f9c119804309ce039414a44e787d63212271c29117ed07be0cf84e303de04cc5e080c701a6197c34a44e383de067c06c80cd09ce4404118866109c5139e0cf81ef0c86031c06984e70cbf01342bd464599e232ec625840b01e6419a273c2f91931138e099849582ea2e7a0f7c08f033e41a42e18f91092a34dc6628d411a663f3c1a9853f18a604140f7857f19c6304c80e8ca10086139a0f7c5c303dd12562ee819f0b8617942ae80d9019a17a424a8ccf1ac2421c1748c5b059229bc17c830b19da30a450d44958b8617742f482e909c6027488084950c8a0be45f746458592324224ac2f90929190e09982f9176d15d6079905889c717742f2855d09c63dac313862908061914321857489c70be40ba8c0e833f04cc0cf809904fa08c42718bab0cc2067c27185c3191a31bc6418c77220218a42f485e50bba189c2ae8c7f0a7e0ba462182c9080615d2271c19f013209f4118813309c62f04330819f0436138c609901d1942010c66280670b8642e46a08d37011e026413e8231036634cc1a9853f18a60414273c0190cbe1e4c389905289c7023c2e1819f013209f41168233220240740c784e709c5198607d865d804e00842bdc3bd0109138e09984e31795139e0cf809904fa08c401384e7004203ec06f839d0109138e0998bdb082e2ecc03384e289cf170c50a819f220217a42ee8f9105d2139c6678c5b1ab6300c074906689cf189c31491010806026413e822d046608c42ee85e50aba41a40d9821b09ce15ec322817517dd1916313862908060b2462f8be318ae0fac29f8311165915ee880821b0aea190c5f7857b19a515d630f857514a1190e29f8d5117fe15ee1f58a390b4e28f22baca6b078e28da273c08f18d235a460786c91aae04141a9804307d603a4051801921fe1a22271c13317662f3c5d78b9f04ee010c1f580e9052b43ec051419f8c52187c31285c307c2067c37782f91a6e35042bf829519fa0e4c83a84e2852b109414a4499892e44341648cd8833f170c1f085e90bba0ba40cf8ce319da32ec6258cfb0592105c24a906702662edc07d806b0c52189c67880e917e2013424c83fd0776021224cc04d012a03ec055449599f6187c2f285dd19d215744578a5114de29ac24c84950c8a15ec2ba8f6489c734fc314861f0c4a142c69c84ff16bd0f86869808683df05940f743dd81e6030214ac29505f234da14ac6250c52142c14a911f1a7d0a5630f84970d320be46a084ff0afe2d7a110c13301e62f3a0cfc19f04e609c4662419f902e338a0b8c4ff09c104ce099865d218104ce0cf8fff033e05c407584e30cba0f841ee861f1f2e05c409980630bca17746378c7f18e6084413582950442157420d853f188e1fcc85643e1833e3ffc0b883e1033e138e145832905b604cc63a43e181d60f82215c913202e44221f0c19f07c23ffc0b8819f04ce0c940998c6f04d6433c63943e18cba0f740998c73190631bc1f0840b19090f8610881331906024c0b8819f00c60304856869109c631c43c0828f0d72420c19443dda07a05c609981710cba31da0b8c61f02e23e5c37742958c3e3e5c099819f00c6108c64a915500660d747e68c7b18e631fc637904100820ea4076821100f619e43c8868d018210346424171852a0f7414a8a1502e219740998c8d09c631cc6418c6f0126105c1f0819318850f8610880ed013204cc03180c10d221e0435c8c43059219940fc43dda1c2197427142cb91ae31a214ac133033e1e1c14a87d102e2067c7ff9129026631cc63780ed0422310c64481930592051c8024295833e3ffc3c38133190629841a9841302e204cc63980ed18de08446448063075e0e5438887910cf2053c03e417182660a540cf80630c3e170c1658c7718a6350404b81711fda00cc0838c2d027e0f7404882750afe34dc7cb83e11a661024210871b1a7234fc1d681951fb50f7616584e704fa338a165c5c3033e18a430f862708560b2c8708fff09c6026c1ee83e12232451a165c42b0266067c30f82cb0c86026c7cb83e118fe00cc0b846438596170c215819f1ffe04cc0cf8c7f09c601bc8b342cb8b8628542158133033e018c30f86430786026c1ee83e107c600d4019834b06ba3f3463d8c8d18de420402083a908360e6c38887130e321e443c9874b0e16197c35e837b06f21f1c09982950b1a1454031904118e206e483290ab0032083c1658443201d190e0cf85c3142a3ffc321465d833e3ffa321c3931f2204cc0318c8d18de320c271853f06a640741cd8c6d0e3206d4107874b0d7a07ea271c13321a910ae2e1842b0cba) (ReplayFast.packedGroup 6 0x10d23cec0770cf240fc850479b85a21e6637386da8d771aec7c481388f2f050c36847938c1a0ba2173d06102710b8617085e305cd1e4683683968f13041409c4295811a0a522d4c0670b51154603785508627104c189466d80d219b23c3c18720a111b6236846e8f0303bc8a1477f881e41e23bec0931a551dee13b90668ef301a4855477780b63e5232fc1870cbd15ee037857a8eeb061c8784771881a43da3b5c08d222d1da602d81e08ecf187c7c0407b80c601ea03bc06300ed01e6031807880fb018c03e41f980ce07e2051c08d014508960488224872f01a41cb43cd81260f321cac06907290e6e034839a873301a41cc420180ce08020fdc06703f507fe03381fe8273019409c413580ca04d209bc065026d04c603281308797024c1e5475b8f121d9a375c7890dd51d563c4875a8e2b1e6438a46cf8f321b3a331c7810cc51ce63c087388d671e04359471d8f223272384c7910e391c1e38487068df71c2437d46e58e121b92369c7090da51aa638486a88ea71d543a947418eaa1d0239ac7550e691a9e3aa86a68ec71dec3b8475d8ef61da23a6c77b0eb917463d285d08e971e943b546ff8f4a1d8a224c6ff08911d2637f87788e871bfc3a6473b8dfe1cea396c6ff0e591cbe3a587768e3f1dd43a446af8eea1aba386c7930e191ac63c986b08c471e84311471b8f3e188a38ac7970c451c463ce86228cdf1e6c31145d18efa1742224c72f0891006633780188cd719ac00c46678cce0062331c66300311c2e14382308da30414032903a8d9703dc02690308d9301b486e4229813208a21ecc09b07b102c604a80b0815b0254056420380da080a1edc09b07b50f7e04d83de840f01b4103420580da0812104c06d041108c604c823084570264115422d813208b2117c099045d12c630f84b08967187c25944b58c3e12d2257c61f095d0e8603783a0810701ac041408980d60222055c095015502a604a80a8815f025405745398bea14e2042c06b010918762f9861c82d7025c0b54169812e05a20b7c09702dd12de30f84b681030f0c04046c580a23dca105c06d04151af60998bda8d7304cc5eb46ad82662f4a34ec133179d1a660998bca8d2b04cc5e3469382662eea348c133176d1a3e0998bb28d1b04cc5d7467d82662e9a334c133174519960998b9e8cc304cc5d5464582662f0224ac59f0c8110ae33e87810dae0a9a1e8c24706fb1b841acc77b0da10d5e076904a868f0c0c12e433f8b46097214fc26d01e20cb414f42cb841a0a8a0f7c4f5089612d20e4c6310c7e0d02060c3470c660cfa040c0870bd21774215808705023f942f485dd05ca021c1408335064a033406980c70102021c1408335064a031c06980cd0c5217a42f286270bce03040f7804d201243bc04281510392044401b80ab06fa0ff20f7c08705020cd419280c70c8a0ada060c2c70596021c1408335064a067406390c10182024c0998bb317ae2edc20a827103720adc119822503de1b12165c08705020cd419280c701a603341658081a2021f1c010835707a202021abc133092a2eaa165c087059619940438cbb04f21982165c08705020cd419280c721820d5c15b82cb033a034c1ac86658afe19862e186688c8b18ac313826300a23e641e8c15113e90d660498c7119ee10541ac900902a2424a1acc62b0c4e098c5f880511f32039409d902486af04cc32242cb810e0a0419a8325033a036c06390c101820a4404983070c3e3124621890b18ca443420a82b70466198462582cb04e22a8c1128b730d8e1b2c19787810e961c0c35c87210f3208041e8877f0bfe0d5c1ac85d08cc3310c8808d2e8597024c62582cb04e216fc62f853b01e640041004087810e1d0c7ff80868cbf040409e81308c8b2edc2e1857f17b5190e019838e87c304cc5df418f8ae20bd2060c06500ce3122043c08721c2063c64183e102e231fc20983530c8643848208c77031205c463f806918e209cc63980f101821a443c08715065a0a3403686450376400c102464598e605c463f8069051a4384638904118da08d42a790c68c87063c04390e10b860f82271c1bb051a0fa6036854f040907f620584171ad1063e0c790b3010e05c4377418f831e34dc04390e119c6170c6a0857f02662f0407d806d0c5218943138d390d2a013404283bf1a7a143c1fe8d310a020f9458f418f831e021c870865e831f021c0c782f921c203cc678418f810e438482085c303fa063c17c83e889330e7c23843e9a1c2425413f806d19f633c420b83e919d219842aa820487d303ec034835301821a443c08715072a438403683a3074a02140298ce683fb438432141ef8f261a3c11080c0833f030434987750e9213820b8c4272169021e0b88c83033e31dc8948c730c5618941a290b318ee31bc04385e90bba07bc1e484e283df024c078818900ce0cb482b823303de31c404c8f6283df087c043417183de067c69b90b3198a07f40b843dd80d6014404241fd885204cc5e0806b22b2036406385bf0d1a1a520b8c185011e33fc078806704d634fc20a80c10d261dd43a4849702e234e20f7c625033e430c3228289013208c40de822d0466067c894818f011e07bc6678d071956019c106832d01e20fa47fb41ef833e191404c8289046206f40d98027004207bc06380db0b7e07f43328133176603c48518067065a)) (q (ReplayFast.packedGroup 6 0x25400e802d012e0cf43f3859b0b3221843fe81e50f9a227a70ccd83019e00b410182330136025404c80971c263a5c75a8ec11d5e3ac411f8ebb067a0cd43f38ebf0b363b0c16483eb1035360e04a8099012e0cec70c8d831d66385604a8097047208d470a4d838662357c6c18c689c330cc419d8233003a00b40f08e951102357c6c1c2f91a5d1fb60e881d70fd9355e10f8c509927026c04a840298d338640ba8e19012a02640b98df49103025404c81751c491f9e04d801d013200b404b86410bb2357c60784b518d222043f381d1043e324a634c095012e05945f2817d1829221e06780cd01360ca404348218cb6143a3e6c0a103a6383a3e0c4c308f21c6c337873518d11efe23d8fa88f7300ac178801d024a025404b87bf0f821ee440f82c109961b8c39a88870f9a026c21f882117a6069c411489797a620823dfc11902461efa3e6c14508bd1f0601582f1003a04943e687c0910f38e40ba8dec8f83033c016820305e21f04061801d2062033c0668099012e0ca444388971c85221e04b8d830592355c4434d839b06051c7424d5782ca392244bce3f05f238e23e0c0970f820b040b286db1c72392484b82c905f91f361788d570056007409284cf0f9a033c06683291c96225a3e6c0cf019a069c19487cd1c970c44697482b9056392c0b2888310ee026c04b812305821b6c7a8844b117212dc1888f6a9f23117c7bec2c10e6f1b9439b4eb39c2608fc75d4e95812a026404b8e0f1d6208dc7594e4b9d2a392c7e388009d2b392c41580cf005a025c7be82031002074474a4f7d84663abe00e802d03c1392e41588151c963df274aceaf05923a527c0cf5f059238e40be8e0a9efb0c0c04a8099100242640e581d504c616844504f71807601da7b5c4d71f613d8e3288d3c9ebf025404b8e4902fa38427a9cc0f04c53a062ce82609ca3087c4584e4b862222e270fc7110e9a149a70cc0950132025c709817d1c9535c641383111169221e4438311104135be1318d6d803a00b40f34c5398a6160a407c1651101203604d880d17a6203a698c8e10e0534be04a8d2f1a6135a637986e89a63025404b8d309acb19d43c74d618b22209a6afc02b003a04b26adc4d90935355e04d80971aab112c25a4d5182ea38aa6a6c03b00f2308c3b54d3f90e211e44474d3d8c0a187269cc17d02e6387a69bc30305620d22699c6050caa1872698ce5102fa3862697c17302ea37ea695c285037e0812693c27f1a21348e4be896f06e22582120cfbd0e2a09041624d1f8b22169c7ea41c78b22087c3ca909705f507160e281c70be1346e0488269068534460dd8204976f0d6c5db4d0f882e0d4c29f839a9a17024c20a871c9a0f051c09b4d0389f6139267fc19902d133f62ff864a99f73a041d98e7c8f471e8c3c14cf79ebe184a296c5150a590d7e02f835e99e30fac1f28dfc99db43647a64bff97fe0e52674ce05028e37b2673c06f08e5338e24b83ca99bb016c0954cdb8afe16da66cc099050e037a082c101020a37ba056c35b00b20fec05685a1071d335e032902299a7017c29b81e6855f0abc18185a3014a0982058c5390b3e16840584ccf81ba032c1028021010932e620f8cb89997061c8318136863f0664143831e8ea3130c3a88502998b03e40564cbf9f421c1265dc3111e9a3d4c3264cab83e63c0a437c5130a5104be32a8640825304bc00f81288df31be4353886f197632aa37cc6f918bd32ee265886e99730d8c1d0476f8eaa1dba1c8c5990c810e1e1c38023072132d6328864098b7132c047808d18b6317a2c3c58d0b0d0bfe18582fe9957023c0468c569943183423a4c9d8cb6141264cc6570a1d0b4e18682d299231e143798c5e9917041c0b44c898dea3e841604c858c1a0b8a63dc60d08dd31de26c849c98e70a1c1924c6d8cb219023a8c74f0ea2193c634c4a108be17343084c658a42147c01b4c63889612c262fc08f01220c025fcc2ab17f1310e25e8c4298b71be43538c5782460602629c7630e2131463ca90970601312e0de822a8b0f024c0488586989343643084c478dea128430845878a2a161a621c43f093d310614390b0986f007c0f04c3389a212d2616c059015530a65f9915306ba3dd2609c05b03cd1aae1cb86ab00f5303e2fa81e6980701041d4839717ff1aac03c4bf7809a02aa5f8c02514192fbe278844b095d14362d18404895712ac0b545078a1a18c42834be785020adc19c8fa697c703ec5edc0531ee12f5e0c982c902612f4e22584cf09d212ba5e7c0e9008a0fc40514bcba0d61a7a5e3c2570c812f061b383650be12efe26983fc977706d460f867303f12ede1dc83a09767103c38e47d180b61f425d7c33b0c812eae1db8079174f1a0c3968438926f03ec0278936922709c40dc809100ce41cc854891297470a0c15b43cf88220f3a5cfc19d14ad2dce280843296d70d341ca4a618a760e821afc35f0719295e1478f7c946f0afc7de8703065d285685086679f12199a19bc3370c8127d638e86970cf2440c4fa4a09876e01f24fac07b00120e5249bc1512061248e01381e0922707e4163831e9217422c03d48d7884e22be1ad83a084bf063408290a084b7097c31e825a902f0d6c1dc838c8fe71c8c21947d18ed200c409647c78a6e0e323d2c32b05e90d861ad838c86bf0d841af85f08f433fbc368479f8822) (ReplayFast.packedGroup 6 0x307c0da86790cf640fc3588775026e076c00682c904661e1c79e827104523c8227ac501071601ac0378dde871710c4217842d07560eb41c586590b8213d43bd882500da01ac6db48258896123c0358825095a37a467a8de0904b0354069806f00d637ac23a853f0c1a18241938dd5104933d61a98d0f19ea0f2a6cdc30b1f811dee218842d07560eb41c586310cb2170427a8c6301a60354036806b1b3236dc7218d9f0c1a1dec1938dd28fab185c2c890d889eb035c069806d00d6018401484f51b72366c6f582790faa3684047818d0d2e440c8a98d0f1bc50e2e1d283ad075601ac1c58dda9b8f0d4c1e54bf1831a40923eac0d317e10e2e014801b07460e3429b855f0bea0e241c583ad0756371c06b80d300da01ac6f38d991b6e372c6d58e4309ea183426886411d96374c16488250faa394410685c31b813b2e06a80d306620c9a6e3c0d701a601ac30f84f50d7135e60ea82be9aeb42f430b45358a6a35cc0ba8d788a6b05f40b98d74871700a400d859b0a6a0e2a355cebf1b8d005e00b80070d553b0e1f1838e848316541204ec182462102743c3ad07663a1a6c2cd87074a361240ec81d0fc53afe1d683b31e553af633c902907293aee0f38eb58b4219026f3c06f00d6379c1d68f489d6701bc1d681431d553ac62b288489d5f15ac1c64c03869a300a419c1d510653aa6037806d00d636cc74bced904263bfa74ac5710fb93a06106820f1b813946037806b1bd214fc6ef4e4fa0aa0a8a721c0d701a601bc72184f49c9b08440a68e5e9b2336440a08d7e90db01b4035886d1b1e053471e486d80da01ac0a381411af9207643681f31039392e67380d701a601bc27a86051c87112c2384d939b26053c6c981431d51364e0358dcb028a364a720c13d1b2538fe0a181491c811aee35d82009c73009400d812a9bab01ac6cd82c91ba938ae3a984c70a05384e1868fb1065e1c1c3d74e0b8202335a6b8c24b056d201608c88049ac308441078ee09aaf1f7440c81f31091354631c8f529a7f19fc38b83ad072a002403c4bef84d616a2336c66d03f5242e1a683a7072922d60da88a584f207ea450c433112f242c3934893809a03dc041488f9f0e0e82443c427074122062aa8d1090fb0d741ec487b821604b2390c3cd0b6a1cbc3904789831a1e22438c065032a0d0a430c4ad1ed9217e138820090bb064c09c485b89a20f545f7485381ee0212366c2250d9a1d242da482b914a16d2411c5f108460dac1ed481f82be0f0c259481b8e961b6a407c119024623ea402c1230f7920060368205005a037a3dcc60d0be11ed632d8f8e8ed3013c7ec46a98a2a149a333c5cd1f21190e22584af197211d2090c01f0c85045e77c8f090afe3c42045c769022e196c69e811701161da440a824510ca02847288095013238aa08bc08b024221dc08b88930986205404d80950b36100c268888302ca217c45843c58622071a08bc7690116048408b856d1002219443b8815005e007401688a1071e07941bb81d31dd1045e4328877112600bc00e811710a509060e9852e843b059475e41c986a64082090c7691a65045e1c4842f06de3cba045c09b100a09040e48823112e207c2658d610f6a02540458099012e059431187950d521cf46218245103602841e28e131c16060410e8121022e199c32f424589a638e20e4c8050ed2072412287b9101e133471c885a901f071c188887a8f73087c2c880950132132c6a88c50848b21c440287690392026c04a8097099638e443085970142385c40784b3116a35c412241c98ed22014120882b099e134c3dc821f0b2212e40e3862318a20c1c36981c910b91ee640282410ed220ac26984cf10c2203c3dc482b897220ac268887d02ca223c42fc5911aad20ae3b4885f0142025404c80971c56220470b42418482207c12088050ed220aa122c4d720fd07260e480a105220912415c5fd098e13dc04a8099012e20ac38a87850c2234fc10f8d511d7920ae2c88870848320143b4824090171c543c286168483131c23c880b0e6a0254015801d024604b422f85cd0c2237e4120878490171e3438d8f4d1ac120163b4880b012a00ac00e8097025a048c3e9ce4f02ea37e23dcc09b012a025c70b8ecb07d63b323b4c7b910561da470a8805019e00b410188870fa538e62cd8c929abf17f486d47d38bfa1f4c405480d8f0a184a3e9c7d3003a00b404b8d5f1c7211e440681e102ca048c7af8e4d041a391a71cc1231a5f0b04372878f0c21221e70a80cf066a00b410188051abe221a634c095003a026401681e704c5221e6348d2f05f2221a6b6c0950132098412d85a11ad938962948e198e9a1b8270ac303012a02641588e809b07046416044998c121262452c72f0685209e0ba8df08ed31da46af8c688fdb05940508e128f9b0c447aa47698f9a1ee441580cf005a080c10f8769066a209c3f68d5f110f025404b8f811a5d1da610f87cd0f7220ac067802d040608cc00e88811c2a3a540f28769104e1ff47af81f30abe2292440c21f0fdb12e4413880f0bfa133c2688d3f10c2165c62447e78dbe0afa3e6c7b9105608cc443801d005a20840f08d830f9a386432c87e70b321fb44404e19843e1ff40e88e1890bb059442e4e19904e17f469f88e18c22227e47087848f9b360c119801d005a386410f87cd1c2a078474a47cd8466))) (q (q (ReplayFast.packedGroup 6 0x3eac17d4fa3861627fc7d182faa017108c1448231006a454a7eacfd50f51402623c847d15dd400e7d6864aa00312847db4cfb99f636027ffc6db057d367e6cf87849ff3113c2f84ff789b21e8a7f9c58d155132d62f98cb49fe3008c0f34fed8cae142a7f4c5d30c813f9e23c8464825f17cc0974fe586023eac15f45898a32169c2c44fe382463f8685e8f4c9fb70e140ef85389fab12844ff4fcf8562365a7e6c71520153f1e09182c0999701946654fc388ee11e457c4fa988ee11e457f4f618bf23d827d3c12305893e560d388dc9f23048c232873705893d2603088409dff03240638231006205a2764c50109fe35aa755c2f51a49228607788a08e43105c3904cbb8c0232ea710c0ef1c41354631a8d509a7f03bc69f4dc1889631ea69bc0f5054d340e2078d02862703bc1894c958b1a3aaa52bc09514ad31de0218f488f7f12f43df44bb897631da3bfc0f30efd1df6209877c8ef309d43bc41c183823b22646c05f1b810f2e20583ca9907066c6d04bef81f22fba63fc6591a6d14b62c6852c98e30c347d8465f80ca197a2bdc0fb0af51dae071876a8ecf04cc3b34c6f811e187c0498c831f2e31fc0488c7121c231bc64a8c8d0bca177477f45d78a96175a7c7c6531a79214e02688529f0f0bc469944ab833612aa7c0c53f002d3dae214828901bd3bfe29f855d0df13b8e0dd82029da713a42824ed183a616544374ecf84fe0822765c031003e079a764c2d9040d3b1e0dd82069d7300441ca4eaf8f1a3f0a336cfef00f10a7e11a829e802f005c336485f8372217a756c05b02593aae1bb852c91ef130447b4e9982462b5274bc60d05c939661bb837312bd295e03580f714ad38861db90f49bd3404409b4dd3836a09dc0fc4bf781ee2fda6e0c24b1b3b14dc0de81e49917066c64540e981d2104414a4d978cb217221e5c34f07ca0f2a67ac54d110d248e74b82111245175e2ef85d70bca17ac7e28c7d84fe08125f7c24f178f0164054470d87620fc402280e9081a0d34485871320de1c34393837908f610ca452c34d081a2f3c3448895a0de0e52293c5930a4d0d5e29f88a480c301841ab8895075e0eb4756489580d636641d58d9688bb12f421f845c8f8f06d45f747b1830e1ec23e1c1e10a710e2e163831e80c30e8c1c5835700c20eb41d783a91d963d0a3a8c17d02e638821c5c38b00c21d4409f811300d6392c0aa87c8871701841ab83ad07520ebc1d1806f1e8611cc26b8cf500da3c743e3889480c30d5c03083a7075601ac6ec875107460e2c3e1802900363aba3e1c12310e50e2e030806b0ea20504089847d02aa1ef2030c35700d601842068de480c32f1c0358751022605540368db700c20b1c1648dd300d61d44089815506ae0e8c6f283a50716376c3e18eab1dfe143a3d8c0f119ad01863d8818700d604040308c7d207203cc6f24c7d80da01ac6db826b04f237042e18de8978f04f43a84867830e0fee08090a0871713dc1c543578ea2034c037802502e60d5c0b48ed286af0094069875110ce0ecc0b48173029203ac037806b0d2a03140368061003631f427a8eb91d923a6476780ab030e0fe41fa83fb1da22f1c049840b1d8e0d5c135904c9b2b0c2c3d14923841e3b8a434c01b1245219e4338750871713fc1c5486780de01ac6ef886708ee01ac0378d950282044c069802502aa05cc3e18d9d1cb211ca433c06b00de034c012886910ce28346ce486790d20594433486980de11cc2748e4b10d2120c4394f5f81a600940b44f538b22312223ac60908e93d2611f80a2978f03540628baf056e171c5e34baf867a2eba21bc6970e5a10da79ec1b503f13cae10f8f4a9e431b9416247518ea2135c6734eff81aa034c32d83269d9b03b4108826b1d671c7466b8679000a01da3a8c3a30ea23b3475983ad07520ebc77f8eab1e853bfe64c87509dd706e42d44ee98b2a075c770c2c50a5f38642974eb38ea23b3432b83a300de3b841da83b71d663cfa770c06f07463d1c1d98eb31e813b66138907a9777083c5dd4ecd8ea20e8c037806b1d9a377c6ee83b11d96375a766c06b07463b346f283a51d96376a766c06b07460eac1d38dd91d97195c75947a38f4627fa759c50f1d5700a400d84d30711398685481fa97df08345f74e5989d2283272ac06f0ddd020604086989c3b083c77548959c3a3bda3a8c7511c96224468a88949ca308cc19583049c5739540ba8dfe9c3b083c3f44deb9c0a05d472c4de78e2e41bc7c49073001a42823a8c4f70ea1378e28a858d0a51372e2f585df08e11d463a88dca9bc306b441c4dcb8716392c0358dcb1bc936862568a0c8ea30e2c6d083af19ea1d42609c5130a4d1d466d083af07521d441c58e4b00da009c7a18de10a6e304a6f0c7ff1bab3bdc1078f1c9b43392c6d08dcb890611dc4394db985821b6c7a883111f6136861c5806f1e8d367e7de82c48ea30e2c0378e8f07160ebc1d183a91d1601b47388e4b0f8e398410787509a1f061c6f64cf58c2e38ac3c647e387523cba3e3c02900361f1a3a8c7ff0ea21f8a412c025003604b227ac17d02e638721c5c4f5076e3acc1c543918bea0e422e0c1431c8910c61fc8bc6885b17e4324438b89ea0ecc1db838b085a10c41d185c08ef70b2413b8cca8b8301bc014801b1e820e340378eab030e01b478d80270a4a14dc77a820f007e) (ReplayFast.packedGroup 6 0x460c2374ff9a2e63fe28cfc5e10bc604428ceca7f0b4e2a028cdc60d08e1446e2f685df05c5443e887911a8b7b16f41184a7594ea2b128cccf03041e370a897cbf3010d400e2908d989e3f18348974edda2d61722720c26304ca0aac1184e3f8616400c15f4243843e090a717c4e918c5206e71f8e411b01160e10f90fd1036160a0f4c69303d21992716c21b05f534c61858d309b3316646cc4e279c4e3c7c71782391dc9389e7138235047e38b2713ce27046e3b728cbc30b05f9465606180cf056d464e13e822c8f73112c3dc47cf81ba1f3a8c8c21f05f5404e06c9012974745ac5d147cf81960ada0f4c1e90f9e08dc3484c37806230da6ccc021006a423a2e0cd990b82362a8c7d0a1001a1c728c6c2b104c9366609e81491b31462e32c82b104ba1c2c1a251898afe08928aad155010d46061b483d8a21f443c2419180a30f390c6734c859d2e32141458204a30b0a3c2df5183884a0e828bdd17b141d0b4e30082d294eb0c2453a4d319a62445a3ccc2bf0f320b4a8c0ca23144a11e4516510d92d6260c23b89989b7b182c8b985f09b470c2c88647218afe1c8249ec311061624f26b0cdbd1b46358476b517f86162a628bec98508ba264268fc30b1a3d45ee10f8b9a9ff318347fc5179939211e44e35177a21231228b9c2b922e53dee03680d51ef545d64e789fd08ee27aa8b5c0c9019616fa6ded16b1b7945ce15d8036a2e30a341025133a26623942438ad2a267120423c88e69d9b019c766510d8622287a23dc47b221a44cc5a1516da2de05728b5c213041a36b288ed16d22d644728b7c15505ed446e88d8a48a22b44545418a9908ee2aba88ad11508fa11e453d516d96062d6423b8b86a2d711f423c8af29b7b3bf46b08dbca2d30c4450951678dd61ea28b2c109021617c2807c2bf0616403a7d6cfad2031458e0f98f9c9fab26640f98b7e9ef7034c19282e096373f5421644bf963612fa614c01b005201ac037838f07810f4e7bd8c2907a63dfa297c52f057d45860eb90f690130184404515f8192031c19345818a2a16028aec4231991456e26b8c70a2b30a0419350ab83ae42aa894d1290f291b4e3698248a2af194c2874fed89ae3fb233bc4d70ced454632c8344a29f16540eb87e68a5b14b43f3514d8b36101a8a5c5950b1a282a6adc73d1ab545262ca858d13d11cde39b8462a28b44a436d4cc98136332285ac1d721693d5e2e68f56a28704fc75350f9a1f2329c1e5514198e23eb67d682bea27f166c65a513d8a2a160a89dc1d5212544e6177861c8da71b4c3b0513783ae424a7c2c1f30a85276e0e889648eab1d544ed4c959f0a325289ac055025544ce2428adaa26310845f9512f889a17c2895c3c306da0ff2894c73d09351efe08e8f7d0f7d449e38a87a70c91449621083da961b2c342cb858f13d12c36586859113a5356e21f8f56963f008401a838893f710fc6ad49d793f6163c2c889d693f72c7c2cb89fa9d5f1cd4757447b88f64432891c47908fa1204473512192d607444e7511f8bfa17ec522447b88f611fc578511d968a120c56e511b94be11dc51651198bfa0b4288ad1151521445e14c832ea22b120c53b510f948211f4512510d922a23b423b89008f7701843dd4fe789863f9a885cfd70a7144262fc85fd0bf629ba115c27d0455441e7d682c0a203173424f502f80ca40ba87fd0ff0b1e16444ee50ff9416165c59750fd83a20afa87dc35d07bd43de44f89fea137075c2ca909aa1eb075c0ea8930a1e3075c0ea8938a1db131c2608b60a1d710bc2814b2d8bf217ec59650e583a2264a712ce250589437e07887c6963b131c2668b1ca1bb0c347b450d5967a278c768897a897f2cec25f8b109f9f163c2c68b0886d716645f983df08463f3c1b550d383ae42ea868c59d1f9d433e26084c716653eee7dd8612a19b169414885c8a1930c3451b4cf78b1a33dc35450c78b2a1c52493c1d703aa249a861cf850d511f0609187c0963712f42648b1aa183017c1c650bf8b4e17fc32450bd88f229623e1c4cb0f8514162698504a17707444be50b99efa119285ac1d5127542ce01086c8a1631b843a6886ea15f180c2e850ad898e2cfa855c1d51259429e08c88f8a14b112c650452d8a2a180415f86e10db61d342e884550a593d3644f8f4ca13f04a460c509d83a20b1284dc513212b389415f5093a1261b8415f50938a2a1d3429450918b4a1722790c1d7057d2c9679086228f87421c5be47558b1a1f0a293c58d0a4d0dae01a802306d5149e1bb85150cde1d5429349db964a16542c989da964b28042cb8b248f8716442c789d886d70dac1ae87c2a11f14e42b68388a10f11e4824508380c22062583c4cb098e1334583508180ae02aa83fc4cd161d41ee2668a84a0f3133458650778b1a3f3283ac29104b941b623c9046a0d7163c2c68b1ca0d3163c2c68b26a0cf17ec30950658bf63f22831c1cb057d417e0af8c62a0bb108c2e4505383aa21ba828c1231f91412e31186e51f8d412609190478cce34ba822c363083e0f6a820c4230b7d40f62c68714a077075481bc5150b1a40d67c28528921f06b40d2890ea003400437a5025860604ba811c06110a940860308850905b0184416501f8be6194c320501d889a00da80dc2f719354066300830d0c95405e304855c901b14642fd8323101940560918d14a01f)) (q (ReplayFast.packedGroup 6 0x34ec16d8cd49d5717cc7555213822201c4158848b02aa3dfe2f982f7184d2f5609188be975703bc5d54111803e04442bd92189793122c60e411182222f325d4cbd109162e82088c2b10566007c9218bbd174a0b1c2fa8ecb175a04ec07f80330be604441d1838d0ae6170c0c38131178614ec5ec869f074a401c5e28555176209e40da820082230ac45de82c70566007c921813b01fe04440838ba51752063409886a10e5a2f225dec5f305ea2ef25e4cbc901e610ec2808bd0979300cc00f85f51791044607985f51d962eb4159801f00662f542e18bd908220444392843517930f8c1c78bc307e202ac5ce411197b22e8401985db0bb208cc83e817d173a093c5da8275036e08942bf8bc91efe12b40884bd597422f543bf872720c2484a921d031247d49066958d2704c548fe2f982f71779354601a80231aa147f602c91fca47b18dc2fa838700be100c1ae838ca477101c5fd8d43208a1dac1f58d44a47304ec09482f70292309a91bc0ef23be2ffc6514cdb84ea336a91accd70f2248ce00a8394894b066c2528ffca46304340b4522f94960c2454d522d924e255a915c0fb23ab014c04244a381f602221f9c3f3094647528fac4cb099a2c2a6f5c12323e91fb610f80950132025c3f647518ea237aa259c4d10965391e04a80990c5e18cc131423984e634fa11bc239046e397a413c8271c8d072620981c8a18b41bc7344e2ba18a0afa27ac4f51c5548a683783969b3f07546cf89fe857b00d401982bca277163c26687149feb163489d4451806611446198ff5095d489e2638a90a44b18848f75223898e130454e522184c603e4055521f822a0b0290ec4c70e29484e245886718c1308e611876a994b0eb465248d38246234a045c6390c6a026404a82610115483e1ce8470a41b164c84a51f381de03b468450f58bfa4232872d0f521ca27da245d1f30226122c0aa50d3a1a617d4907892ca1a717d4869448b8246484424585d30bb211c41de8853241a140439dc17d1809122e8f9813b243a311443386a10e76484c1d1848b0a0232b290ec5f500a2079c0de81e3242a486290dc5f500a2079c0de81e30c7218d442986c504c148662e985d908e1485e23892158c7218d41de857b10a60982909c85302fa2fa2908c6370c5a143a907c1d513c948362fa8b3d03aa25ea8f9c11923e617cc905c123120147ce8f98123117e47dc48151f38bea203a224c59523e500661a88449003148261da83b71a8d07ee13581fa95a7048c569520787ea0e3a70fc5131c3d48160778bfea4070f8c09050c38b1a430a900c12316853f0e5a58fc316f547fe23e91fe95ab2bac7e18ad4a3ff120c59e51fd8bea0d828fdc12316a132ee0248cba9a6f03d469b460b8c160ba28fcc21f060147de0ea90f69f0b180c7c25075820e320a7a5c3091e960cbc10d9074a3eb132c7c151f383ae42528f8cda9075e3bca8f7c1d521293fe67fc80369acb0c442fe8fa51aca27fa8c0c44b230147b626c842ca3d7133c50651e98c7618fc1304f9386220bea073c23f01ce3e4a8f3c6d70545385e083810b096138460be8e16957f05f40b98e1083ff09dc0ff4a1b957e0c4450d4f8188363e028f2c18901e61a5a7d9c2890461222e30181f311153d5e7a583091f65192626c8f510e7a3d5c32451e389961c5270dc17302fa386a724ce491be5394e0ba8e529c9305d47244e1782e6385a8f0c1d503a226da427c57f109d477e01f8078a3bb082410282df1f89476e0188124a3b3017409251d7884212b443e51d5884221f28e9c1bf07d1474627080ff091e28328e7c54b0be119860b686609feb066c0b44d3784de3fd469b51cd837e0a1410151cb809e04aa8e4c5d71a4e14e25b9c3ab16e50b56032806705a90d1e2ce8346a38f0a341045095a11a172c84a51c58246470e2659046a38303b4727807aa37f102c21a51bd88420f623d5c75d0f5546ee2278470a373130438a51b7899a3f328a8c303056245423ccc6010f3141a68348b8f0b262cba166c063059944f62aa8bb687f706541fd4e83881a242a734c41306a60e526f0c195027132ee1a683a7191311641bc48b781da01ea336c0eb0cbe00f433648918cfe01e2444cc8905f9130e261906c90e737843f4482585ea3ca23dec30905f91ede2c98f82890f1fa4412848719ce135c30688430f6e1ef43e584791975210e0358025003620a60968154890f1fa4412806b004a006c09d848702561702412c60510e62094302860d0c1222a40918829116e0354069806f00da0ca416083110db639a47418f510a7e33f2232c4cb08c91fa63f48889112201842b8884291170c24168488980c2210c2b68889227a222c8dac5fb0c2646ce3c291b19f7a35e289ec0610ace210a754c291039608347545139a11601e269bc26f1a6d219e09e8866a19f134c8ab45818b1a160281cc58d22793f6e26590ce9c9b168c7ed46a98b1a1aa252bc19d14ad31de0738c769c5f133c7174de78c0e194c89c477b80ce1dea69fc06520711e460328de68803083c72643ff880218ec1ff43578a7e1e441ab4bff8766010403c4775828634fc1d68f890eea00540028bfea35f023c5f851ad823234ba8d5c4e92013402456c848316810aa61328263055208c28d4c4d91f61469e0298fd8a34b025404d8404896b025c04d84b4a34732e41fe51a188e2) (q (ReplayFast.packedGroup 6 0x55434492410aaa11c2080c93702ba0ac42f982f502020b6c615806d0ba617642378471084a04440cd8c1502ea2f7412782f91841040649b85f305620bdc09d815d05ea0b6c036848b18c21adc69d81870202197c12788530d4233cc1d1872d05f2321c6b180f30efe08e463c8d6a82bb04840ae8bb119aa330449b8bc887bf17cc17b83de82bb057490c467b881a14041d5843882bb057409085f3056219ec17b813b0d622e945ce808d01ca2f342e18bd904f21b0a358c15d0cf624dc358473b80460e82358c6b70d621cec2458c108e77019c119818709162f742e18be30af630fc617803904f20fc407446b7980e05f461d467b824218dc2e985db05660ac42ce82e5177a2fd40be8c27009e02146928c99077634842038d170a020fc4519415d82ba093c09085d30bb60ac417286b71779057633d824f0b86057409085f305620bdc39d86b78d6e486239dc13b174a2ed45e6809101e61b0e2088cca8d6f013490a467b8b86093c09085d30bb22f64026921682bb09c413c8cf882430ac42f9812105ee057403880b50d12055211cc091047119ce2088baa8243057405a82b1024244d41efcf7f09163492090c0eb024205741278cdf036e018c09d83df041e33042e1806d1a4234b420886730cf2477c5ff83a3075a19ec68b467384ea024411986c30e3a08940c1818b0afe044469484211a390f7e09d80eb0242057401f80b5056601dc341872d07be0f8c3398d1717e63474690840b086a0e8c1d6867ba3fa3462339c5c31a4234b41d9879e87bf18dc2ec8c2d0156345c0118d2107660f7c3908d1c82bb048401f82b10ce61adc077876b00f219e481f815d17ea17cc17a82c717fa2f820aec6b701de19cc090803f0ed601e433d868700e20ac41198d4d179e0f8c1f5873b02ba0ac43b5867304661adc0778121007e01e433d8687179e19e481f80b50be60bd4163817d17da04b402e8c5517fb061c09b4bed8ed619cc11986b701de35341f583e3024200fc03c867b0d0e2f3c05a86370bb230bc61a835d07bd05762fa8d171a3a0d741c7805d02b91dae15885f324711cee094817d1efd1ade2f982b10d6e04ec17b8d208d6f19cc05a82330d6204b4011805d180a038c6a683e30c6e17641ef8ca48d631cec61c4673824217d42f982330746170c2b9853b0ce630146b386b119a215546a783af1ac51ac607183a3007e17d410781b5116a1adc81986870d6219e43b581db183e0f8c08c837102760e1c0948c2e8ce717cc2fa83a30ae6170c09082b101de0edc1d6867317da2ff409d82f71a492ff62f985f50ae6307c66a85551aa52fb61db83b3074617d4119867b0d0e1dac1f183871a9119ce29d8c67181a2ff409d855517da083c60f8673116932ce0718d4c994b351c1f68d5898cf17cc17b8bf487bf0f6c89283df01b605a42584c098be6406a5fdc34f0f412fce02c85f517e51e861f287210afe1b463928ca70799048607585f50be6167409086d10746170c2b987a104aa328c65691fd19491e863d08be5995a0edc65847a1874618dc119824b247a351c2038ce51a960eb413a8d43247615548228685198e351436181b923111b4609080b50bea0aac15882330f4232b46a390ef0496017c3688c051aa23b0c6a647a1824202d43d08c6717ca2fec0be8ead185d2f962fa805f03ce009c1258d51071e0f8c05a82b104661b447568d4d17ba00f403c86830e5a30240b98be498131dfc21a8c0918f310240cd811098cf328c5f4817d1832300602e812c8f4304842fa8255194601643d08bf386ba481a3d0c12104aa328c02c82b10f4202d46548bf300f200f40968c1897e7102c341872d1c4232c2090c2b10082048412a8cad07661e8403c908b0d061c9c5f9872119512fce12a8cad016a1cb43bf8cb3084230045f980a7025a320c60c817318d530062568c0118d51e862f987a0980305cc60c868980aa04b2090c2b100820db405a86370b3a101c0908c0517d20ecc12586d11aa201e4341872d0efe302434484290e4230041ec84ad17ca05cc7568bdc8e430f948df4689981a1044892843507ca3002090c0b50bea17cc15882330d120e8c1d983a90ae6170c6568d671a9e14ec1258cef04ea41140908d588d1301042f98721195a2f3c344908b00f21e8609d901a8e43010436880790cf605f43438ead179e30e2368c13b029233747bf4121869e0fb439041118bea18e4159859d17f2302c04a8d6e816b17d42f982b11d96044405a810724260bdc17a813b058e04846588c4518d61b443508f890e5a19fc65680eb0bea0edc2809237240610ea090c11101d617d46338121003e00cc1c685f30562484c17b83a307c60bd4163813b022203fc3d091df0cf21a0c81f872d026a3174280843a98cf044415885f324260bd416380b505ee04ec08380eb0f42319c63c8c550da23e2433f920923bd319e15885f324260bd416382f70276044407f87a1076a477c33c8683207e1cb409a85c318ba319c2088e208f430ac42f9921305ea0b1c17b813b016a041c0888c87248a31843d091dea42702d4088807102b604a205ac2b10be602d417b92131a4902d609d9213022201c42fa8ecb01fe0ac4658803f1d560b1c0ac8c61016a04c47c4867f248a01e40778d62a48b0444019801f0bea0e8c1c68d4924870ecc6b140b5858e02ec05a81931776) (ReplayFast.packedGroup 6 0x1976674829f1be6019c0c1904f011e37bc0cc865c838b0714118465d97b237ea1ccc2c91bf50e5e0c1819917b637b216fc1991c2237b214fc3991bda0a7c70483971ae60b7c6748c02872f37b438b8396873730146fd43978de20b1c14f8e091bda031c06c865d1bfe0e5c29d8205006a0e6a32ec0d90cba1e762aa820485bf37b41cc818301b235cc67480eb1c0a341c7c4867f00fa01dc1d7803f1bfe22046f8429f8f3a031c010829f05be40c214fcd731bda050c14f4bdb820a428216fc6f117be2f740ab82d905be2f6c5e08cce97b7055c09d8ded08e637fc37882db17b606fc695879d0a760e5c7044bdb833637bc6fd82f91be91bc68e68df50de206740cd8dfb05f237ba378c0d90406197423943999bda2f6c3788d7319d20e625edc0c701b2080c0108bdb027640c46748d7297b70364104855501b208242a78dff01b2080c01080c7073202148e68df50122060c704841b04ea0e8c6ed46f18de214ec2a785551c1237fc1cb8717828a38121cbc0c717b637f41638e0308360d3407983a51d220e5c6fd8717033206747c481051bc2381a378c0c701b208141048021006a0b1c818813b07372f6c6678e051bfa37fc7018bfd1f163a0a1ccc0d9073208246f68df905b61bc21cccded0a9e38242aa8dff083635cc1cc80d9040606ec6f88df90736159417a439b9ae637e41098df7066a1bc21cccdff1c1214ec0c182c7026e1a848818399073601cc00880151a7e09ec13a8c0d1bf51e7606c83e8853f35cc0c181bb1be200fc755829f1bf606646f6810501d61e7214fc1bf1bea35cc0dd8eab1be200fc07580770d021b6414f8d669d5737c41098d6698070b1c8e68df504ea024406c8203037637c401082090306031c60180850cba0e8c6ff841b1bb748d4665c0f31c05300e6b987870836376a378cd7301d637ec0c180d900c6300c1638ee3239a08246f88df50aaa153c6ff8e09083633bc84586f123bd300e6b980eb1bf603645ef8bdd180637c41098df70b86382413d8e911bfe15541028d2b1bea24dc0488e07083a332a748c18304f6106c3c88ccb012200446fa839b0a7634aa601cd7301d603640dd88811a2237fc29d854f1c12106c6018cd31bf938463cb8dee9bcb47340488df49bb715546ff4c0d981a37d26ccc53b1fd535be33d872d0d4135ae205834f0799242e206872720de242a6b3c5c31bed1e26704841101ea14ec133839f1bda01940c98d591be60a146fa8d1b0e5e16d42dc857f0c8e380470387891f2d35660c9806505921aec83990592152004c10046bb801a003c35d4d5385161de46f947899aa613a46f6853b095a37bc3c48df7020a381404882670aca11ec09d87b08f13099c13f82811be637ec0dc82c9040240443c44d539c12106c20e84171bfe381c7008e05073e3e5c2748565223a16b48d582a395fe2e0c23b8b54846b09a411a82a29aa33fbc6574d4f881e41c26a6c06f084a067477f8cd89a8701446f8820d1bee03ec03380531bfa008c67a8e0904f2380c6f68187011204ec70280f31a860ec428084111c02107c65c8609235e37bc6a5843307c621848c0846e9a971c9c3919061231d350e205809301e60ef45ed80851bfa33c40118cf51c12333c6f9806704f238146f685010762061c7b74ccf877a155466783a09a5b007404d80c31c02021470183bd19ca37fa694c06b01f6037a68ec18904da1c7267cc1691bdd33be048827320e5339661080f3218a3376393867b1c0932962e18e08990f099c134826b04de37d46f991d31c1131e621484231c0e3804049818b20e641bc6108e6898cf37dc10980f504de34ac15182351be930fe19a8df8986b1044704465d8cba032c1de80350aaa0e82615c0ef00f5309e07a843898430eac70242cb846a0b2a3b9c7791be603d43b9906f0e5e106c03486cd0a7634ac6888df50516346c60fcdfb182b064c6f646cd875a178620d83988abb42cc042436984ea1b32192c27d0bde43846f985eb0bc20da406d8423083e10847048dff0aba381c29f83251bf6191c1748a1a86d30da42259152981b4734602c2db1bf12fd60488eea97e70b1c5f6cdf517d30c7c6f747798a7e106c07a8e050cf60eac3bc87268b5303d413c821104530eb47c041b384d6019c2d49085036606e411982291be92f8607e8189173e37ea5eccded19d244b25e7c32d1bf51de683783988de30ebc7024357883614fc0dc809104f2019c1ab839704221c648378df7200e1de416380eb20e606243788dfa97930ee467a4bb5976a376c1d68f42976b0e941d48de488f711ec89991230912120c47c49df8b2a164c4ef47d39c221f4a5d2c30b156d29be1858a929437286c1848a6e973b29a41848ab894eb0c2c1888a18942f0c2c50d493788ce11a47e248c99b4629d244bcda3061645a423c8311142d1e7e54d8ab108f22b123b5ccad19460fc45f446c3889611ba35bc40f17551ac60918a988cbf048c48143df8232048c464438f99e23a2a090c1211d220fb4701412187e20f94700411181de225c3904101806a070c6cc838e816b048405a82b102020b1c5de815d022108e62798f6c82230ac42f98101058e0bd4613848b1d55040605a82b10202044411c91cb07bd08e60808111016a055c0aec04f0259044609082b102b648fa080c15d016a174c31c85f30bb20ac42ce82f70202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c6fd8193050a37d40488dd2830702dc6f7810f0066007c012802b00622f7c5ee8203040a152c6de4139806202442ad40b782be467c8dd80079bda061c6f68007073e37cc6fc82c91bf602dc6b98183027214ec163839b01060a1c0d9877b1bed06ce1cd80f1030604e429d80b71ae608445fa8df51bda001c1648dfb058e06cc2ab808f06562fa22abc0f103660a9c0078e610dad0a1e14082871bee37d4078821117e90e7e2aa8138816f04e41cf80b70066007c14f808501963e34227846e830704e42a68d4d1c1104e6701803302720e841d18ded01e6155c70385751ae633a40c180bd031a37bc1dc8dfd17fe1a0c396843507c621840904673808203cc08884351c020f8c4304183806615d46b98ce901e637b407f90a103063e24208867f1c122ffc5e48dfc8aeb00cc09c8d988aaf03cc019813907420e8c6f680650736065420787171a961dfa0c1c03302720e841d18ded073603fc67490a119ae3e240018890827337b41cd80ff0812109420f8e071c02380c0ca809301e604d666b80b78e2e37b2003cded073603fc0038409084a107c7038e011c0606540498574800f380c01980b7074214ec6f6839b01e604e47038e050ab235cc2ab813519d20edc6fb869f1f12060c803867f1be601e400382008ab3051414f45579c0a0e6c09a869f1f1233a480383b70cfe0b9c6b78df2827303cc01980b7074214ec2278ded073603fc5ef8bdd032a103c82c808f0d7637bc6f9810d0aad02de09c8f890cfe19cc6b980b71be6060c6fb8e0319d20b9e0788bff227a37f20c1c03105ce09fc2ac40b78ce635cc09c8f890cfe1a7c80383a3073635bc0c18df7016e0b9a339c1390d421cb41d183bb1c0637f47028501110a19cc6fb82e70af630d20c1c3b919d2060c7014d6f84222fc400381f8827337b40c38138826b37b407f8ce9026904e66f680ff02710b9e6f68065073603fc6b7828104fa37ec6fa819301220b9c66590729adf37b41cd80ff00660094015808317be2f7406f8d2901c235cc0a18187026234fc7c4808f000619fc6f78079021a043c6b745599a9a38242ac82049ba70e6c07f803120b20b1c1034d99877a0e826b7c3a30aa1359e2108e008ab708c46fa45578aae156c2f843e997ba2f7c30491ce8737359c13380310406359c1f48e0904f60e6a1f4cd6704ce00c41f44d679be609c46fa8267006208c2572c3a309f6103c3968c268d6f13ec35b46d180c613ec20780f30e3a1c8c3c0888507c63db4247819e873b2f7c5ee89371c0e381470481bf1bea09d4048841101e600d4010839d074244f41de8dfd1ae6018c6f68ce9032a41345ff46718822380409088850afe0d3c368439d9c1237d413a809101e6032c20f839d1c0215fc26f80851ae5137e27d841100c60edc5778bd316022b9421c84df0ce135460c58d4e9a9b10447014c0d8326050c6068d511a0f03cc11cc23900f130360c9806501e6000c0048005007e04c46f886a120c2349c881853b0ee237fc2ac8e091807104413d907297fb019c6fa80910cf2307c38e4bf1842222da5f0cdff07463814485877e97af37f46ff834d081a01a404d83a301e6020c21085c31c120f0403580fb1a52451c60582811be637d46fd853f031248a467746738e86440c6fe86731d0637fa339c3a30a0203cc3398e07081e062c5e7c43307c62dae3c88f6c8ce737f428083bd16d635cc7048041029e19ca5b5c3a30a0203cc213806f05220ef42a68bb71ae603f46fe814f17fe19fc34186af0e5a221404d8be1173e2f3c0d8488581e63804090840b086515ee2138083050634a400e857a907b051403380930316103c28080f3010609ac34b8bf119ae1d0c8e88dee8f23123c270477b866a0c9a378c0eb029e01e2273c4e70cbb06546f644e7875a03cc20d806904ea024427386971f12440c32e86f10a7e37cc76782c71bda48cc6f046f1812209d420d806901e6221232ec06901e61a5c8818d988a9309d48c444b78f220e5214fc29f072f008c2bd8df7190e03c41b18e0101260d6c6fe8e0307fe04842058e050a020ec4219883d0e46343c38e429fa3060a7c2aa8df286cb020c133826f072d0a7e6f68467230614ec035808317be2f74701829f01e615242a68e0904f246bc6ac83651bde37ec6a18097010a36f47ee43979a5237da1b2d1830a7637b40c381ff1bf603cc5fa91af1bea35346f7429f9c06104414f41ff859237a40ff429f99ea3822041c29f1ae6020c1d18e03018e38148ea83b11bf90a7e0418e0304730edc702418397fe37f2041ce05053e37cc7018083081e381c0ce8dfb1bda066c08283971bfe102c70080f30a0205145eb86a10e5a10ec1f182388107380c0c180831bf606640ce8ded020a381c38b90a10d421cb43bf40839c0603cc0418ded053e37cc70182df81e609dc6ac41f1994a37da041c53b072e37fc0f88d73077a0e5c6ff8e03053e37cc06d80c7074232e4011835b06ca38041ff8083012633c409d8ded0ef637ec0cc819d1bde12dc7038497159107c632e829f1be609dc0fb81f11bf633a437882de8cbb14ec1cb8dff01b619745db8dfc8cbb33a4701829f1be6019c0c1804117fe197433c81f3207e1c7400681311bd90e661d28b6a872f37b47028e0301e635bc0a2829f1be62ff41cb839897b70b246e9488182760222378cfef00f9) (ReplayFast.packedGroup 6 0x37d413880111ae6380c0798df7016e065c0318409084a107c2138e071c02382432e81678afe02444154135802235cc09a8df9041e37c470180f31bee02dc03780630106302c1258c8d084a107c21383351bfa381c7008e091bf60ecc04982790312353a09ace0301e637dc05b806f032e020c0b38c0b026a1024212841f084e37c47038e011c12024c45a8279200e09320b3ce0301e637dc05b806f032e020c6fa809104e23b6485490070452059c06f8409084a381c126c8711bd9059e6fa809b0fea059c70042299bea024407980111ae6018c14182811c1237ec60f8c0282cf1534704857f0ff904d67018df7016e01bc0088d730106302c646841f1bfa3804088c0410766044205bc0b71bfe065c0088d730106380c07983ad081a093470090d720de1c9c09a8df50132451c6f985c3086a38246788279045232341078df0826b37fc0cb8e0304fa04d46f982531bd904d66ff8197002235cc701824d1c02435c3898ca7016e020c09a91471c12025c13a877d1bde059c189427d849a38046ff80111ae6380c1d680b7010609f46f9827f100204d48a38567109e382213ec197002235cc86b871320fa06e413883130b86382460f85490502444a129c40d002235cc07980631bf20cd46fd8c1f059233bc854885e849b02dc041809b228e37cc7018dff002235cc2e18e0904f208a41078df1049a0ac44348f9e849b00446b985c31c12380c13c8229041e37c42e285c717be2f741258df509ce381c126864104a6078c7eb8537080e4492126c0111ae609e4114820f1be2092c6fa84e71c0e37e41d683f31bfa0d341ab424b84fa35c205bcdff032e00446b98bdf17ba093431d863f050e10642e18e091c06092c6f985d724820d9c2a984171c02108470384e71bea0c9405b85f0882f00446b980f321ae41bc66e424b846610240088d7304f208a41078df1049637d427381b9082d08a60088d7301e608a220cc2b1050d0d9e8e687f704c50a1e0cb85c31c1200446b98e03075a03cc3e7840900c610646f983671be237e419a8dfb050e06248e68ce91bea477c8458cee883300446b983ad081209e46fc83351bf606241898e010842381c3bf864722221caa1b3cc4f1a4d09366ff8bdf17ba09343e785c506cd09362e28233032e10240088d7317be2f742e18e091c06171c320824d04a637d46f881b709ce105e1b48e070afe359a1b3cbaf1bf10d961d68c2a832f380c0cb85c31c120d946f9853f1bfe14ec1b38cb91c02105c03780111ae6020c079841904fa302c15b84250496381c6f8820f007e38141db84fb174e30aa20cc0f30b8638241b28df30a7e37fc29d8367197238040498279002235cc6fa857f073a37f41ad91831c0e137c702439d882e0ecc5fd436787460d946f985c31c1209e41dc8e031bfa0d9c041806f181637d40088d730082380c0798e0506ca37cc208839d0136037c1408ce917fa01e21cec39d1c05065e1b28df30a76020c2e182ad0562382470182790a7e37fc037819707460ee47028dfd06ce302c06f8df501360e76280867086cf109420f8e071c02024c1cb419781e6020c6a680111ae6018c1b38cb9084a38047038093187e37ec32381970d2e1d2466d91931be90e5e1dc8dfd1c0a0e8c0088d730cba1b421b3c06f01be00bc1d043658a7600441cd8d72853f3f1410241c184de41ca008c1c11c1200446ff83bd072e33d2008c29f1bee321c70180f31bda38142068187028a0eac1b280112469070614f8df7190e380c0798ded030e019420881c11bfe38140a28d4b0cf50d960a283ab0831070670184110b4a0a7c6fb8c8701e637b40c383bd1bf207046f983650122024c0478df51c0237bc65c853b0d7635646fd82c718810d961de8ded06ca381c2ac8e0486cb380c07984111bda019414f8df7190e061c34b87430b4a37e40e08df309fe10dc1f1836516d638021b2c29f1bee380c6f6883d1c0907067018bdf17ba155466781c1073a0d9c78f8206853f34b41b2829f1c110d9670180830af6155c6ff8ce51c010a7e5f18dfd01f634b47018575010a22040118e050a020ec41b28dff053e333c283855a86cb380c70283b1082203cc6f68187072633941a684b706ca11ca2bacbe31bfa380c1de8dff17c233947038bd71c010d96700842106c9156e4b18d431be5155e21182831a5110660c384b687d337fc6f9826b00d203cc204877918f238220dfce09084638042148e0718420d4c049806901e610240df8df504d2062c813439f873a1e72173c39b084a2f7c5ee8df7126e37b467482e70cf240fc1038205058e0a2c09b81931bf50e6e7678e0305b737e4143c2c705b637b46068dfa83670844078908b19d201f2082cdfd00820edc10881111c021a0c3968679207e0edc1088007083e32e45db8dfd15ca381c6f68ce9036642846418104836702f40c686731bdd060e6f6819317b104e670283af201a37ec6f68ce9032648d209ac28d0a9e2002087c35b179104360c58d0a816f0b646fc40078066001c6ff80b71bde043420484190826381c70084ad22a504360868139199637b41cd80ff030e04d2086c10d1be6001c6ff8ded0736332c0878e090a7e35646fd82811bee354c701410f821a37cc6f6839b01fe0a3c1448dfb1bea064c164869a821b060c05b8def021e04341f44183830609fc6fb80f11bda)) (q (ReplayFast.packedGroup 6 0x121c8c3401387ea43ea008c1071419003e07881c0801b03cc5d94007800e00346f9826b04f207c2006c007017e00446b9800d1bf609b46fb8e0305b6004a006c007017e003a003c011000e03f400b4007800e35346524007800e00346f9800f980a37b400b80e1019200446b982090aaa380c3ba8dfe801b00446b98ce9001a005c070800f1bee01f4195842b001a005c07080111ae601dc6878003010501f600680071bda01f40c38083801e37dc6f680111d9a35ca03ecded002e03840088d730122023c05c8df51bde0e2c802400f801a001c6f6801701c200446b98187200a37e41638335001e02440478bec801f37b400b818701c200446b980631d6500360038ded002e03840088d7300c608441078df71be237e419a8e030286061c006871d0cf2003c0028cd6801b37b40c380111ae6050c048808f17e60032007c01701c2004411c8d72800f37b400b80e1019600446b980631bf6064c0078df71c06050c0038df305922eec03e8df0800f003c6fb80071bf6004e0088d730fee37c401f80171bda050c701819301c2018c8e68df519de422c683400f800e00446b9800f042608440678df1037637ca007c01701c200446b980631bda37ec0c9800f20e642a483080831be60b24082801310b9020e00380111ae6020c01f8df10376005c0648202810737b46fd8193002235cc031801701c2003c674904e801f001c6fd8ded002e03240488003001e37d40418df1037a033c05b8679206604147718df2820b0b240fc40cf802e03240088d730422080c6f940b7802e03840088d7319d201da041c0071bda37ec0088d730426020c6f982c90fad020e6f280079bf602dc0478def000e020c0b440b7858e37b40c9801701c200446b9806320e641846f680111ae6001c041879719f101f6006871d20e634fc33c90a9000a004c5ff8079040237f41d6853b176e37fa006c0171c0637b407080111ae602440068df5026232347c48dfd0cfe2ffa01cc4ff09c9005e00b8dff019e00e4212865d1c0d00e670180171bfe01bc0088d73016e00e46f9821101e2020c09c8dfb19b237d403e853b1db240cc33c8e0519d2282203ece03002e37fc0088d73016e00e46f9821101e2381467483b700fa2edc0824139982a033e70180cf002e37fc03780b7007237cc13580111ae60844078808302ce37d409c8dfd00820ecc09a82cd0cf2024c00790331c0207e420f8cd9049904e60b38df50132380c06780171bfe01bc05b80391be609ac0088d7301e2018c041835b027241cc0498e01083e336406f8dfb05121e2400b8dff0126380420f8bb68273059c6fa80991c06005c6ff806f016e020c09c81830742336406f8dfb05121e220c1c0111ae6018c05b80f1007237cc13580171bfe107c7008211084a381c68586d5054e0cac0b38df50106060c6398dfa830702dc01c8df304d603c40088d7300c6033c00b8dff083e380404986970e8610947038e03084e38243238d031c09059e70180cf002e37fc05b80391be609ac0088d73042203c4031808301222fd468d90730a761cbc84581351bfa0d6c09c8cb9110e0e847008e0901ba15fc69b85b706560c2c4898dfa827300446b980b7007237cc1d181b2826b01041d98c2a819f380c0678e07016e00e46f9826b01e200446b98211030637ec00b8dff00de10442058e091c02026c5cf40cf881e380a00bce03072602dc01c8df304d600446b9821101e2020c2d483e9075a103470480171bea026414480df1bda033c3d98134819f064c09c8dfa802f00e46f980111ae602dc108826b081a03c41d680170a7616a4704839307d2033c8c28dfa82730a3c041818d1bde025c7af80de826b018c4fa40cf807237cc048840d002235cc1d680b704d608440788063182a27d201cc0111ae602dc078813504ce0a3470482851bea380c01c8dff075a06fc6f88411012204e46fc40398072380c09a82851bea0a3470480dd016e03c40088d73227a15546fe8cb9073a380201cc135051a382405b8e03050a37d4048828b1bf6099c06780f1002235cc1d181bf1be2065c1d1841101e200446b98167037601b40088d73000e00e402080371bfa0dfc0f34197816e04d413382851bea380c04882291bfe065c0f24229802235cc2aa839705ce381a0f2c01107260f020dfc03f042601ec34086d90469065e0088d73042637c40dd8cd282cf305416641359c0602dc0088d7301062f7c5ee81351bfe10340b3853b0a9e154c2a58e0904de065c0df82131be237e43b9900d1dc616e46fd82d91bda191c2f881931c0e0c4c7008421095233220dfc0f1002235cc1b280390012010401f87711bfa37c438c853703761b6435a81e4832f00446b9867920521b320b3c1351bfe02dc14880111ae6020c6888df1007e084c1b286810db2319c10281bf100104d62aa839f0aaa020c2138800816f00446b98df7016e04d46f98555073504d67018df7016e01bc0418229026a10442058e091c020a0c04d80de826b37dc6528df7032e04d46fa82711c0603cc0088d7300c6092c04890732152217c11480b700de020c0b38e010136037c140824d9bf60b246f641679bee065c09a8df504e2380c07980111ae6018c0b3824b845204d46fa81b91bf237dc05b806f032e020c05e8c1f05020cd406f85c3056e026c70482331c0215fc1b44229826a) (ReplayFast.packedGroup 6 0x39142818e93031206ac35d4771849a37ac33d4753859a0c0c3a98b87035a2b123a9c15f059a0c0c126807d0cde1e547d09097232e1ac635882c083ff37ac5ac40a381ca028a0c9c19303fd0b3616687438c0a1ad622584e908dd0b36181824d0d6a0b3238eca8706de29ea166cb070fce1e547c190970ad637ac166895103aa2a4a166c2cd0cf51c660d288f88da70c2c339428b8bda0a2a35ac5650c7e15c442d83d70c0a112c1d084708ce7132c913424d8ce615c4126469b8aee0892126c6730ada1b4c31f869b09e613c427484d7049a183422584b506061c642c686b51b2a2e142328b568e3315b426b86330c7a1c642d285c91c862fe238ccb1b0c8d1b4e339869b09d2135c18185670da519ce34d84e9049a1834225863f0c6618f424384710e32355465c854d0ce6172238cc4f309e2183422586390c5648c45e085508e2f2cf42c68b408e270dcc05c46d7952a169c54b46d38da60b0435886d5824606b45a146d38db63d4436981ad157a2b0485f8ac48da72dfc5c190bf170d1b46591846516211ad62c686b5158247dc4ad46cda002465a355c46512f91a7e5378b4c8d373704126467186ae3edc358441f82462362173cff315590936338824d060618fc190863305ce107c1888ed30ad615b417a91151e51107e31f86210c663b4c1ab8a9b0ad615b4562911d208d0b9e338824d060618fc190863d0612107c26b84e905ce15b42b5911d10490b9e1738c70883f112c63184af02be42642378f7908e6072c1b1841f1f1a0ee429c46718606093433884f70c421a6c50981230ad615b450f910f208d1a6e12681ad0ce318fc3198ed30ad62904091862114be411c236c56d221d0936126867108da181c34f858d14ba06b4338460789d20e6a236c6710c0e0934225863f04661aac236869b096119c6303863f08960c0c36884b109ae1b34338858d152e048c6dc46718c6219c48838fb08da3181c126830308da1b3650c858d14391aee205905888db18040af863f07ae112c319863d0622306c37d87af1f62192c26b85a5095e11b423985c90772095c20346078606181c35acab90b1a2b0a303c6070b1a2d34534812305821b6c84b87bd02be06b47178b7c8c0f093431f860709d206b45c2460787ae112c257839b08da2e145ab857108ca2e6a126c303049a181c594858d15162c4451e812305821b6c84b87bd02be06b47178b228c0f0c0c126863f0c0e2844542812306220b0436d8f51212e3ec460d84d720bd181e319824d0c7e181c0d68ed31465181e11986ab0c0e1a6e26b8c710f521bac34d46ab861a1804319863d0db63ef47a887030c964334197469f835a296234dc2bf05a6384c7ce82c110ce03c4106826b179519ce22584b509e213cc5fc461d951a06b4590427784ee09cc77c446d889611b2126c61d0ad6093430e858f0d3619cc2b684e905451a6e181867309ae13a42b691151b2a4472339c44b0c7e12bc239846f06c6107c2b68f8c8cbb10741b4424d8ce6187432e824d0c424122126c55f0606185c3c287830f1a3ef437986e70ea6093232ec58f16aa19cc2c7865d15fd0936160824d059a26145a9888b14963704274867b835a2d12126c95114ee2a5454d8d651426370426b84e9049a2a42339c56d0c3919c60918a928cbb0dbc05c46478f862d32318ca751739121e2438e428c3b187427483030c6118ee2328b488c63164c2c78b79035a2ad230ec3e30c0f112c31f84af208a11ca2f1c3b908e507162f185db0bd217bc0e245d785fa0bec12f90111db10d9e2ff83668b73061c657445181e619ea1ebc3d708a1090e2c882428b6f132c62b44138826371a2d4c3e51ad50e6620683988abb03ec2ae41e9a05a07a22bdc59b177d0d1e158834687f705041fd44c58b3a13122bac59d2315156e1d288a485530c0c15445598b3a39022abc58d212515262c98c948a0b166484744e78b2244da26fc61f0f711316181918c896f134c28744a9897a27ea232c4cb210d0ce619983390c8110d61448c4a817f02fc5da83af07560e9c6ec40bf817e10d41da83b11bb910d679f83b71bad02fe05f8f4088571aac79944198c063e92129c59d0562094c8c644178b4a2c6a204c4c102ca44a21f9c5f51d690fa60b982fc873f11fc746439d82be38ba1cdc6570a0902fe05f8f46819f0c0c32c80ce872f048c232438b83ae21ba073c20d01cd0dfe304847086cf14642d3854286af048c54d434d814213347ae824885c7024485b42bd857a2f0214fc60705de194430e428b85c60b94145829e864b1afc10b431383aa1f9a173c7a705b73ef437982d985820b360b99196850f227c7db42859532236413ec2ef1a79094e0f181e70b3a4412126c4c521d5092e20687748473153c8e342298bf6423207ec42101f9080e10189731a46080c1b789648407396469142018246046447e41f989963e420f8c41519c5072604981c88217042c80e41e589da141a0e0c5930b1e2e420dfc055015506ce0ea8e24832f075409c82c4830701447ec41678da614a20a1c59b0cae3d62098c631080d04162fd85f90b962dbc0988b691322075415f86e10e9a14ac082856715d104e670c852a826317e42fd855f16dd04161b98b3a81fb0d748a940cf85620d0205fcbb50766377a05cc4cb024642e205bc5a10a71020e10f8f9280fb132c2638b42802f))) (q (q (ReplayFast.packedGroup 6 0x84c6db441780de01b420b90168da315c441645bd8b7a15ca366c04f01091a6e34d88268d7705d40b980068d3705f40b98e0e8d0b023c817410d89fe0432338cf1f1ff11926206841108163d12304c4110871014602881e68af33ab460085388a1b0fe461644fd80ae079a112c1b904e20892279c4cb02462c92272c42307b512ee04c8f6a821b102c079810d0fe5127e28981d50a5512763808f78888b11f423c89c8885b132c83f4237846e001a184cf8b04bd0b9e048826920e50b0e4a2894d08f2250214ac403178e0ff2111c223164e165c50142238b2a164c4ee4169a296280c2c88b8e822b07548588d788147182408a816901460a541118b4316c205947e386db212e0b9a051c0a3044706b414a40a382d2182431982231fb60a5411980a316ba261c5998fc70db61b9c4458a4d04fa069448240a38c6605940518b3f0586046447c827d14821ef437a897b0dd6222a161c6330612290413e87188147059421f81231f8e068436d86e30e7a425c35387351886126c8cb85b708c610541f68045014613943a28684852b088c08a860902d20c0c31f863d24460a5454e8aaf15560594548812305862aa42b78fc7024610fc36d86e30e7a1a9c39a8c430b6e118c1e1809d06da101438e42c38a2625540ea82c30dc21d342b8852b06e629ea14ac1690606088c08a8295154a2a845478123085a2a7c4a9851303aa0b0c370874d0ae214ac1b98a78885b0a540b48303022a15ac5524295822a10b41818295153110b618182950c1205a491189510ad62a4c3668312852b0a541f7c1651f8e13f46ad86da87d315ac40743c98f7a35a4445431983363ff2111c303022a15941118169154a05943048aaf21da2b1418c830318a21c6c3ca87410c9212ec2bf8ac086332b042c6855f156d0c261608fab0f79088e1118609022a05a42b282c10db6425c1738165035a2d82173d197035a2e1a111c609022a159436a4115823e0454304816905821b6c39e9097044634547e485cd020a13040b28f830602127c2bc8b8484470b04372878f1e9d047e08f81ad044509ce0ab87530062113c08484991909047e30481690606488c111811520da0b0436d90970e7a3e0c5478165023d088e3048303044609cc53d83030c1204542b19065155509ce1118609022a05a416086e50f1e09cc0b28adf0ac6419c5ae427384e604540b4874e84e7045416086db212e465c37186a70e7a088c30484c11f06060404e8af304e60fbc6218b4484e7045416086db212e465c39e86090da218fc1c1850d078644047e44223822a18240b4830304462aa45ad816505821b6c84b919716f9088e304830304460b9c11185930c420454304816904660b0437086db0dc61b9436090970d4e1e3c833827316ba05944ca81a505fa06040ea832d19660862139c11505821b6c84b82230b1a18240b4827302ca159c56f4273a32e2e12111c11502d23e0c7e484c1020906ae23c8fca834710f41c98ca0822b13cc304816906060fa4911860f02462a445478165022a44542b18a950bf6184c3c286f30e7e46e408fc3010d761de424e411586060fa40918a9707d218240b483032446048c5488a8f023e045433881ab088a17341848233188e059408a811f105e20c417e830104e6088c3bc8663093a1b1c37e87411ece1a6c3d6842d03460c620d5c4450b9a0c0c0b2882f10622a5c1e48c4705fa0c041118663034606ac677467186060fa40918169151e05943048a9124461dec3c2860f060619c23bdc73f09361de626c8a9a89e7048c18183e9152613cc366c58d152d13ce8f7895087d305a43048fdb02460fa40d68b3d12f61c5c18943e98ada06b4304816907d2048c0b28b3287d3048c30483e90d9a2d121f4c60902d206b4569847d166605941f4909905fa1bd4250897b03aa184c59e85fb0abe2cfa1f4c6090c1e0c2c88e43098c1205a41818309244617f430783e9222a048c3098785152e1c542c6856d15250fa60b4830306120fa418884f287d317f43bd861086130c241f487788efb0bd40ab477b87d21e123bcc7851f5d0fa637983e88eeb1b6c2848f5122b5052e0a7814b028a35da3b9c09504b51dc613580f5240a084472744f18036009403584f08ea7055c0ae815a8e9f04147e44701a306372a358c1650d611aee2bc8a968d634514160467b8246441a32fc60f05e9182631f86330a1d17de02f8537102d13ce5538a9b06ae0932278c12d02b1107e7cd8c0081c7038c7b842cd8232107a14ac123049b3df47e540e581ca0a520ffc119241505a6319863f1da605a430686090bee0b34181824d09e207fc31f84c70f2a425c2798fd309ae318c0af82fc89e7368c44b917689e309346f581690c1a0c0c166824d0c1207fc5a18b3f148235944bd4169859a0c0c126816903ff07fc2788deb168913c63e0867b1535121e08c865e82d305a41668303049a01f43378fa10d62093416681ad00fa19bc7d08fc7168505a631f844b02d212c426b824d06061aec33987150f4e10b42d284f309e212d4319863d090e2fe42e446bb8c7e112c0b484b109ae36520b4c24d02be1b0c26b875302d23f3418184c709962a446cd8701232d05a60b48503898e132c5a241698ea61b0c279816901fe12b464584d702be0b34181824d0f2a425c3b88c5105fa09cc41d8ab10e2a1d3c3cf835719da) (ReplayFast.packedGroup 6 0x9a41654867881a2dca222c44522e915262648548888b45e4222848313c5218623e84891205217e2638b4090bb132c2608a3e90b705cc2544855899a2ca2428c62f0c66097212ac255198920262668808909f196c25b484d89822c12424c4cb2159211626590789087133451a484194b2421c521483f969211945bc483d84d6470241dd06b16f10986181859d04c20d1a41cc4c7210e2a6a41aca17143520ce55f8e488f83132c3e0483196a611e45c0482d94b611e4522444d889a11c2415c4cb099a2c42413c4cb20f5209626584c71481207e26684c712e1207640e89b70b1a26e240ec5910b2a299202dc05b006d20668a489e50b222d2240bc4cb099a28ba19bc4cb066d204e26384cb1679203e26584c712f519c633889c50b1e2732338c5910b2e2b2a030c0610ce120262608b12900b0c344b648018246001a3ffc6db0dce3e723fec93d0c951fde130825c8feb0dbc59447dd81f206fa227c44f0fb91fc610f91f9103e16123cfc5a10f69142e5e990450f3d0cde266896e86630cc419b44eb89d6142a3f5c4c1099a2c523f4c9d708f22c323eec60d23411f660d281ad1221098684082608faf147c24e47cb84fe47723e4c5ed19091f1665c8ca08f87133c32047c1899a2c223ded0fd13111eee4f2846513ed094e181825283d302040f447b983822ca227ec25d09fa09823d9c0b520251eb618391548f3f13a4852434d8b2e0d32358c4c10d611e7615f8cbf0ff11e5e18e80de824f041c093478d899613345634789862246a40b28bea8c372b6c57c861b1bd512f625e843f0e6f1cdc160477b8d0a46a23bcc5931bd51d4e2c991b68e9f12847d7474b8cae12da20bc481082d0d2632d83488e83132c2608ad08e3b06b44b1406b80d629fa38dc2b50b911c6617e8685860e4542338c9cb0b222bda32fc4c721b5186e2c68afe8c331d5c3a590388adf13042668ac88ad315a42b783eb07ca38c22b7cf2d07e238d22b4ce371e6a0fb479744f183ae24a225dc0f9015d106e70c849e802f005c25d43d9802e19c2085c01702150c9e00b8c648593005c8b94297802e33620fcc01717f1079e00b8b9e835f005c7cf40df802e037a01bc017006d035e2ca81d709e503162d1902480df3ef47e3406d83aa144c8578ffe80d706b457640618b2a16344e6402986ee13248614027860e0bf2012c1230af2001a00dc59b1ee9005e16480611d2a0b2403080291d6200a40368327003601bc1648f87004a04ac00b8f8f05da009c03585690ade207444d811d03aa35ec71d81471cc500a603682c9002e3e3c29d8571005101b6193801b00de0b247c38025025620140d7402980c201bc16482ed1aad009e1648e4b004e006c16481e70ac20184014856f109100a616480270036079c2b7801b00de0b2427880c50caa0a5c26980ab05e238e4402800701ae00a426783d900c20bb420d81cb00da1f7440c8841107e07cc0fc83ed1cdd13c60378d330591106e03782c9004a006c01384f105e2079c092841b05921584030806f1f7221b42b78d5689e313c403580250036049440d841b8592006c01381e70ade1eea164c2c908364082288c4812389106e164832700c23d2424088550bf2105e08e8d2e864f0b2442187ba85bb08345d842c98cbe005a14bc01b004e078403783031caa006c0138c0f1d7508a67328d7f041e397a0d7c06d10da39ca06ad1431cf5034e6c7820d1b1901be037865f01a901be0378229035e1fa2037c0d300de15c43dd418fa06619e45f8411f881a0e52069c06f05ee034a06ac06f0f760694114406f882e0b24069818f05de01bc3ff87eb0fe2419c2fd85130f06174421e832680df0a5c32f818f01a60bbc43982dd004e006c0c7841703ce018411480d500da419c2fd878f0e0e01bc3068327089621ac2f7887f05d212f418390db222e3eec2c588130522047c118825c80df01bc16ec4170592034c0c782ef113622a48d982dc80df0a5c037806b0836127c1b683c088371d843728d78882f15b414b42dd93fe22b216bc58f21b50b262b3829780c21f7416481d5108a157c0c780d305de408403087dd059208a4036806b109217ec14b82d705ba3eec109820d1b5d0b7603082dd04510a5e0308229052e0b761858854852f034c0c782ef204201843ee82291092419c3c5875d0f0a1bcc2fd82c903aa21142fa813b1caa01b40358fbb053a0a5c1098ea9041a363c6d7818705ba105c2f8843d00c220344264417858e14442a1841b0d0a0bf2164c0d3031e0bbc81080610fba0b242af8845244a40dc42642c980c2408442490670f0a3ef476082c4831f018411480d5018a006c013818f10321f7420b880903c20adc0e882990591105e030818f1032105c42880610c321f72164c06d1d3628dc1648ed48c33034c30d86190452018403780290036028c6e58ce708e2135c7258f5b10aa45040e581d50a0a2112380c513032d197e32b84b70cbd1bf62d182648cbf15b4614418f831e034a20bc65f01a50c9e037919a81a701ac069811302b22012069c0d31b260c9c27887c8864f339c26b806f1b9613c4037806d004a006c09587cb1cfe399c20b87c50a7e2c6a069cf7b045203540698571064e1bf42b28701061a408a380c06100da212465587dc8dfb15c484146d18cae1722114c82d0ace20d436888390ada1f6441982288dab)) (q (ReplayFast.packedGroup 6 0xf7c6ba48f985d60d2240bc201208e2d4a3b6c69b22f911762fc8fb70f0a193c22e42d78abe23e488f876d102e28bc16b8a468edb00643b68575a00615d23b6c55f11f2447c4fb833713aa1db24fbc0190cb216642af9003040e23e45868fcd015e261458889ed13ee2d4a510c1f316a523e647c8817146611f42b6904b1442163c5154a3391f2205c824473782461cda4fbc1f303a2028471149f181f609924eacfbf21f921862d0826481c7308c07140e984f203a2118c9f7037e03241184083928626344c88083125d1f0e32b87c2909b2f8c76e91d4815f02bc8b58a3688bb21345198b0d08ba27542c789f08903218456e848111dd29ee338847d161929e66958d6094eb196c3e149338bf227fc86d87851266431c2c9892a926724cc2cb897294df46647734a5d9df63b7c1078dba94b7133481a497592ea028449c4923924636cc1068dbe8c3318646f143c7951a2b041e38aa484ab015c12a482d901620b486d42ab8b3a0aac2e44a45899a130458c4a3f83a640d251ec4c1099625e251bc4bb0b9128d60b283c894672c342cb859108ba2c5a50ec4cb16a9220e2668b2a902b2e945c947ed9162205443287ed1105042e085846e909b31243088845908a132c426878486cb00fc1b24a1b846e3972508c0a901f2285a4efc9df142120b62fd85fd1059285e8b586d094232ca42cb8a048feb1fd457d48979abe225a504cad523fe3f0a4e9ca090b2616544e949f7a44209721b7c9f706de2d2a504c9e50b2e2c224fdc4cb09822ce24fcd22f061645a21b7c36f06e62c9a4fbc37106e62c3a4fac1a7034a2aba48ac915035a238a3e1c61f0f85237e3ec88de9227166429c404f809e3dca479c3a91de5234646881f311e523de48988f69363061c33e474188fa1d044d849dd833611ca4ebc4ef09da06ba34dc69b0a6925364eb894d07520ecc79d49d79e7237341d68f36939b0ed429a49c59c36394c00349b99d0e3a2c1d48e8e871f36146c4412182420e3c74449b79af608346be49b19f9a21824b8c15711252556851868e9067166429085388d371a6c1078832929b373c1d28dd0927b3c340a38e9c926f36cc1d38db09227244c6da83b51e29244e1db83b11b611b5636a8e811b56084477246d59e021b5476d49119b563bdc1d68ef4921f375410783b31de123f602e838c81ab23f410880d491fb39cc09f8e9e80ef09ac03b48f79b6e3c5c1d98f1c90bb21746da83ab1b6521761d783b71e310a9e42e8db680ef03b410882a720aa01da42ecf1707523c6a3f1cda71b520e946d241b181d606c2215c42b10ba1f8c6e44881843e314a42ecebf074a371235ac60d0d691d0647b84890e81213689d884c8edb13344e945818eb21db4354912b0b01210626584c1166920961eb82c8858717ec2fc8830803300641618a1d14e6181e4ff82db85b61e1223ac4e917a6112c23a42c385860064303885d102d181e16180190c0e1d2c44088248c0f21042cc82c30bea183c05182f511fa181c0a1839b07c20f4c481c56d10a523f600c82c3108217d430782f511fa240c412858f144211f48e249038ada210247ec0a3104a163c5178607028628fc0b6816518e9210600c82c3108223f442ec60710b923f600c881710830064412858d1486405453448259f9a37ac52542c385860064412446d89822932161c2c300322104520860f08da4712420c019035a119450942c38032183c42088970b1a0c4c16148418032185c3c287150b1a210244bd0bd148522462c6858f1469221e091898090bf048c4f448398996217a00cc5fd1072184c3c186e70f0a3ef400c88871f8e157c4c08b4f22c62d5a443c5fd0c261e147de8fc7110d222e4298264907300642fe90e91f91209e2e78462803320e44138019112e1d2c44885fd0c261e0c373855f035a27e44458930912317f430988910f09225e41388390146166c2fe86130f1e1c1c3c286f3112d226e4298dac8033209c3a58018912f226c7a54019907217f430987851f7a00647e388969137072c87a48979abe06b438b40198032204a41cc8271072225c2b6874b0c1e445433985fd0c221e147de87d5113520e6413859b0c1e028c44b85f51072181c1cd814307a615b417a885307c123e62fe90509073225c2fe86130f0a3ef441c87cd1f8e23e241cc839156123e654d855f0dad225e413874b0ce617f430990db0f0a16347de8896910b14642d38f84904f17f441386130f0a3ef47e385fd0c261e0c37387851f7a44ec588888512dd22d62ce8c68904f209c2fe90db0b1e414454248ad8b1e2a2223ad04508e922161868884915327b487e8984914b214c5f1826491373f1c4df48979f8e2a4a448c6f31e55011e26b839a803317f430987851f7a0b0487a80470f061b9c16a876d0b1a14542c38cf7039e478c6af8323243e130400c4887969235e44c048858bfa0afc7dd820d223120f676791c70b910ace108883c838b167406482b3038a0972440c5910b1e26c243fc591243921ce4878f95155113ae26784ea8faf14743eb471b8b361c6a304c0f50c1100e62078038820306ec080486781e6219a125c0eb049521b60cc8ffc87af13441eb40e784d6039a3d0c40b0f4114b62c6852c839301a40e441678b2a059a435c0651a9515d6181857490d303c468e400d8316003201cc18b0071040601081008597) (q (ReplayFast.packedGroup 6 0x39687e89a6808b011407246278bea14e431385f0900b201449f4801874614e405f851f19e907762b6855f03ba19c486c47f3824629223f8c1231dc10b6616c898312ea200216cc2d90daa248c0e8885d075615d41068e78825b0074015886510ee04b409181208fd306f47d947d9807a2eaa3e5c4ad237908de11b8a1a8f9300848ed47c1a13a231a3d0d0f11342074450147818abe45aa3b9c60105a2459c7d845838b22160a1bec3110831090e0e8824306fa43f216cc91123e20edc1d58da684e31b9437d82d883bf09c454141dd8c2627fc2fd8afc806f077c0ee80368edb0c444dd462f8bfe449a0fdc56d0b3207ec29c8be30b9107ee36285c8836b09ac1068f3c826318bc09840e7836a039c10681fa8ea7249c91681d113811d061df91a68e6304ec3ec81a715551c6e85d89e48e1b017c02c8e4089e30754278455188ce154220dc41b1af10ce632b84d30b360ce42e444f58bea13d22e0c40b07ca1e02200c04101d601e20a6c14d0802051c71e414b82961702384c1451d463a94706870d1d411b362ce85348d774734767825a8d5b132c45f45358d9627c404444f58b3e3d621d6c5350d5a0eb427a43a99cfe36041d48e7c869b25744d689a71272347c4d44271939e0a641a641b9837209c417146ad8d7634e472b463b938a1d441d384f482a7168475681528553168401081df014e0aa2303c5a10a42077429c40c58c3e134406241018b32472408082048693048c1a487311f9509ce2c8827285930e041c282c88993048c5a641bb837613222f5c1d5134d177e0918b548b03048c4c14575824627aa204c4d70811149e26384cb13c508de0038237047e39d2292c1d703aa22ea1c7c9b9071d142e7768eef075a1f8a275c15b0d9a055a264d1711a4e1722254cecb1d59129e1b983711509036606c80db0b7d129604c8772890317747f4446d806a3fc222dc1e305850f562ca8a3e8693059425440838106006219cc5a50b01020e19c8ff50106261419c83490b1a37ac8f78940869317f42c68d5f1f92116c67b4339810629cc2fe90f51f9207544434083810643442d286851ea9071e38487f28107020c4ff87851f7a45840e391e30e2a131c4f141c79f8e4522041c1c7067216940d789ff0f0a1bcc29280832372059460d881c810747dc0414339838e09160238b1a835f120412284d30b3611746cb829507aa06ba182c4c708d906ae42d81aa838f071c0d981cb212a163487a8a38838f06cc0e5920c8367071c05b81b316520b0c05b81b3038e181c54441c7836602dc3e081c7036602dc2c78b49202a2e420e3cfcd0671054e0a98e4083670c140d9404f838e013c410863f0691113e019844e8903196c275445d8cb21c6a1bbc5910fe10dae0798d5086d30d3c3d042618562098219ec89710150b8623e904883db07b41b442c3867a0b0c0d9c1b3105625dc4c28527135506ce1708b111662048c28a858d03650cf616180b71652070442a8339a0962d32194cbd11a1a084c6584305860a0ca2161c2c306720cf47e691ef103d0cf619c8593065327fc3c28fbd1f8e0ca219cc2c3016e2c747e6883b0c7611947e74329a3ee25ba182c59323de0cdc7e642c385860ac42ce865b22a20c1c8488f5485af42448f642c3816e0b0c16b89df089247bc49d42d7858602dc16b42e18b2647ba16bd1610ea624ac3aa91ee858702dc1618a05134607444ef88550fcd0b0e05b82d7016e0b0c4ff87851f7a17e43e090db13a607447d342d793b21d548db42c392e625f4264893285770ddc1b88adc85170a3c1944231899e3b4a05bc55f016d054e02a8230816f0aec80182c30c1e054c17b82d7014617d42ac809517ee0f8414580b705c20c12145c60d05150c162fa80b700b20f62170c1c518590b0e2b682bb014616843eb80b7114a107c0aa42bb85860aec30783390ada11ea161c5990bea054c182856d05c229ec16142e185c2185c422880a860b0c143e142e18c420b8215dc56d05750b0e16185f90bf620ac8258b528587184c42290da85770aec583833905861fa486d4339960e202c58382e1a0922c3215dc6570b321f5c29c841f109a0552145c5eb0bca0a2a139c5a70a3222020a9c56d02a5071e175827282a7071c158815305ae183c53d82bb067211ea15dc2d70576071e2ba860f05ae054c1708b07201211ec22282eb038e0c1c06042e185ae054c53d82e10673142c2408fcd0e821e32170c65b08ba23e215dc2eb009d054e2af815282b345942bc404f82ae013c0ad415382a60ac415d815905ae166480187c90a710aee0ac82d71226177c0a983350bca17d42f587cb0bda0ba20acc2bb02a62c7c19e8159083e166415691a7040a1ab425d82d70bea0b841b5833885c30b8416b4159867a107c0a982b523aa056219ec2bb083e054c16b82eb234e1ab419d833d05ae12ec1c8836b89aa1d4425284a718f50aee1b5865b1f362c7c20f8153056a0ab48ea82050576117631f850e857716641b684bb0bea1f0c0b7845d1056055c15d436b9f362c7c20f836d02a60b5c17583350676469c32d84bb0bea16643e1836b055a05bc043820508ba0e4425c82bb902e3abc3b6422f963e20ca0a9c55f0aea0b5c4fb8153200608bc2cc89d482a7400c32c8599190a17b415d85390af221340a949f78b320b5c1759003045e275632c80af1c4e) (ReplayFast.packedGroup 6 0x178205dc08d1e1606dc1b5400d80b63c1c0348f0f036e3c2c07c8efd001a3c2404980bb1e2209bc1b540bb9e120d4c07c8efd01ee36b40348f0b1e1e06dc2d2810d01763c12086c40f008217041f288a10e4e1c9408682130e1e329c134837b0c3216a205dcf0906a6062c07c8efd00d23c2c20781b701c202ec77c889505cd02ee02c8f0901f203dc78580bb026a09446ce41359b5a35841b28ed681770d4c785840f036e3af2006c0f91dfa3c2c20781b701c2003433c868320521cb405d84330c120d2c1f184e51e210036785840f036e03840068438817706dc785840f072900360348f0b081e06dc393872320de02ec75c800c817703e477e80cb04de09a47888ef901760f6c01a8fb2817703e477e82691df209bc78880f71b5a02ec785405b9e163c3c207816703e23c241b1805b1c5203dc07c8dad1dfa09bc13481ed1e223be439384e5211602ee05283f5086a3c146b0813480b73c3c785840f00b61a2c39681ec80b73c3c0b381f11e120d8c06180bb1b5a03ec77e826f04d23c4477c84e507c63e5c63b817d09a23b5c7338e17037a016a05dc1f11e1202ec785840f036e03840fe86790d061d143968bce83fb00ec0db821c83e33c2c20781b703e21c9c392908b194e07f477e80f901f638a46d6803b043b1bc478641fd9e1609b41378f031e2207a41e5848f092e21b475b41f1836e3c2c070843307d638a407c8c271df9059e7858f0f081e059c71480f703da36b478581b701c224f403187270e46422c006800300f107b60db8f0b01c210e20f4c10f1e0906de7858f0d076e0ec41d58dad1e0a3c1c07d80f7021e3bf47148f110a0209bc0db81679e1e062c0b381c980ca3a720dbcf0b1e1a0edc6d680fb1dfa0eac78383b11e0a043c788826f0822140407b8e29011a03840638e9d00ca061c21b817d07d60646733817981d23c220b3cf0b081e02340708437033e0f8c1f5848f1eda3c2207ac3b5075e3c140878f0681d305d475b81071b4103960ba8eb681c705f473340b18e46388204fc1d11a6101f65838fdb01c6204c30f84b9013e44fc058807c81c720e4071855f1091038e7ed861f160e12e404f913f00fa140c1c886590b4e1b4c7aa40b1a44a203a04fc09f01ca02c4424880f0532074407188130a263b440b387610dca03a2071c0b1109203d43c280e281eb203c07281d1053218843678fbd049203a60be82c481c7419c07140e5816219cc181880f0a4e212487e86e10dca1d343c78ed120ce204c071c56b00f902c605886730606140c29380e31026158403e90f703a2203a071c52709ce20e2058ce51013f028c2934099824604644724087823222fa040c73111bd010e09f80e2806f021c0f4900d07c1004e31485a1006e004c29b8251080d004e01b90e102da31bc315861f0bd217942ee85e707c61684119862707060e0445286610d1a1a3c033801304ca1994040804320161d9c34e86bd032203a2009d0e10d1e019c04c861f07c6004c052824f010e1a6434e8693081603d413590910d7a33d40f386950d720d4c0f8819107cd00de2f28e4d0c56187c2d08233006e098c058833f00262f8c04386910d321a3411089b1060e170c0db81fd1a8219f42bf827500ca0b8a01bc6290b4214dc20385a1006e029404f89030cc21a4417c8644813f18a429b83fd013e439c2e4409f8c3e0a3c8ae40378b4218a429b861f01b600dc019915307f900de2d086290a6e469401b85370c520ff41b186ee804f027c5bf8027035a2af204fc09f004e2af41858b98813f2d447e386db212e0bf40af81651c5e2db2022d12f0c81009e04f8a6d17320c44300865901ca05e44d385a10bea0c0c119802716da187c53a83f316fe2d442688fc7165637ac36d858f1ea21b9c84b8fb10c960b447c984db03d9009e5a8809f14da03940bc8fc70dc61a9c36d90970e7a048c2d085f506060c7411988a702ca10fc25e80271886126c17e818103161054187804482f32e2c5ca85eb0b1a14548fd8e2481cb027c53680e516fe131c5038b95078a2e620b1c735104d03960b08b6d0e962cac50380a102ca2d442db80e50d49058626784e9193903967d080e4813f027c5958161140e165c44186df02c20394503416182c20bac63f4161813e220c595891f02320b0436d86e3212e1a9c013815f02ca2db471781a716fd009e013880a813f08744d3863f0c7a2e541998a07043e1644156822d0486074487e858305260a6c7f286e10db6145428d815f02ca05840b183590ec6425c5c58b6d048e16142b683d706ee027404f81790786460c20281c918660e1443d8e76843b2e541998a07055a269c32c821d043e07442c18fe50a2a05945c58b6d0c3e13d210ec333140e08745ca8b7f102e19641a089a70522090a199c21d22a10c7626384c116fe29d45b642ad972a169415690d1140d0ab62c8821f055a07444d342ad8fce3f9415f817b07a1087618e822d172a166c2598a07043e0ab422e8d97066a0ccc66f8ce117ce13445b68ffd04390ab65ca8a07043e2e64455916b230a079c2118295055a13442698b6d1ffa2dfc26c8ec489670c74455831b060e0abc1a390d101be072c0f3842321320ab60af816509662db2116c21b045a0c1c17d86f51f4247ec160422d8b3608b415682891b2d205e17581a7123d08b68a8822c901706040509151140d))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec78484150012399c1d180171e0a01241a783e508661c9c3878c891e19005e01c83a300e238a400a8f0b09fe03cc05d8f0900060d4c01d8f05023e41bc00b403b81763c241a980151e1613fc079841507ca10cc393906f023d005e39380b0802b02ec784801508163c2a00ac05b1e223c3400a80f51b5a03fc071401580b63c440708f0303123c3478780bb1e12024c0048e67000600546d6803d01d6039413b803b002d005602d8f1101c23c0c78780091cce000c07481c9009a09dc00a8016809b3c3c02d8f1108520384781818901763c2404980091cce000c1a186d900e238a404a804d02e602a475b82330336037c1418efd065a0a92072c06301c9016e0718f0d00b603dc0848dac81ef0edc785405b81c23c0c13d81891e1a02ec78480930012399c02d8dad00c600f407580e5a09a1bc202dc05b1e0a0384781827b1e1a00240728f0700d23c2c05d8f090126000c079850123ca1cb4058c0b1185903961dd897080b7072405d8f0901263c340708f03031209ec0728dad0012399c02d80f701ff0e8c429405b9e1a038478180e901763c24049818904f603946d6834f0012399c22c804920e61c3c02d837881cb018c1da80eb209a0392070cf0d0012399c0068f0b0a0203843ec8dac81c301c47148f0d1e1614040798f0f01763c240048e670212041c78380ff1e0a0f94070810c81ff0efc07f410d87ca32ea07fc07101fd041e001809503ce3c440ce80bb1e12109408380df052e099c1408ef91dfa182439583690e5e3c142da835b07762982084c009074625c2083c0bb0006295c0ce8297022d03fe4298e2881ef05f471440e380e238a205dc0bb1d6e00240b98e66817702ec07140e18e1e1c9c43340bb80e238a478580e11e1a13ec20780091cce2fdc1f183f51e0a0ec407484330e4e418405d40e981e63c2a071cf0f095a0c62070cf0d0012399c6d6803d001a1adc78540bb87f63a72038c00901c500ee0048e67002b066c0b98eb68023481482d85c080133a740088009002a3c2c0798f0501c200ec0838eb709ee03da01dc0151e0a3c341d88f0a8023004475b803b02ba36b201dc07102b600ea008c0110a0e0022008c09700ca02ec78380151e0a000c212819b1906004406f8f09091e099c04981871e16102c07990f881cb010437840bb9d3a0e4c00a8f050012003423984e909de004475b80e91e15005678580bb1e0e3c34006840d075603943918e9d030e0052072c0bb1e0e114478640bb9802003400180ff020e3a7475b818d017638a41dc90a10d421cb407291d51b5903967858003037e3c3400484f701de0edc05840bb820e0392058c3e307ea02ec219405b87c60fb45fb8e2880133c2c7868501001100e61dc8f06801300e47828f0d1e16016c1d1800d00120eec7838e9d081a061c00a872308a10056814903f072a005485040099e16043478780391e0a0174786805b074636b40048e2902b60422004c0f3001a000c04a9043037e0f8c1fa8f090126102c21987270e4a422c65386f123be002476b83cd21ce094408b8efd03ce02c4781410d89ae00e478285e300b5042609380e480733c34785805b074604247878e9d031603cc20784fb001a049401c84e1091e04d475b825f0d421cb40864135801a041c0708a0d08660664393886b1e06418418a8136824b03cc38f8729021b038421941099d3a3c2c786850101e6016c1d180e102123adc083819b1906043450641099e16038402d8f0d0a0203cc1d180f7801a097c350872d087503a6184839881c3000c1f183f1037e38a205ec7ff0581016e7868f6308f6000c27540558fae14e201dc12500aa016a001c03b1d6e000c02dc1751c51000e001803b1d6e05cc73381090d1100ee00180c72461003678681451d39000e785800d007638a405e8f05000633046618411081a102c7888f071e12119c23483f51045000e786805b1b5a053c78585011756016c6d68f0b00063c440708f0704963a72070c0bd03d1000e00280031e1a016c6d6803b1c52053c07c8efd04de1ec474e40b180c621a405840bd9e1a016c6d6803b1c52053c785850101f23bf40db84010cfe1a0c357872d03da02f40d8832b065a3c0c74b915e8177102c784403b80b636b401d8f0d001a06dc78585010de21a0c39681751d6e03a478280e107c60fac05d40e1836e3c2c07080c702fa10cc733840b02f103a602d8dad1e1a00ec0db86f10d061cb47858501001a031c2e0817d0321016e786800d036e3c2c07080c701ee38a4280805b1e0a0fc40be81751cce3adc0748011021b3c24247840b038e0f2a02dc05b1e0e00340658cc119860d6c1dd855080b703dc7148f0d001a3c2c0868f0500b60f8c1f58f0906ba1f2c072405b9e163c3400688670e4a329c07b8e2902fa399c063805b02ea123c0088eb6821b03dc7148f0b07e2242c43340bba3ae3c2202dc0c702fa104c0c8400d9e163c3c00684fb1e190036787805b1e0e0034714808d00d23c2c0db836b01763c2c20781b7021a36b407d8efd04d23be40f687270e4a41bc34381351cd23c2209acf0b026a31dc3f48ed6826b0f8c1f884e506ba3c12086c18b1e16103c0db80e101960434393874708660f8c1f583f11e123c143c8887c821b00ec0db908b043902ee7888069036e3c2c05d877f0e4e1c8c08687450b6600e2086c1b720de) (ReplayFast.packedGroup 6 0x4fc477815d11ce008c07a858d0a2a07547b0415d88ca239208dc48508fe00e2043c11b010d054e6b0813f8d5a04fc5ea8f82827f04fc0a988c282b715c406b41538b1a231209fc0230ad6231c45f8465118104de09f866c826b3b1c35d412da06245ac2b38fd8824b07ac487411f8326175a08bc28f05550436265873681af04344a7871d12da04344a781010fb61f7c08b88bd1bce24fc402896102463f1c05e86db1f7a06840d48f510e063ec480c832f083a09e484280d70211045e08b810d82023e1c08f896302023ee449f88bd1b061b6c84b86e10e9a008c2b280f512ce144c092810d09e214a2086c96d021a0d1c093c21b1f25049601180f50b1a25a208fc1a71179045e0d2894e821b25840e584f312d204042c681078ad603d2080c96b0202257c4b4858f036613340e587e6820304040834109804603d2083c96b12da27fc16d894e820325b44b5810101ea008c4b1846512c104064b589ff0f0a17e42248929056204044b189690b1a197a080c33912d1004e312801281ff00fc0c781b481fb2c0c579846515b903de07a8023144a15ac5168465144503d607b80f514fa0694474829f144e2bec07a8a7d04e21ebc07b8c7109ae259432881ad15d614242b284cf15ea28d457040f581ee03d415f86db0dce3ee407b8afb144e25941be856515e903d607a8afb01fa289c18881cb056213141a3896510a6086c8e682fb1ac21bd41788fa11b0623a207ec1cb05da25942b281d113960ac4262834710a629e207bcafb15f23a6468a40f593b6272a079c5a71c7d03a67ea8a5e814302848a8855f0ad6009c52f8603133207cc18382d10dd2037e7de80c39f8e00e2057c5370a1a1312050c55f014217ec8288038814315b4576805580fa0b8401c4037891246b2019c1830d9900be44991a7080d00ae0ea88c68047008c32b8230803b00b400e8d6d03c100962d388850f564062011c5070056008c4eb855f1932166432b863f068a00242e4402389ae03cc276802b005e166432b80230abe15ac0578033174600dc02a856d014214dc2998fd707420092050c0230ad643fc5228027174603fc801822b069a2974317917a80ab15b432b80e8806716642af856d142e00cc1ee91d500a900ce2b5802b005e008c2af80a1016e15b406191210065030e01180b70cae16642e484ed0b7e0a342b580af0ada030c46b841f05b1030e2cc8800814313b4011802b005e157c32b85990ad602bc2b684ef039630dc7eb8ead014228341d083ac805f13b4277859903f200bc2af8a16805f13b427781f90146008c2cc865701be1fdc14485c8805703cc011913109ae00b400e802b005e0254061856b0ada02141c4855f025a223c58d80bf10ad03ce07985a50b32195c2e4855f0ad6169400e802d004603d405b90f30032465407e80a3012a00ac016809702a61f4a07ac8ab1172169c45840f381ee00dc07a856b0ada13b427781f9020216642af8027004644c427b810701e6460c5db87d7221503ce2d280030a7e3ccc798864901e60f1a083c55f004603fa079c09301e612ec71983eb165e218c2d581a1086d04062d280f50ad60bd407ec0fd05ed03fe13f810081fb157c2b685990cae113c3eb857903f6055207ac9d701ed00de2b68023226202dc07a82550d8a00da07ac0f509de13b40fc40f5804602dc362825501fa157c29b8fd72306008c05b860f226203d43e8916e81fb157c01180b71fae460c36291310a6e03f425c87d1017e19c40a581551f9a23ba07ec023016e14dc2fa85990d8a09545d780f481ef16942cc86d081d31f5c0fd40bb92fe43f44f340238736134c2cc85f50cae03a42af80230f86190424085e70bca17a4009862701fa02ea011c39b0abe195c26980a30176166407b80b1084202a4011823122a503de32b839b0b3208c41e940e981d214dc00d40e981ee134c12c80e881ef134c2cc85f50cae190400980e881eb15a421586710ade3f3456740a18ada00cc3c681dc804b02fc012403381ea25aa012cacd139e028456d85990066009207ac1df159903ae8658ae68067007c0198c370a0903a62cd85370abe453402b8a1081cb478449281d7128d038e85a89a303a2281200ac5250029038687281ad0ea502ee2cd8403052a02c607c8edc80e3122c658405b8bea1e7a027c2eb009d0136269901e8073013401c8b3c809b25ec0ea807d206e2d02024c1830a6900e62b58038807b38fc80790e30f3a169c2d88185053a06e201ccb43002e29042fe86130f161d7403e8b451f9a2d0401c8b3f110a25ea00bc01715222d045a1807d168a3f347d1857700770c2c7aa401796862d1400b89fe8073157c38b40178f0a1bcc7de801713c60afc16081cb068e086c17d8307019e0bac85340178466005c4bd90fd0dc21d342b2856b21aa2cfa00bcb4308922cf42af8b3f0bf6184c3c28fbd21fa25ea00ac8cd03a2230a008c0a310c100364c28a211495002621491848007000c0388e2900223c1400483e31859002600b8f0b01e602ec7848015082a062c04980091cce00347058e9c802f01c471480111e0a005c01c810f1e2209bc13a8efd17de3be201ccf0b1e0e00e41d58f0c807302ec784835320de047c7854017802a3c2c27f80f301763c243938f768023005c0388e29002a3c2c27f80bb1e120034008889a802f005478584ff01e6)) (q (ReplayFast.packedGroup 6 0x1268ab863f009104d60da86da825f1d34829898e818303044f0412581822cd2085cb5f08ca2cda07cc17b048d036e06d810b16e9036e06d8b691676119407c41219f7a418a08dc1f323620754192410b8ad62da406dc0db167503e60118b6281b7036c2b88ae906e626446bc86e10e9a159424f8b6e81b72dd4060c10520a101460648050813b134424a4093856a0302047cc3b1742051c608402b924200ac467859103fe016c03e86230dca1f02015c09303fe016c03e89011242023c47183030b4600ac0e582c50dc61b9439a86230b1a246c2fa80130ada1964320847b09a23f2c486402b83fe016c03e8921013a246c2c686230dca00ac162409d811e238c1818093025207fc02d80130cb20e442b68347098a157c0ae847b0d9a0fe409f8d2b11ee04946c54093924223d42c781ff00b601f47c1405b8046246c01580231236016c47a89210a92240202dc1ff00b6233c48084cb124216447c1405b83fe134c049808f11c60c0c2d18129013a187c53a805b01b5027604788e3012624340b2809d00b61ed406dc91b0056306204ec16d182d024e0ff89210046246c28a858d03963892047c32b120202746f580231242163448d408d8126023406d8c91011e27fc45940db81b6024e0468c9113fe024c45140db83aa023464889ff1005024e648808d0abe419c37c40918abe02c2047cde30ede161a046c091011e023406d88788123046c0478091012620dc17f86f51f4206b44468023113a35e43fd409398be03e404980910215046e02680f882171bdc3b185890aca1be207ccc5b10e9036e2db86a3212e317a06ac1b30396172c596859314b5034e18d879681a3166c2e440c9a20a0992062c60d031902b628587e3076623ca054c95d035a266204ec9f5122902661028d111065021e0518e4080bf144c1ea405782ba026406a8d8a809b015c2b58d3305e204fc02f8129010e02742b280a912fe25f416086e10db61d34026892d0b2a0e2a026cd331f7225044be897f0a261f943f0860505e204fc1958233014603142d18979215e06d41a8844703ea07dc2b880d700920dd415886690cd6013436c811b054239ea054c09d1a660bc409f805f0252021c05480c5015a26243df90cf132502b61b9815a815315c469981e305e204fc7dc85f301ae11fc1b9859b187a398c4a3824d1312134419880e306223a1204ecd3305e2017c094813f010e02746188e8d015211fc0ad40a992fa3ba449680a30b46013408d815a813b34cc1788741027e04a40a5405f8ad6017c69982f1027e021c19b896f0f6e25f2030ce191825017e69982f1027e0474094856b0ae2035c1c38203073d015e2b2805680bb0e1c1c680590df9015e2b88d3305e23ee402e8061013a060c02b80a90a6e017c12981e280af027402b80ad0a6e11b41c640ad9a660274178818300c23ee4054c201013202b40f988f6813b027415880a8815b046446940a99a660bc408982011f72195405486cb00c2034c469860303e602740518345060e0b4437491b107d102a6262809d9a660bc41ef90fd0dc21d341008ed107d1018669982f11f72082c1038ec704123b3c01080c900c204d4243820107be185428c85a70b0501763028d3305e23ee402e820b040e3b1c1048ecf004200d43e480c901ba3f641d0847108e610f422584d700c204d411b814b0d62232a030c0a90156028c19f405d8c0a34cc178815300ba04a404e806108e234cc1788605025219a42f985ef01a234cc1788129071e052c0ae4061815a34cc1788605025202740d480f91a660cec33482b10ad6171465a8bc7097202fc07a8061062502b669982f10c0a04a404e80ad01b6042c4ee869a821711c4225816b0d35036e2b582b103c502b669982f10c0a04a404e81a908e634cc30282f10252113406d853708e212ac05640db9a660bc40f18ecb22a2430467f80ad829602b40ae40d18a6e0d7a04ec4a3234e224c0448183018e11c4225816b013a18ec0ae409d8326083473181451c75017669982f1025206f40a58d3305e23ee40a9866900ba18142f9809c815b27144e68750813b32e4056809d02420ffc46840ad85821b8c35382bd0742460c0f286c300fa06040b2890903e6235202ec6051a660bc45db80d10196036c212805d0cd211bc361816b0bee06a419d869b0a1a02b4097405d8f92017408541538c0a34cc17885f302a6469c34781b706b606c40ce91d8836334cc17891a71afa39cc73883b7036106de69982f1234e04a46be8e731cda0ebc0d8c14f02b9054e69982f1037206c40a981b68363128c44987690306399400381b1047e396a0dcc1b9037b02247ec80cb0e7506e647b81b782ba04a46be814f1ce5034e06986d4836b180c37f90af0a8a10f47e841b19ce2001c736855b1cd5067624e916482a70a9c49b83b5075e3c4a0a6c2f71036054a0a0c1e70689034e0d4814d033a050406941a9845226dc10982111cb506760a68d90833738746e441999ac210ac06b41938e123a9c09e8e7a832345041868e13041a1dca0c7c79b0581063638582e882fb057409f81d50aae23fc0ea82bf0dc61cd4370874d06e614bc24f852b0c42173c2318565040105e6265812302c70754162819702c61b8a0bac3ef069105760ae88ea82cf3da43f386230522072c37d8e2d04b905760ae80f51fea04fa0aec56b11da) (ReplayFast.packedGroup 6 0x274440380a90ca2032c4d780c501ab06940ae40cb83aa01b40f980d50f32432406580bc81ab0c342ff851319fa3eb43d387a903b2073c7de83230dd61d6c2a082c102060b4c1aa813d030e06c2067c6230dca1c543d386e90bfe144c7b2901905820b4c86e80cb820616cc2d8813d0325032605780b7137a032407a805f01ad03262b580a8818b09f405440b7815215ac07a80d70c420452058c565015102be02680a9815202bc0588109010600a43c280b70e2902c605480b1004602be03e80a9018a02bc06480290f0a1c540658591139211944e340cb95de119456c40c9815203dc2fe86130f0a3ef406490fd020103267e389c6818b02bc00180f4815f02a404180290f0a1284057866f016f16340378ad8815f02bc05440b181ea02be91281008153186c0118af1098e02a44e780d703a21f9c2c88afe8153000c30d40a5835a012204ec08300fa0cf204cc47d01a902564568ab48123134c64940878366072c039405d837e16441cb898080b3430402e40578c221e147de82bf1f8e1c6a009c81d1fc62062008c30b0146059a001c0130022072c03980028027157c2b580270006011400881cb057e1b8436d875d1ea2004c5608519158a17fc2d390bf0ba200962a084d70345004e2b580110396157c0138023035a2e0c5c385ff01e5000e2b580450022157c0118ec705ea000c00c8057015100460088059006216842af80251066021c2e380130bea2f8c051809d02de0114290856d0ad6008c2bc875122da11ea043c26504b618cc31f82270b9241042014059804a028c2ac40258022029c04a805912260c9c2b680250abe113a02cc0a300220fe42988025012a0b24022856d10a615ac009855f0b420e442e388511a561e4c38580310af205540a640258ad6011400c88c9064215b442980110026157c2d085f5004a3b3c2e38257086219041fb82f51e4a3c9c5378f230222370a012c55f0b4200946958851107900962b580450032157c01380230ada006402c911d221e445488680250545016636a80a8802315b400887d71225004680180a30022157c2d080870ab100462af80110b8e2144695900300b2244c2f680c480b300442d085c70c6609948018e470c4a17d42988059185a07141ec4087816230b2008c56b008a0bd40084057804e03a40f981ad143d00462d0855f0ada024402b80872456214c00840919a5608e476788510b91021e2b68023016e15ac2af800301d2021c001802703e628b451d842f0335021e05b80230ad6011405440578ada157c30382071226147c2b5804505ea015c4298023016e021c00180e9004e168404885c90fba02640f98a2d0fe633ea04cc0d70b0233ea048c5c71ac206b44ae40878b8633d40cc40578b42181c0434045804616842fa8e150606196404880d900ae026405280d309aa0112052c5a105621e046cb40998b420ac46cb809101320abc052900b098a14dc1ff409981b2385402b80d322a1015e2d082b11b2e169406c856d0abe15ac04886590606008c2fa80dd0196109c05580130552190404280af0c0e02647d9834703960324175847b017e015a064c0cf08560c1c0758f5501f902ae3fb8fb3004202ac06441dd90a613120e4c28920ba16fa06cc5a10562365c2af80d905164542048c56d0cb216842fa83030c3e190404e82b1039247a40488260839319642fa83030c3e454408b809d0391015e094805683931c2c815822e838f0ac432c83030b4217d41a381b3098a004c32083f90c0e3ecc6cb419da03231c420e830d0e0e1b9433a832f057e3e74078818b0339046e71582168093046c54c8a9b009205ae0e590f68093012401c8a9b02d6136454784d702362a640ee81c700322a4c30680b70ada134432141c783ba2a5c08d8a99009201f454a9067207a1e120b5c11b15322a6c0ee86d71635046e4a8856b152607540ee8a950236284c15f86db0dce254430189f91f49046e0398a990ca201240e3828480e7227c014404992a2012454c8023152607748da8a94809307240118a9312a207740f080491bce2a5450981f303aa180c1198513105e046c8d88a9b00e61afc3748765042a3e947c2826f062e16c40b5404983c216742b8804911b2254453b807500462a4c0ee8a950a2607540f281df03d20e9c166819683d3008c6d38777059a361a0efc023197207a4236835b03bd07a68c1850683cb008c6d58777059a362a0efc57b03bd07860118a93137e077454a89511da21d8437290fc83bf129c6d241dd8abe2a4c0ef8565153200a43c28fbd03ba0afa0efc55f1526020c2b28a9883bb07544a841c98ae229da0e3c1a7007106fe05c892c80af015c06b41bd87ba475448941b9a38a27a20dbd0d9005103562418038805306dc3a581b9037a27fc06a81b70c2e11d425f81bf159e2c040148adc837f11f45888b570576430a0dec1b70046185c4ff80f508fa2d320dcc56701ab06dc01186130bf627fc5c68b970b1a184c2fd89ff036e008c5c685cd0d6a036c06a8409073506de30b86130bf627fc307911d0ace20c20acc5f502b1023604683ce8363023450a41a9811a437a007c08d001d067e046819e833b02343e34193811a1ec20c6c08d10e10606046869682f70234331416d811a42120b5c08d20ad056e046878682a72e4c3c48b7a828b05140d381a51539051646d81ad1209))) (q (q (ReplayFast.packedGroup 6 0x486c0024007800a214c0028021003a0544004802d000e01c400485f50be61e82003c0151832309411f8006805b003c00285f50ba617cc2ec8a0313d615d41b98c2f00a60d84238401d8012008400280150bea18e42f986350306224c13281ff008200b2004c5a5007e135c0178b1b090e00fc21480150c72010c00e80310011010e01f802f0226010c025802105d6001403f85a509ae2c6c0f383570916005469d832d1a19012e002807f002a18e431685f30efa022c0a04043805e122c00280150bea17cc686857310a6486c29d854f180e32c40738cd4805f008400286370c5a00f4007802f02a230ec2878098805f001431b8635030600bc0d9403f807e00142e985d9077a11aa020c00502a204a201fc03f001e02646b18ec900a900fe31b862d0a110086010803d800a0ef490c40219a4200f468c80211a4900f6690800f007a0e9468b403d800a18dc2fa863500a60e1c1c6835d10a6100a010c005021e0ef468b83b1001d002631b85d5012e026c06681ee800b4864021806309ae00542fa86390c5a17cc31a80050ace17242d2800909c634ac03b8bac8013001400a85db0c7218b400483450f262ef2004c0430c5a005431a85c90ace0024031400580860e8c00a862d0c6a17248f98567077200146a48d0d1ac601040108cb100d600fc08886811aba1b6411a81c919e5008600a8d0d0086159c1d185f50c5a18d40f181bb04660acc66a400580860ee42fa848b000a010401084a9185d00162458043002a0ee42b391f30c5a18d42fa803d0cf240fc00281e31d9606ec11980911d5a00540478c2518721dc460e4005800a010c00a862d0c6a17242d2856700c6135c2fa86390be6012c0e4807784ba1e8458d80e2809700142458063183231140a3825f20ea31aa01ec043074600542fa80790276051c0478c4d0eee00fc01e400580860ee4046848b002a010c8f983a30bea01dc393908b000a01e403d813b011e1ddc025408d802a18b431a81710b9101de00a804323e60e8c2fa807703c608cc0028091011a010c1d180151a121c84682409180860e8c00a8090800b005400280411a02351c6638d4518aa102c13581470325024668082b3198d02361598ccd0e42334203bc015008647cc1d185f30042012c03d8679207e024404680a90e42334462e814f0b7201dc16387a51a4102a602183a3009601ec34086d90cf240cc81f8c59195233340a3825f01fe0b2c5ed807719020b1c6758d3506560c7a048c015009634046a38cc71946351462a840b04d6056a021c043001e024400a85d30c5a18d42ec84710b92043c90440918086003c00a862d0c6a17245e683ab07622f140878bc280872f4403180150bea486421280a91a1a35241c391fd06b622bc1f18c0711fa43046308c3b0122010c65840a9a486003a048c5550095010e11f8042811b00546848bb902223412042c54d0ae501ae00a832880c7174c2ec846e80af048c521404b8096015c5d68211191d015e10982dc809700545dc8c97041e32f201fc213116d00f600a8c9701da01e40a38c448063005425286370bb212d42f98635012206cc3f6402180422f0c0258bac8043010401f8ca2802b00f40108031002a174c2ed82e5066a182a01ec0150bb215541bf40218062005429d85f50be602d40f185670b86003c01e83352422008403187a1013217d42f980570f41018e6568c45193e32dc647841105bd015e2fa8013013900860188335001e17d40f180150d9215742aa8021006a0e34056894d01ca0c44071403d802a159c00785f5016a078c2f98c9b0f42020c38d847d1a4900c601880b50f6617cc17a85f503c6326c3a980e522b2038c1868d1280631ecc2ed8031050209fc3c940318bea02d43e781e3232a34a4908803101c22eb2018c0b50bb2005424c800f0bea078c5f292110bea038200ac0150bea174c2f985d91ff615ca016c7a118310056018802d0be602d42fa81e3181248fc17b8015029e3492016c5f3006217d405a81e3005a00ac3d08bad0292427a016c0b5005a17cc2fa81e308b60f8c02b8bad191e32b464d80630b8615cc0778335196e0e8c64f82790079015e05a85f501c6434c01880b50bea00542fc8416807b062404640318bea02d40f18031005a18dc2f98c99007a1e846478cad19621404074403d816a020c88485f50c261e147de82c10916015a018c02d016a18dc2fa85db0bb23a5c3c981e305d60a0484487cf2422466c5db914d0bea17cc0d987a10ed61872016c0b5006209fc2e985d918fa03ec010802d010a3e6410482b71f6a483c06940319a4e09fc05a85f50ba617641048205058e0084018803508de11c48c183a3105204ac0a58ba9002a311409b8c18801f02a402680b1015e00f453f830b007a29fc03580a9001e28a46f380d4801f00f453f8ad7015e211c03584f70152183c30081231f8e069436d86e31f7a06847a887350e061d0c326864b065e2b8c26e8fcb001e1ce424640af807a02c457e406b8152159401e80af00d5017e38a86230f4e067201ec0af018a17fc05b803d0152035c2b580f503aa40ec71f8a80807b02a42b580f501ae031402f82330a76169c2d8919d109607542ff841b0f3a438c01e900f053a061408d81a505ce010489c40c58152041c58080b70b1a1c443a6905301ad017e054856b016e03d406480d700be) (ReplayFast.packedGroup 6 0x1fe4866803a811b006c12b83388117020c01487851f7a01cc7e390aa80e701cc0414063895e005a02bc30b1f9a1e8c25c8fec809f2d2c09184cb1f0602340458ab700ae2e4c5a58063002e05940448311009e299a031c08d0b16022c55b8063060605a2046c097011a003c0458ab70c3e2d2c5048deb01720dbc26881690606024204bc09916f502365bd808d0932112c04c408d811a2dec04b8099802e2e4c0ba8b4a812f009c3068b930d86135c5a58fc70db63d4485f8b8e811b2e4c53386010622054c00b808d004e26840f9818f02462d2a046c44b0931022e045832b011a2e4a045c32b102a06b45bd8e2f02be022a048c59b0cb2015202bc91b0232162c5a580910c3e133c16086db0dc6425c3538e2f034a057c55b83010b6e015c11e8a028123246c00b8119058205940d286db156e425c32d84b70e32088a047c8890582057c36d86770961023600b8ab706160594045cb4b0113048c444407f8b46134c02b407b94e20c445cd403d8a96154c01e4079821a10fc03bc743002d01ae05f83c1001d001600287c280c7001453a405d800a050a02dc00509bd015e00287b480ab0014320403d800a17c201bc013001e008c001803d0a3a026430b807d00aa471401b89810faa24b201fc4d1002d00f6009855f0026003c0118599007a14e40e580992212238201bd1c5006d00f60078013004602641b680550006442430887850c9e008c03e882d00ba00dc0918fe6806f1e147de80bb006e291c43f89b2806f1e2c3ae87851f7a07cc4548fe121fa0d9c42f401380260062010c0f102d9004e01e800f0026058404c4013807e00f401080370026020c2fe86110f0a3ef416084c90f9a16940d7809c807f020c5218057238500f6041800f007e026401e805b1486015c261405b801e020c01f8099108200840098cec807f1d2c01bc45b0043020c0078021006e06cc0e5803f090643d452c403f8366072c041803f1e9a29a201fc1b303960a1a01ec08314b23f8c01c40378042003c02a80050132020c32385a306061194521803d006e005a01ecfb70f063d443bd40378c3e1344636402181060084017ca690bfa13247e44021800a0c0c01085a314ea005c26987b502ca198487b81cb03b9008604181b3039643d4532884311221f9a00bc0db00c6008c010803716ce00bc6f38565131200fc00b403780c6005c01b802f004200f44c78de71286159406d898b147a033a023c567001d00f602380210079011e0ea8017006e00bc0318de70aca036c02d8a5100be450402387ea80b700dc08a4017806e00840318017154a008c2b28a9f154204544a9403f949e2cd45b2812303e602f201bc021002e00dc552807b002e16345514037804200dc03b803e806f15ac03180db005e379c01b805b0aca2d9452885930322011c58a403781b600dc02dc9890b1a263201bc063005e379c138830b0bfe1ebc32684d7073600dc03c8593146100de1e481f302e602f2017c021006e018c02d802f006e0084031805b0ae205f2020c373001d0086010804100521e147de80171f8e0122010c0630046008201bc07f00c601ac01b407f806e036c28881191b3e25e203dc56b153d01e62b58a4e806f00dc0078571002e01e203bc02300c501ae0118076806f01ac00b803700f306945524037820a00da03bc511166901ae09d81290232018c32983a3002e01ac03a801f08fe0694024406b8ad625e44c4847f0e25007e6c588931fb202242878751003e031c8f54063802e051403580630ad601dc0d68b5a80ef018c328827d00ee1b9403c807d0c4501e603b8fbd0e061b6c3738f5101b601ac2c6859500f20c343008c7120320b4c7ce832f05aa10740ca827901e200540b680cb0b6901e603581ad149901de6bc8fc712f101c6067805e80d7005c031856b153e488c551858d0c461b946bc895280c7005c0318a9d154a005c232804880c7005c0d68b610032010601482db01b500fe0318b668043005c0048083149d005e020801700e2013401f802101b6008c03580290f0a3ef48b087bc80e3013401f80db00e205ac0d9407180ee011c03840778082005e010804d007e00a43c2806f002d01c6026803f01b61a143d1406b93de47dc497404189ee013401f8021008201f40db40418c4213dc026803f01b6042c83b85910082011423289e080830134092803f808200fa031c58d16e101060228040808717fc333802708ee158c00740418082009c4f9804316ce008c06d90ed04e62dc2021c041004e27cc2ca81d7057e04bc370404193e601040118b670b2a075c15f86e10db60d6484b8b71043e47e407c87e6808343b42af914f16cd008601080410106293c0318b5b01b643d44ff804303961e141a386f3024d018e02080210106293c87a80538396012e3a581b2808727bc06d85f921ea27fc32f878504761bcc7c940418042013401fcb67131e00f67fa8b70804301340108a55008a008c4f990ed01b60f145b8402181b617e402280230ada003c01e90f513fe03040e880210f0900f61828a4d136a294c2418f528063120c2b6800e805f15ac483402da1a20ac40968692804324bc4c6802310fe261a00ec1c11652378c59840158e921cbc0c0818d00ce0b3a004c2c70031001e078818b02d9001600280150c5a18d42e44005807a001400a86390c6a002444580068013)) (q (ReplayFast.packedGroup 6 0x25dc01280271345006e00180110056006c2b2857b10a632e4035402b80060db401940298246093401540278ef22612002c00500fa13040154005800a009c01280290046000c5a6804914860c342b28b4703e6106405e86e902e61bcc8cb40298006008c328804904fa069447d4027800a0036001856b12f900160138039001a000c6f3802300921d2c00283130b2606944784005800625bc2b88565000a25fa006c029001900ae03b80028053009c01c80230006012401485930e9628bc42c896f0aca032c58540298046012403883131281003600186050aca292c4c28b53001a35e42898134804f008c05240258ad6000a011c04d000500762b28002803301040b14013808202e2008c571000500267b18002800b164c0188e1e80070014008807d00063e0a002c00500ba004c029801103a20022008c005003a008c009805500060142004c07d00061f9a002c0090092000c002904a801300440d6800880230064008802300aa0014091800316490026002800300123e0a00cc011035a00e4017800500460162008c59d000a000c01e80110051000e001803b006a000e0018025009d000e001856d005600b401f80190b2200bc03787a7006e157c01340378b4e14ec01b90bf19fa135c02b87c500c500b6015856d0046016c017802d088a0d22015c02b00b7164400c4059a29e013a014c1230051010e5c88a01156a027c4cf403d800a3e0a00ec04d0086326401e804d00e6016c091816500b2007484c8311005101ce08982eb02ad01660268012803b00bc0e8801c80a30014592400f80ea003a025c47f001d011e1d3800e808b11dc00740178962005a01ec4cf002d00de2258016806b000c0284005806a01f403d8019006e074c00284cb005d0016023804b00fa168c0518004806f00dc023804b00fa14542658045007a05dc84c40458c3e0cac03f81af008a16942c14045805e01fc0244037899600a201ac4cb003900ce03c898480630dc400740258b1a0062009c59d0cb200cc0128013008a0ac40184033804a0c0c15880450cb2167402c803509fa16f42e44013860601142ce801303b900c62e4808500d5009601282b10cb216742e48427085211ca012c2b10cb216742e48567230a454200cc019006e00940d68030804b009400c8037061601cc00b8033073a022203dc023009d01ce0198025003200dc1858165011100260049200809f0024027405d8012160202dc0090fe5015e004876c804f0024013405580121e82029c0090ae901460049068809700244fd4047801210b2021c00903fd00f6004917e8077002487f403780122b02019c00916a900c60048b82805f00244f5402d801227f2015c009141d00a60048b58804b00245cd401d8012260a00cc0090032007400b85df02ca1a14444401d801228745aa861f00320c0c32c80450b3a01542689069209500660048a0b003205a402781d7057e1b843a68b550fe221bc1b98047004d0066004801921fe37ac5aa4019804600242ef8b9b17060064538807b0c021e2400b844b09a2023a00cc00916aa177c5c1859f143a00645cd82eb0c1a05d402180170ada187c22584d1001e3ea404780b9060e0db4049911b0abe06f40ac91a307510066004802b0012008c0d38b828027214c36280508013002401b8012801300a43c28fbd001243f40098019008a00a43c28fbd003a183c2b684450372157c7e380290f063d443c5875d13da279c2fc8519217e169c012880c8033004c0048003003200a43c28fbd21fa1e147de8fc700920b6c4f6401d8046004e00e8013005a078c025402d80fa01cc7e68646803b004c00e80730f76164441f401d8e961d52009c013003a00b401487851f7a01cc2648053058900b60098073005d00760398646802700c42ce801d0026006418182b100590076051859d006200ec15888f9003a00b636885670b4a285c58d80ab09ae134c64e401d8b3a00140048033003a06cc1a384c500ba43840538955005900ee2ce8031000a012c0398009039600f4404803b1f9900f632b89ff0f161b0402e813304320a4406885a5048900760e5865713fe1e2c36080090c1e11b400e805d026615cc10c829101a216942dd87ad1ea900764ff87850eb201cc404801d0fcd00c601889ff01be1e12018c03100320ac418186590b3a27fc3c18f5105ae005c30f805509a206cc8a886591fbe045c8158260806327fc3c18f51007a0c1c7e084d70062370400b403d8062005c30f844b010e0f5c02b805b0f26070c01e852280af167405188b50572028c30f808709a2209402a870d014e04c2018cff700620c1c03991510d3d00ee03987b90076025200ed0f7003900c623c8fb70f0a1cfc32781aa8013002403986ab0062015c14381cb00123edc3c7878508ca09c4024898110fe071c4964057801211944c240318062002602b800900521e147de80230185015e00480290f0a3ef40398fc712f90026004808300ae24c44a2899b06221d3c37a9191132d015e0118056810700240458023109e020a045c00900e602844c940838586072c03990f5128d015e427845a8013002401bc56d006d00260398009128d00ee32b803b0b16015a039c08300521e1409081b300e6020c01487850eb2128404585a303aa02442c686a90cde0db403e8a3d011a0012048c06f130100ee014878f0e0e) (q (ReplayFast.packedGroup 5 0x15200dc04108c2018485c40178022012a00ac1a50075002e18682c1017a1b6c7de8f510dce1c0c80c8c7105a60cbc000841d04de065407881a9002a14b42da4007809a1ccc6384003803a000c0008007133a2e24000803311320c34005801b0aee3d5c80782fb041a1bd43758f9c801716bc0c8841d061a180400b86e90e063e7419780f1041a002c2be900e802f12e426b86010de6465c7c9815f092615f400b843d0645001e017813b00061804000802b046600d43f7802d061a26942d785ad000e0b4c7ce80210e061bcc08f40358056000400180350b1a00f401f8002806b08cc0008d7903aa1b8436d874d1ea2425c7fa852900a2145c7d8865d1f2500ae0008003009200d401f802b1af21b843a6801100ba090201fc30d000235e40ea81910db6432420e86e7031609bc07880151fea16d201ac02d126a16540eb8f2100e2450425c84f90eea2652001c0010006008e00e8a628007000400e89491fea29aa000c011004a169c000800312962994523804102461c02001c011004a169c0118003007e144c0ea82bf0dc21d3402f852a8007002401281a500062462011c009006a069409f40018b6216cc2ff80010a26008c0268063061a013c03381f3000e016c16940638002018c03685a70069018e01c80230002169c026851300c606d43ab805f093e00d2031c51303ea004402080670882110c03181d902f61b1c11280b908a60b0436d90971f250186310845708aa0184160406382720afa02fc01100bb010401c4023a136000601280008017062c27c817f05821b6c2e88491033d000600082330b4e008a000c5a70b6216cc2d2800100160c340c891630dd21bac0c58fbd0de61c1415f832f039a0a4414e802500ba01242ce85c880bb204417182fa8017009401f40018002009401d40018b6617fc186805d00ca000400580b305aa1e6437581db0e0a1acc8f3832e80bb013418685b10b6617fc0038f9d05a614f402dc05b09ae00843818323087a11ba010c021065d016e7098021830e0082003c6750dd61ebc382864d000e0cba027c513061a17fc168877303161ba437686eb1f7a1d743828d790a8a0cbc03480208013013c004402f805e0022021c0410fe9008e011804280b3008c040400382fa000a02bc02310e5015601187fc80a7008c3184051804620d2027c2ef00050136302800280931944001403f80462ad201ec023157500ee01189568073008c02440378046237201ac02312b500ce0118ab28063008c50c402f80460bca016c02312b100ae01189c2804f008c55c401b8f2a1b9c186841900bd004e4c280030036266c2b589a30ae20114009401b8036) (ReplayFast.packedGroup 4 0x2200940068001001e000c0038009000a00748fa800a800f000c00783870252001426581230082006409f80050246012c74640038006000400981a50019000e002800f001a002400a8fc7000e1b6c0218f5100064062003c00d00023f1c08686db087a3d4400e80071719004e00e8916801f003c000800d002600740d68b76802b000401140138002003c0028029008a00743a58b76801f003400e874b00fa001400780090017002c09180188017000400280131292048c005400f80020162006c039001a003c008804102f1003e000801d00590036000801d00650006012800f001a005401c801b0996048c7e386e10dc61d7439a8039004e000400881f30c060082007c049002a00e4006801b004a00c40918009006e04a400b8011001e007c02b40218a86151c2e7845f008e118a00ac0050246003400d8025002a00840048a690c0607cc029818e80430054012801b034a247200ac00502461b7400085ff0f4e0c2c325400d8036003400980250042251c0048015027d0086012803b000219ec80c400d801a006e0028123003600442898041032d006e010813f023a005c015862100220104609875f0e6a006a015c021027e004408e8041009642e2010c013000217fc004806f0f4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32419 : (runProg 6 (evenMask 217) (s32419,get4 s32419 0) p32419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h104 h106 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s32419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4184 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z943,(R Z5299 u117 117),Z943,Z943⟩,⟨(R Z1973 u104 104),Z6078,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3031 57),Z6895,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4636 u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1163 71),(R Z5594 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,Z6270,Z2258,Z2258⟩,⟨Z3357,(R (R Z7132 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),(R Z4866 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R Z5704 u117 117) u127 127),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u16 Z2472 16),Z6502,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3614,(R Z7584 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z5153 u84 84) u106 106) u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1744,(R Z5846 u127 127),Z1744,Z1744⟩,⟨(R Z2740 u61 61),(R Z6738 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4340,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1038 29),Z5443,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2018 71),Z6122,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3191 62),(R Z6928 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z267 14),Z4688,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1204 u56 56),Z5627,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R Z2321 u61 61),Z6368,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R Z7240 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z458 14),(R Z4899 u117 117),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5736,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R Z7669 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5181 u84 84),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1814,Z5958,Z1814,Z1814⟩,⟨(R u126 Z2816 126),Z6776,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4474 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R Z5466 u106 106),Z1095,Z1095⟩,⟨(R u57 Z2091 57),Z6168,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3210 126),(R (R Z7043 u28 28) u75 75),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4761 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5648 u117 117),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6410 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3512,Z7337,Z3512,Z3512⟩⟩,⟨⟨Z550,(R (R Z5092 u84 84) u106 106),Z550,Z550⟩,⟨Z1654,(R (R Z5770 u106 106) u117 117),Z1654,Z1654⟩,⟨(R Z2634 u52 52),Z6600,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,(R Z7799 u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z851 65),Z5241,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5996,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6835 u108 108),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z4020⟩⟩,⟨⟨⟨Z88,(R Z4540 u117 117),Z88,Z88⟩,⟨Z1126,(R Z5493 u127 127),Z1126,Z1126⟩,⟨(R Z2160 u58 58),(R (R Z6218 u75 75) u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3320,(R Z7090 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z334,(R Z4834 u117 117),Z334,Z334⟩,⟨(R Z1388 u75 75),Z5681,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2423 u43 43),(R Z6456 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3568,(R Z7512 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u29 (R u14 Z602 14) 29),(R (R Z5128 u84 84) u106 106),(R u29 (R u14 Z602 14) 29),(R u29 (R u14 Z602 14) 29)⟩,⟨(R u65 Z1695 65),Z5821,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2694 116),Z6672,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3783⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5269 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z6034 u75 75),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2956 121),(R Z6870 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4149 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4206,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z5306 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z6090,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6900,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z192 u84 84),Z4650,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1171 71),Z5602,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,(R Z6280 u108 108),Z2262,Z2262⟩,⟨Z3375,Z7146,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),Z4878,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1554 29),(R Z5711 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6514 u104 104),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3620,(R Z7591 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5166 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1760 u106 106),(R Z5853 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2745 u61 61),(R Z6743 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4362,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u93 93),Z5449,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),(R Z6132 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3198 126),(R Z6961 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4702,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1210,Z5632,Z1210,Z1210⟩,⟨Z2332,Z6378,Z2332,Z2332⟩,⟨Z3458,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z5061 u84 84),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5742 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6558 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3692,(R (R Z7737 u28 28) u108 108),Z3692,Z3692⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R Z5188 u84 84) u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1822,Z5966,Z1822,Z1822⟩,⟨Z2837,(R Z6801 u104 104),Z2837,Z2837⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4494,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R Z5471 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2105 u43 43),(R Z6184 u75 75),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7055,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4774 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,Z5655,Z1358,Z1358⟩,⟨(R u62 Z2365 62),Z6420,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3522,(R Z7355 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u16 Z557 16),(R Z5097 u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R Z1658 u80 80),(R (R Z5775 u106 106) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2642 116),(R Z6614 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3754,(R Z7827 u108 108),Z3754,Z3754⟩⟩,⟨⟨Z859,Z5251,Z859,Z859⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R u120 (R Z2928 u104 104) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4562 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5498 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2232 107),(R Z6232 u75 75),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3324,Z7098,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z338 7),Z4843,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1393 u75 75),(R Z5686 u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2428 107),Z6468,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3574,(R Z7523 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5134 u84 84) u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1703 65),(R Z5827 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2700 116),(R Z6688 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3789⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5273 u106 106) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1927,Z6046,Z1927,Z1927⟩,⟨(R u121 Z2960 121),(R Z6880 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4229,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,Z5432,Z976,Z976⟩,⟨(R u7 Z1987 7),(R Z6102 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6919,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4666,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5610 u106 106),Z1182,Z1182⟩,⟨Z2296,Z6352,Z2296,Z2296⟩,⟨Z3385,(R Z7158 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z436 u75 75),Z4884,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u29 Z1566 29),(R (R Z5716 u106 106) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2507,Z6532,Z2507,Z2507⟩,⟨Z3642,(R Z7596 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5171 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u106 106),(R (R Z5859 u117 117) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 Z2781 62),(R Z6753 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4431 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5456,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2048,Z6140,Z2048,Z2048⟩,⟨(R u126 Z3202 126),(R Z6993 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4716 u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1223 120),(R Z5637 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2344,(R Z6386 u108 108),Z2344,Z2344⟩,⟨Z3489,Z7308,Z3489,Z3489⟩⟩,⟨⟨Z514,(R Z5066 u84 84),Z514,Z514⟩,⟨Z1633,(R (R Z5749 u117 117) u127 127),Z1633,Z1633⟩,⟨(R u116 Z2589 116),Z6572,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3707,(R Z7748 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u16 Z783 16),Z5211,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1829,Z5978,Z1829,Z1829⟩,⟨Z2842,Z6810,Z2842,Z2842⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5483,Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R (R Z6196 u28 28) u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7059,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4802,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5664 u106 106),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u126 Z2382 126),(R Z6430 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,Z7377,Z3531,Z3531⟩⟩,⟨⟨Z586,(R (R Z5117 u84 84) u106 106),Z586,Z586⟩,⟨(R u1 Z1668 1),(R Z5781 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2647 116),(R Z6636 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3760⟩,⟨⟨(R u26 Z875 26),(R Z5257 u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1897,(R Z6014 u108 108),Z1897,Z1897⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6851 u104 104),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4576 u106 106) u117 117),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5504 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6248,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3328,(R Z7102 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4849 u106 106),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1439,Z5691,Z1439,Z1439⟩,⟨(R u107 Z2438 107),(R Z6476 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3589,(R Z7542 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z651 u93 93),(R Z5141 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1724,(R Z5833 u117 117),Z1724,Z1724⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6708,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3806⟩,⟨⟨Z924,(R Z5288 u117 117),Z924,Z924⟩,⟨Z1937,Z6056,Z1937,Z1937⟩,⟨(R u121 Z2964 121),Z6887,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5437,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z6114,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3106 116),Z6923,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4673,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,(R Z5615 u106 106),Z1193,Z1193⟩,⟨Z2313,Z6360,Z2313,Z2313⟩,⟨Z3422,(R Z7181 u75 75),Z3422,Z3422⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4890 u117 117),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1578,Z5730,Z1578,Z1578⟩,⟨(R u57 Z2518 57),(R Z6542 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R Z7613 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u43 43),(R Z5868 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6760 u75 75) u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3875⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨Z1082,(R Z5460 u117 117),Z1082,Z1082⟩,⟨(R Z2055 u56 56),(R Z6150 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3206 126),(R Z7037 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4732 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),(R Z5642 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,Z6400,Z2348,Z2348⟩,⟨Z3501,Z7325,Z3501,Z3501⟩⟩,⟨⟨(R Z519 u43 43),(R Z5071 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1641,(R Z5766 u106 106),Z1641,Z1641⟩,⟨Z2611,(R Z6584 u104 104),Z2611,Z2611⟩,⟨Z3727,(R Z7771 u104 104),Z3727,Z3727⟩⟩,⟨⟨(R u1 Z823 1),(R Z5218 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1847 116),Z5986,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2850 u56 56),Z6815,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4513 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z5488,Z1119,Z1119⟩,⟨Z2151,(R Z6210 u75 75),Z2151,Z2151⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7064 u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4828 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R (R Z5668 u106 106) u117 117),Z1369,Z1369⟩,⟨Z2404,Z6440,Z2404,Z2404⟩,⟨Z3550,Z7494,Z3550,Z3550⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5122 u84 84),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u1 Z1678 1),(R (R Z5788 u106 106) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2658,(R Z6654 u104 104),Z2658,Z2658⟩,Z3776⟩,⟨⟨(R u26 Z884 26),Z5262,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1919,Z6026,Z1919,Z1919⟩,⟨(R u121 Z2952 121),(R Z6858 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z4587 u106 106) u127 127),Z163,Z163⟩,⟨(R u7 Z1148 7),Z5590,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z6262,Z2254,Z2254⟩,⟨Z3351,(R Z7123 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),(R Z4861 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u29 Z1461 29),Z5696,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u16 Z2458 16),Z6490,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3595,(R Z7568 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5149 u84 84) u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1734,(R Z5839 u117 117),Z1734,Z1734⟩,⟨Z2729,Z6732,Z2729,Z2729⟩,Z3825⟩,⟨⟨Z938,Z5293,Z938,Z938⟩,⟨Z1968,Z6068,Z1968,Z1968⟩,⟨(R u57 Z3019 57),(R Z6891 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4187 u84 84) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),Z5301,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1974 u104 104),Z6080,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3033 57),(R Z6896 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z189,Z4644,Z189,Z189⟩,⟨(R u71 Z1165 71),Z5596,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z6272,Z2259,Z2259⟩,⟨Z3359,Z7138,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4867 u106 106) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1541 126),(R Z5707 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2475 u64 64),Z6508,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3615,(R Z7588 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z705,(R (R Z5155 u84 84) u106 106),Z705,Z705⟩,⟨Z1750,(R Z5848 u117 117),Z1750,Z1750⟩,⟨(R Z2741 u61 61),Z6739,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4344,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1041 29),(R Z5444 u106 106),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u71 Z2019 71),Z6124,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6946,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z270,(R Z4691 u127 127),Z270,Z270⟩,⟨(R Z1205 u56 56),(R Z5628 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2323,Z6370,Z2323,Z2323⟩,⟨Z3451,(R Z7241 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z4900 u117 117) u127 127),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5737 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2556 u117 117),(R (R Z6552 u28 28) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R Z7733 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R (R Z5182 u84 84) u127 127),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1818,Z5960,Z1818,Z1818⟩,⟨(R u126 Z2818 126),(R Z6796 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4486,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R Z5467 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2093 57),(R Z6172 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3228,(R Z7044 u75 75),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z318 71),(R Z4762 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z5649 u117 117) u127 127),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u62 Z2360 62),(R Z6412 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3517,(R Z7338 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u16 Z551 16),(R Z5094 u84 84),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R Z1655 u80 80),(R Z5772 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2635 u52 52),Z6602,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3741,(R (R Z7808 u104 104) u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z853 65),Z5242,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6839 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4545,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,Z5494,Z1127,Z1127⟩,⟨(R Z2161 u58 58),(R (R Z6220 u75 75) u108 108),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3321,(R Z7091 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z335 7),Z4836,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u75 75),Z5682,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2425,Z6460,Z2425,Z2425⟩,⟨Z3569,Z7515,Z3569,Z3569⟩⟩,⟨⟨(R u29 (R u14 Z605 14) 29),(R Z5131 u84 84),(R u29 (R u14 Z605 14) 29),(R u29 (R u14 Z605 14) 29)⟩,⟨(R u65 Z1698 65),(R Z5822 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2695 116),(R (R Z6674 u104 104) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3784⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5270 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,(R Z6036 u75 75),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6871,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4216 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z969,(R Z5308 u117 117),Z969,Z969⟩,⟨(R u7 Z1981 7),Z6092,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z6901 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z194,Z4654,Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z5604 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2264 u43 43),Z6284,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3380,(R Z7147 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R Z4879 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u29 Z1557 29),(R Z5712 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6516 u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3632,(R (R Z7592 u28 28) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5167 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨Z2772,(R Z6744 u108 108),Z2772,Z2772⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R Z5450 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2024 u104 104),Z6134,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3199 126),(R Z6972 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4704,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 Z1212 120),Z5633,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2334,Z6380,Z2334,Z2334⟩,⟨Z3469,(R (R Z7274 u75 75) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5062 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1606,Z5745,Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6560 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3694,(R Z7741 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1823,Z5968,Z1823,Z1823⟩,⟨Z2838,(R Z6802 u108 108),Z2838,Z2838⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4497 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R (R Z5472 u106 106) u127 127),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6188 u75 75),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7056,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4776,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1359,(R Z5659 u117 117),Z1359,Z1359⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6424,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3524,(R Z7356 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u16 Z559 16),(R (R Z5098 u84 84) u117 117),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1659,(R Z5777 u106 106),Z1659,Z1659⟩,⟨(R u116 Z2643 116),Z6626,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3756⟩,⟨⟨Z864,Z5252,Z864,Z864⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4566 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5499 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6238,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3325,Z7099,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4845 u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1426,Z5687,Z1426,Z1426⟩,⟨Z2431,Z6470,Z2431,Z2431⟩,⟨Z3575,(R (R Z7526 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z647 u78 78),(R Z5136 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1704 65),(R Z5828 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6690 u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3801⟩,⟨⟨Z917,(R Z5275 u106 106),Z917,Z917⟩,⟨Z1928,Z6048,Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6882,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4230,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R Z5433 u106 106),Z982,Z982⟩,⟨(R u7 Z1990 7),(R Z6104 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6920,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4668,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1183,(R Z5611 u106 106),Z1183,Z1183⟩,⟨Z2299,Z6354,Z2299,Z2299⟩,⟨Z3386,(R Z7159 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z440,(R Z4885 u117 117),Z440,Z440⟩,⟨(R u29 Z1568 29),Z5726,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u57 Z2509 57),(R Z6534 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7605,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),(R Z5172 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5862 u127 127),Z1765,Z1765⟩,⟨(R u62 Z2789 62),(R (R Z6754 u28 28) u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5457,Z1076,Z1076⟩,⟨Z2052,Z6144,Z2052,Z2052⟩,⟨(R u126 Z3203 126),(R Z6994 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4719 u117 117) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u120 Z1224 120),Z5638,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2345,Z6390,Z2345,Z2345⟩,⟨Z3491,Z7309,Z3491,Z3491⟩⟩,⟨⟨(R Z515 u43 43),(R Z5067 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1634,(R Z5761 u106 106),Z1634,Z1634⟩,⟨(R u116 Z2590 116),Z6576,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3708,(R (R Z7749 u28 28) u104 104),Z3708,Z3708⟩⟩,⟨⟨Z811,(R Z5212 u106 106),Z811,Z811⟩,⟨Z1831,Z5980,Z1831,Z1831⟩,⟨Z2843,Z6811,Z2843,Z2843⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4508,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R Z5484 u117 117),Z1113,Z1113⟩,⟨Z2140,(R Z6200 u75 75),Z2140,Z2140⟩,⟨(R u126 Z3302 126),Z7060,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4803 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5665 u106 106),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u126 Z2388 126),(R Z6432 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,(R Z7378 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5119 u84 84),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5782 u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2648 116),(R Z6638 u108 108),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3762⟩,⟨⟨Z877,(R Z5258 u106 106),Z877,Z877⟩,⟨Z1898,(R Z6016 u108 108),Z1898,Z1898⟩,⟨(R u121 Z2949 121),(R Z6852 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4582 u106 106),Z160,Z160⟩,⟨(R u7 Z1143 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6252,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3333,(R Z7103 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4854,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5692 u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2440 107),(R Z6478 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3591,(R Z7547 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5142 u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1726,(R (R Z5834 u117 117) u127 127),Z1726,Z1726⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6713,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3821⟩,⟨⟨Z926,Z5290,Z926,Z926⟩,⟨Z1955,Z6060,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5438,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6116,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3115 116),Z6924,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4674,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1194,(R (R Z5616 u106 106) u127 127),Z1194,Z1194⟩,⟨(R Z2318 u61 61),(R Z6362 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,(R Z7204 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z453 14),Z4892,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1584,(R Z5731 u127 127),Z1584,Z1584⟩,⟨(R u57 Z2525 57),(R Z6544 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3651,(R Z7614 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5177 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),(R (R Z5871 u117 117) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6761 u75 75),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4467 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,Z5462,Z1083,Z1083⟩,⟨(R Z2056 u56 56),(R Z6154 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3207 126),(R Z7039 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4751 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R Z5643 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z6404,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3503,Z7332,Z3503,Z3503⟩⟩,⟨⟨Z546,(R (R Z5072 u84 84) u127 127),Z546,Z546⟩,⟨Z1643,(R (R Z5767 u106 106) u127 127),Z1643,Z1643⟩,⟨Z2613,(R Z6586 u108 108),Z2613,Z2613⟩,⟨Z3732,(R Z7777 u104 104),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z840 65),Z5220,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5988,Z1848,Z1848⟩,⟨(R u120 Z2857 120),Z6828,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4516 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,Z5489,Z1123,Z1123⟩,⟨Z2154,(R Z6212 u75 75),Z2154,Z2154⟩,⟨(R u126 Z3306 126),Z7082,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4830,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R Z5670 u106 106),Z1372,Z1372⟩,⟨Z2409,Z6448,Z2409,Z2409⟩,⟨Z3563,(R Z7497 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R (R Z5123 u84 84) u117 117),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1689 65),Z5817,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z6656 u104 104),Z2659,Z2659⟩,Z3778⟩,⟨⟨Z887,(R Z5264 u117 117),Z887,Z887⟩,⟨(R Z1920 u117 117),Z6028,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6859 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4141 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4588 u106 106) u127 127),Z164,Z164⟩,⟨(R u7 Z1149 7),Z5591,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,Z6264,Z2255,Z2255⟩,⟨Z3352,(R Z7124 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z366 71),(R Z4862 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5697 u127 127),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2459,Z6492,Z2459,Z2459⟩,⟨Z3596,Z7577,Z3596,Z3596⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z5150 u84 84) u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1735,Z5841,Z1735,Z1735⟩,⟨Z2731,Z6734,Z2731,Z2731⟩,Z3830⟩,⟨⟨Z940,(R Z5294 u117 117),Z940,Z940⟩,⟨Z1969,Z6070,Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4196,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5302 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,(R Z6082 u104 104),Z1975,Z1975⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6897 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4646 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5598 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,(R Z6276 u104 104),Z2260,Z2260⟩,⟨Z3372,(R Z7141 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),Z4876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5709 u106 106),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6510,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3616,(R Z7589 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z5156 u84 84) u106 106) u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1757,(R (R Z5849 u117 117) u127 127),Z1757,Z1757⟩,⟨(R Z2743 u61 61),Z6740,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4350,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,Z5447,Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z6126,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3195 126),Z6947,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z289,(R Z4696 u117 117),Z289,Z289⟩,⟨(R Z1206 u56 56),Z5630,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2325,Z6374,Z2325,Z2325⟩,⟨Z3454,(R (R Z7243 u75 75) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5058 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5739 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2560,(R (R Z6554 u28 28) u108 108),Z2560,Z2560⟩,⟨Z3690,(R Z7735 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z5183 u84 84) u117 117),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1819,(R Z5962 u75 75),Z1819,Z1819⟩,⟨Z2825,Z6798,Z2825,Z2825⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1100 u30 30),(R Z5468 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2100 57),(R Z6178 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3229,(R (R Z7049 u75 75) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4764 u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5652 u127 127),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2362 62),Z6416,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3519,Z7340,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z553 16),(R Z5095 u84 84),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R Z1656 u80 80),(R (R Z5773 u106 106) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2637 u52 52),Z6606,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3750,Z7822,Z3750,Z3750⟩⟩,⟨⟨(R u65 Z854 65),Z5247,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z6002,Z1876,Z1876⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4548,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,(R Z5495 u117 117),Z1128,Z1128⟩,⟨(R Z2162 u58 58),(R Z6224 u75 75),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3322,Z7096,Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4839 u106 106),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1391 u75 75),(R Z5683 u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2426 u43 43),Z6462,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3570,(R Z7518 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u29 (R u14 Z609 14) 29),(R Z5132 u84 84),(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6680 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3786⟩,⟨⟨(R Z913 u84 84),(R Z5271 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,Z6038,Z1925,Z1925⟩,⟨(R u121 Z2958 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4151 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4224,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R (R Z5309 u117 117) u127 127),Z971,Z971⟩,⟨(R u7 Z1984 7),Z6098,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6906 u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z5606,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2267 u43 43),Z6292,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3382,(R Z7148 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),Z4881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,(R (R Z5713 u106 106) u117 117),Z1560,Z1560⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z6518 u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3633,(R (R Z7593 u28 28) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5168 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u106 106),(R Z5856 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 Z2777 62),(R Z6750 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5452,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2035,Z6136,Z2035,Z2035⟩,⟨(R u126 Z3200 126),(R Z6978 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z296,(R Z4706 u127 127),Z296,Z296⟩,⟨(R u120 Z1217 120),(R Z5634 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2336,(R Z6382 u104 104),Z2336,Z2336⟩,⟨Z3471,(R (R (R Z7283 u75 75) u104 104) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5063 u84 84) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u16 Z1614 16),(R Z5746 u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2585 u58 58),(R Z6566 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3696,(R Z7742 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z5192 u84 84) u127 127),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1825,Z5974,Z1825,Z1825⟩,⟨Z2839,(R Z6808 u28 28),Z2839,Z2839⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4498 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,Z5481,Z1104,Z1104⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6190 u75 75),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7057,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4778,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1360,Z5661,Z1360,Z1360⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6426,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3525,(R (R Z7357 u28 28) u104 104),Z3525,Z3525⟩⟩,⟨⟨Z561,(R Z5100 u84 84),Z561,Z561⟩,⟨(R u1 Z1663 1),(R (R Z5778 u106 106) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z6632,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3757⟩,⟨⟨(R u26 Z866 26),(R Z5254 u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1894,(R Z6010 u104 104),Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z6848,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4570 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5501,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6240,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3326,Z7100,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),Z4847,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,Z5688,Z1427,Z1427⟩,⟨(R u107 Z2432 107),Z6472,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3577,Z7539,Z3577,Z3577⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5137 u84 84) u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1712,Z5830,Z1712,Z1712⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6692 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3803⟩,⟨⟨Z919,(R (R Z5276 u106 106) u127 127),Z919,Z919⟩,⟨Z1931,Z6050,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z6884 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4248,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5435,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z6106,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6921,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1184,(R Z5612 u106 106),Z1184,Z1184⟩,⟨Z2304,Z6356,Z2304,Z2304⟩,⟨Z3388,(R Z7174 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4887,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1571,Z5727,Z1571,Z1571⟩,⟨(R u57 Z2512 57),(R Z6536 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7607 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R Z5173 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u43 43),(R Z5864 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2790 62),(R Z6757 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4450,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5458,Z1077,Z1077⟩,⟨(R Z2053 u56 56),Z6146,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3204 126),(R Z6995 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4720 u117 117) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1228 120),(R Z5639 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2346,Z6392,Z2346,Z2346⟩,⟨Z3498,Z7320,Z3498,Z3498⟩⟩,⟨⟨(R Z517 u43 43),(R Z5068 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1637,(R Z5762 u106 106),Z1637,Z1637⟩,⟨(R u116 Z2598 116),Z6578,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3713,(R (R Z7754 u28 28) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z814 1),Z5214,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z5982,Z1833,Z1833⟩,⟨(R Z2848 u56 56),(R Z6813 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3914⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4510 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5486,Z1114,Z1114⟩,⟨Z2141,(R Z6202 u75 75),Z2141,Z2141⟩,⟨(R u126 Z3303 126),Z7061,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4805,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5666 u106 106),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6434 u108 108),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3545,Z7490,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5120 u84 84),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R u1 Z1674 1),(R (R Z5784 u106 106) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2649 116),Z6644,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3763⟩,⟨⟨(R u26 Z879 26),Z5260,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1899,Z6018,Z1899,Z1899⟩,⟨(R u121 Z2950 121),Z6853,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4583 u106 106),Z161,Z161⟩,⟨(R u7 Z1145 7),(R Z5508 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6256 u28 28),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3339,Z7107,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),Z4857,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5693,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2451 u127 127),(R Z6480 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3593,(R Z7548 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5146 u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1728,(R Z5837 u127 127),Z1728,Z1728⟩,⟨Z2722,Z6715,Z2722,Z2722⟩,Z3823⟩,⟨⟨Z932,(R Z5291 u127 127),Z932,Z932⟩,⟨Z1957,(R Z6062 u28 28),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4330 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1028 29),(R Z5439 u117 117),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u7 Z1997 7),Z6118,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u108 108),Z6925,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z247,(R Z4679 u117 117),Z247,Z247⟩,⟨Z1199,Z5625,Z1199,Z1199⟩,⟨(R Z2319 u61 61),(R Z6364 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,(R (R Z7217 u28 28) u75 75),Z3427,Z3427⟩⟩,⟨⟨(R u26 Z456 26),(R Z4893 u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1585,Z5732,Z1585,Z1585⟩,⟨(R u121 Z2535 121),(R Z6546 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R (R Z7623 u104 104) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z751 71),(R Z5178 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1796 107),Z5954,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6772,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4469,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,(R Z5463 u127 127),Z1086,Z1086⟩,⟨Z2083,(R Z6156 u108 108),Z2083,Z2083⟩,⟨(R u126 Z3208 126),(R Z7040 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4756 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5645,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2354 62),Z6406,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,(R Z7333 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z547 16),(R Z5089 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1650,(R Z5768 u106 106),Z1650,Z1650⟩,⟨Z2626,(R Z6588 u108 108),Z2626,Z2626⟩,⟨Z3733,(R Z7778 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z843 65),Z5235,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1854 116),(R Z5990 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 Z2858 120),(R Z6829 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z5490 u117 117),Z1124,Z1124⟩,⟨(R Z2157 u58 58),(R (R Z6214 u75 75) u104 104),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3318,Z7083,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z332 71),Z4832,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1374,(R (R Z5671 u106 106) u127 127),Z1374,Z1374⟩,⟨Z2415,Z6452,Z2415,Z2415⟩,⟨Z3564,(R Z7508 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5125 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R Z6658 u108 108),Z2665,Z2665⟩,Z3780⟩,⟨⟨Z897,Z5266,Z897,Z897⟩,⟨(R Z1921 u117 117),Z6030,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6864 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z166,Z4624,Z166,Z166⟩,⟨(R u71 Z1158 71),Z5592,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,Z6266,Z2256,Z2256⟩,⟨Z3353,(R Z7129 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4863 u106 106),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5701 u127 127),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u16 Z2461 16),(R Z6496 u28 28),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3609,(R Z7578 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5151 u84 84) u106 106),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1739,(R Z5842 u127 127),Z1739,Z1739⟩,⟨Z2732,Z6735,Z2732,Z2732⟩,Z3833⟩,⟨⟨Z941,Z5296,Z941,Z941⟩,⟨(R Z1971 u104 104),Z6074,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3022 57),Z6893,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4205,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5305,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1976 u104 104),(R Z6086 u108 108),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3048 121),Z6898,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4648 u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1169 71),Z5601,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,(R Z6278 u108 108),Z2261,Z2261⟩,⟨Z3373,Z7145,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),Z4877,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z5710 u106 106),Z1553,Z1553⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z6512,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3619,(R Z7590 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5165 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1759 u106 106),(R Z5852 u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2744 u61 61),Z6741,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4356 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1050,Z5448,Z1050,Z1050⟩,⟨(R u71 Z2022 71),(R Z6130 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3197 126),(R Z6955 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z292,Z4701,Z292,Z292⟩,⟨(R Z1207 u56 56),(R Z5631 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2328,Z6376,Z2328,Z2328⟩,⟨Z3456,(R (R Z7244 u75 75) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5060 u84 84),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1604 u127 127),Z5741,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z6556 u28 28) u108 108),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3691,(R (R Z7736 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5185 u84 84),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1820,(R Z5964 u75 75),Z1820,Z1820⟩,⟨Z2836,Z6799,Z2836,Z2836⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R (R Z5469 u106 106) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2102 57),(R Z6180 u75 75),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,Z7054,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z320 71),(R Z4766 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5653 u106 106),Z1341,Z1341⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6418,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3521,Z7346,Z3521,Z3521⟩⟩,⟨⟨Z555,(R Z5096 u84 84),Z555,Z555⟩,⟨(R Z1657 u80 80),(R Z5774 u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2638 u52 52),(R Z6610 u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3753,(R (R Z7823 u104 104) u108 108),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z856 65),(R Z5248 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z6004,Z1879,Z1879⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6841 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4558 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z5497,Z1129,Z1129⟩,⟨(R u107 Z2226 107),(R Z6230 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3323,(R Z7097 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),Z4842,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1392 u75 75),Z5685,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2427 u43 43),Z6464,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3572,(R Z7522 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u29 Z615 29),(R Z5133 u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u65 Z1701 65),Z5826,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6686 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3787⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5272 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1926,Z6040,Z1926,Z1926⟩,⟨(R u121 Z2959 121),(R Z6878 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4228,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R Z5312 u127 127),Z973,Z973⟩,⟨(R u7 Z1986 7),Z6100,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z6918,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5609 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3384,(R Z7153 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),Z4883,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u29 Z1564 29),(R Z5715 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),Z6524,(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3635,(R Z7594 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z719 7),(R Z5170 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u106 106),(R Z5858 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2780 62),(R Z6751 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4429 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5454 u106 106),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2041,Z6138,Z2041,Z2041⟩,⟨(R u126 Z3201 126),(R Z6988 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4707 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1222,Z5636,Z1222,Z1222⟩,⟨Z2342,(R Z6384 u104 104),Z2342,Z2342⟩,⟨Z3472,Z7307,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5065 u84 84),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5748 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6568 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3706,(R (R Z7743 u28 28) u104 104),Z3706,Z3706⟩⟩,⟨⟨(R u16 Z777 16),Z5210,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1827,Z5976,Z1827,Z1827⟩,⟨Z2840,Z6809,Z2840,Z2840⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4500 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5482,Z1105,Z1105⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6192 u75 75),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7058 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4782,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5662 u127 127),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u126 Z2377 126),Z6428,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,Z7370,Z3528,Z3528⟩⟩,⟨⟨(R u16 Z564 16),(R Z5115 u84 84),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u1 Z1666 1),(R (R Z5779 u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),(R Z6634 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3759⟩,⟨⟨(R u26 Z873 26),Z5256,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1895,(R Z6012 u104 104),Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z6849,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4571 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5502 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6244,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3327,Z7101,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z341 7),(R Z4848 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1430,(R Z5689 u117 117),Z1430,Z1430⟩,⟨(R u107 Z2434 107),(R Z6474 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3579,(R Z7541 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5138 u84 84) u106 106),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1723,(R Z5831 u127 127),Z1723,Z1723⟩,⟨(R u116 Z2706 116),(R Z6700 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3805⟩,⟨⟨Z922,Z5286,Z922,Z922⟩,⟨Z1934,Z6052,Z1934,Z1934⟩,⟨(R u121 Z2963 121),Z6885,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4169 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4319,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5436,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z6108,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6922 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4672 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1187,(R (R Z5613 u106 106) u117 117),Z1187,Z1187⟩,⟨Z2310,Z6358,Z2310,Z2310⟩,⟨Z3390,(R Z7176 u75 75),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z447 14),Z4889,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1572,(R Z5728 u117 117),Z1572,Z1572⟩,⟨(R u57 Z2516 57),(R Z6538 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3647,(R Z7608 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5174 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,(R (R Z5865 u117 117) u127 127),Z1788,Z1788⟩,⟨(R u62 Z2792 62),(R (R Z6759 u75 75) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4455 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,Z5459,Z1079,Z1079⟩,⟨(R Z2054 u56 56),Z6148,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3205 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4730 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),Z5641,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2347,Z6398,Z2347,Z2347⟩,⟨Z3500,(R Z7322 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5069 u84 84) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1639,(R (R Z5764 u106 106) u117 117),Z1639,Z1639⟩,⟨(R u116 Z2602 116),Z6580,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3715,Z7769,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z817 1),Z5216,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z5984,Z1836,Z1836⟩,⟨(R Z2849 u56 56),(R Z6814 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4512 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,(R Z5487 u127 127),Z1116,Z1116⟩,⟨Z2143,(R Z6208 u75 75),Z2143,Z2143⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7063 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4809 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1368,(R Z5667 u106 106),Z1368,Z1368⟩,⟨Z2401,(R Z6436 u108 108),Z2401,Z2401⟩,⟨Z3547,(R Z7491 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5121 u84 84),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u1 Z1677 1),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2655,Z6652,Z2655,Z2655⟩,Z3775⟩,⟨⟨(R u26 Z882 26),Z5261,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1902,Z6020,Z1902,Z1902⟩,⟨(R u121 Z2951 121),Z6856,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z4584 u106 106),Z162,Z162⟩,⟨(R u7 Z1146 7),(R Z5588 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,Z6260,Z2253,Z2253⟩,⟨Z3341,Z7111,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),(R Z4860 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5694 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2454,Z6484,Z2454,Z2454⟩,⟨Z3594,(R (R Z7557 u104 104) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z5147 u84 84) u127 127),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1729,Z5838,Z1729,Z1729⟩,⟨Z2723,(R Z6731 u75 75),Z2723,Z2723⟩,Z3824⟩,⟨⟨Z935,Z5292,Z935,Z935⟩,⟨Z1959,(R Z6064 u28 28),Z1959,Z1959⟩,⟨Z3018,Z6890,Z3018,Z3018⟩,(R (R Z4173 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4332 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1032 29),Z5441,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2016 71),Z6120,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6927 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4680 u117 117),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1203,Z5626,Z1203,Z1203⟩,⟨(R Z2320 u61 61),Z6366,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R (R Z7223 u75 75) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4896,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R Z1600 u93 93),(R Z5734 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2541 121),(R Z6548 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z7639 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z5179 u84 84) u117 117),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u107 Z1799 107),Z5956,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2815 126),(R Z6775 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4470,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5465 u106 106),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6166,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),(R Z7041 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4758 u84 84) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5646 u127 127),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2356 62),Z6408,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3509,Z7334,Z3509,Z3509⟩⟩,⟨⟨Z548,(R Z5090 u84 84),Z548,Z548⟩,⟨(R Z1653 u80 80),(R Z5769 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2632,Z6592,Z2632,Z2632⟩,⟨Z3735,(R Z7798 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z849 65),(R Z5237 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1860 116),(R Z5992 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6832,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4528,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z5492,Z1125,Z1125⟩,⟨(R Z2159 u58 58),(R (R Z6216 u75 75) u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3319,Z7084,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z333 71),Z4833,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,Z5680,Z1376,Z1376⟩,⟨Z2417,(R Z6454 u28 28),Z2417,Z2417⟩,⟨Z3566,Z7511,Z3566,Z3566⟩⟩,⟨⟨Z599,(R Z5127 u84 84),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5819 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6664,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3782⟩,⟨⟨Z909,(R Z5267 u127 127),Z909,Z909⟩,⟨(R Z1922 u117 117),Z6032,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),(R Z6865 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨Z185,Z4626,Z185,Z185⟩,⟨(R u71 Z1161 71),Z5593,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,Z6268,Z2257,Z2257⟩,⟨Z3355,(R Z7130 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z387,(R (R Z4864 u106 106) u117 117),Z387,Z387⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5703 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u16 Z2463 16),Z6500,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3613,Z7581,Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z5152 u84 84) u106 106),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1741,Z5845,Z1741,Z1741⟩,⟨Z2735,Z6737,Z2735,Z2735⟩,Z3835⟩,⟨⟨Z942,Z5298,Z942,Z942⟩,⟨(R Z1972 u104 104),Z6076,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3029 57),Z6894,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4182 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32419 ok32419)
