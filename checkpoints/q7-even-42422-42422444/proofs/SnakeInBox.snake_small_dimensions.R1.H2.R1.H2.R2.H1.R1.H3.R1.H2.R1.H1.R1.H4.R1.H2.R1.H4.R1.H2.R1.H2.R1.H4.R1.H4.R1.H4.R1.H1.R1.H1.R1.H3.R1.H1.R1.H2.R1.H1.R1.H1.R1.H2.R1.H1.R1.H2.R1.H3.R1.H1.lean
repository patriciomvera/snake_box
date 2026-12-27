import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s34594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008918473160097803) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 864791188845625398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457663250566) (lf 1103512764146368586) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040911055) (lf 7305658333195195957270) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 954862087250280500) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 954868679756546112) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 855775192826560520) (lf 14966989007) (lf 14966989007)) (node (lf 3326217) (lf 792723697592205344) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 136354743910500) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8486484175180238897236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 828744804203675660) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195211) (lf 972878685722574886) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 8486421102795223040044) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 134700240994326) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892579) (lf 936831191234035732) (lf 1892579) (lf 1892579)) (node (lf 94562832187399) (lf 936857586492899398) (lf 94562832187399) (lf 94562832187399)))) (node (node (node (lf 1597573) (lf 1035947767908483083) (lf 1597573) (lf 1597573)) (node (lf 101166882275492) (lf 8412670160794827784246) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175202411205714526218) (lf 82464848642056) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023651) (lf 7674728322658879438870) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 136351656902710) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 1117012567240949824) (lf 11879702701) (lf 11879702701)) (node (lf 62127843385361) (lf 891809487940616200) (lf 62127843385361) (lf 62127843385361)) (node (lf 3162391) (lf 108863999754272) (lf 3162391) (lf 3162391))) (node (node (lf 6715326495144419672198) (lf 8412553052910864777244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526453) (lf 1117015867520712794) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066907) (lf 792710503452639244) (lf 122610245066907) (lf 122610245066907)) (node (lf 116557292929035) (lf 8191327237512327004198) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 10625612834976808796176) (lf 136350985486380) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 1103473179177041956) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 882795691481792532) (lf 61029808136231) (lf 61029808136231)) (node (lf 136351521865739) (lf 7969876249829001691198) (lf 136351521865739) (lf 136351521865739)))) (node (node (node (lf 1409392645) (lf 136354878021734) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1117019163639726134) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 101165136265224) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130745) (lf 891797393312579610) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695889) (lf 136352327991360) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 1008922871206674504) (lf 12148170899) (lf 12148170899)) (node (lf 745555) (lf 972881979022753800) (lf 745555) (lf 745555)) (node (lf 3195173) (lf 972886377069330464) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897477251082) (lf 8486484144393913319452) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 32438948806682) (lf 134699569741832) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160269373646) (lf 7674638245168773726220) (lf 123160269373646) (lf 123160269373646)) (node (lf 116558434230356) (lf 891813893100847152) (lf 116558434230356) (lf 116558434230356))) (node (node (lf 11476983971) (lf 1026919677798449204) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 1103496269055787046) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 118759604551700) (lf 135805189808295) (lf 135805189808295)) (node (lf 1008908580441292858) (lf 8191264204709729747014) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 1630343) (lf 810742501127651372) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 8412634134196832010298) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062963875027697804) (lf 12348293128) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17249018049) (lf 909828290133966874) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731785) (lf 1008922874964869204) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 16643915848) (lf 1499191) (lf 1499191)) (node (lf 134154915848402) (lf 693631310173995020) (lf 134154915848402) (lf 134154915848402)) (node (lf 3260721) (lf 7231979450987862016036) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 819749697698054188) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 134699569807372) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345490649) (lf 7674737324360576057356) (lf 141302345490649) (lf 141302345490649)) (node (lf 810733704162213916) (lf 8191327243009885143088) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 12148121765) (lf 8412724202890844700724) (lf 12148121765) (lf 12148121765)) (node (lf 954875284410613892) (lf 134703463465030) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857723248810) (lf 999913472794427412) (lf 130857723248810) (lf 130857723248810)) (lf 136352327270411)))) (node (node (node (node (lf 548871) (lf 136353132675083) (lf 548871) (lf 548871)) (node (lf 12282355879) (lf 8412580088802280210486) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 76967156219912) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584202832) (lf 7305703369191469744150) (lf 7584202832) (lf 7584202832))) (node (node (lf 95117487743109) (lf 1035926880543096884) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 136352327336000) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 936839987327189000) (lf 16040714443) (lf 16040714443)) (node (lf 3326221) (lf 891802890870751264) (lf 3326221) (lf 3326221))) (node (node (lf 29139004465171) (lf 8043555121041219354652) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 8486511196778003169364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930329) (lf 7969669056758351577100) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244369) (lf 7305766428382346068006) (lf 3244369) (lf 3244369))) (node (node (lf 6375596055) (lf 8486457131592242069548) (lf 6375596055) (lf 6375596055)) (node (lf 4362584112) (lf 1103486372377247766) (lf 4362584112) (lf 4362584112)) (node (lf 1859747) (lf 855768595756695572) (lf 1859747) (lf 1859747)) (node (lf 94565516541963) (lf 936859785516154954) (lf 94565516541963) (lf 94565516541963)))) (node (node (node (lf 1597575) (lf 1026943867054456843) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833034) (lf 8265123229802647207990) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893214411) (lf 96760244633608) (lf 13893214411) (lf 13893214411)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 954865385785163834) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 1117015865775882304) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298454544) (lf 104465953177608) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293463) (lf 122058139484192) (lf 3293463) (lf 3293463))) (node (node (lf 819742003734659206) (lf 864776897878818844) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622837) (lf 1117019166055645274) (lf 16711622837) (lf 16711622837)) (node (lf 122060489244826) (lf 891789696731185164) (lf 122060489244826) (lf 122060489244826)) (node (lf 16644104203) (lf 909828291207708714) (lf 16644104203) (lf 16644104203))) (node (node (lf 10625756967207516225552) (lf 1116992775226048564) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 1103489671851704356) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 891803990382395412) (lf 15504007367) (lf 15504007367)) (node (lf 100064618414134) (lf 8191246185913173721150) (lf 100064618414134) (lf 100064618414134)))) (node (node (node (lf 4630683653) (lf 16644137072) (lf 4630683653) (lf 4630683653)) (node (lf 26391299309580) (lf 8043645209526441345082) (lf 26391299309580) (lf 26391299309580)) (node (lf 43985633050636) (lf 972859988789870600) (lf 43985633050636) (lf 43985633050636)) (node (lf 16711884985) (lf 7305658335394219212826) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302663) (lf 125354526933064) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 136353669611592) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 972885277557686280) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 999913472794427424) (lf 3211559) (lf 3211559))) (node (node (lf 102814874558611) (lf 1008892085954936860) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 134701180551176) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269275294) (lf 891813890684928012) (lf 123160269275294) (lf 123160269275294)) (node (lf 123155503964256) (lf 7231979457584931782704) (lf 123155503964256) (lf 123155503964256))) (node (node (lf 15235113123) (lf 7822338320538517733428) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 134702523826218) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040039) (lf 972881979022753812) (lf 2040039) (lf 2040039)) (node (lf 136351924568075) (lf 8191327255104513048646) (lf 136351924568075) (lf 136351924568075)))) (node (node (node (lf 1188989885118226438) (lf 918828892184739884) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3288719403) (lf 8412697184591615311930) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 111055640723464) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 7969849208440028119066) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 136353670168660) (lf 5436088337) (lf 5436088337)) (node (lf 34088551858198) (lf 1117009269511323724) (lf 34088551858198) (lf 34088551858198)) (node (lf 6376071191) (lf 765688905285664780) (lf 6376071191) (lf 6376071191)) (node (lf 3309887) (lf 7969885242734605287460) (lf 3309887) (lf 3309887))) (node (node (lf 17594132414476) (lf 1116994973712465964) (lf 17594132414476) (lf 17594132414476)) (node (lf 96111964126363120197550110) (lf 1103489670241091596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709958062288) (lf 7969930265536739541004) (lf 123709958062288) (lf 123709958062288)) (node (lf 981870486713761803) (lf 909831590682116158) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 15369412773) (lf 8486529193584326639668) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276964839556) (lf 134705074077790) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1941733) (lf 6272586621870053474326) (lf 1941733) (lf 1941733)) (lf 119852807815179)))) (node (node (node (node (lf 286739) (lf 1035944469373550603) (lf 286739) (lf 286739)) (node (lf 1368229) (lf 1026920777310076982) (lf 1368229) (lf 1368229)) (node (lf 48933703852101) (lf 747674506507681800) (lf 48933703852101) (lf 48933703852101)) (node (lf 811091) (lf 882806692101259286) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 864791194214334518) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 8412670166292385923136) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 882798990016725000) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 882796790993436704) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122309) (lf 1116991674103791644) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107974297) (lf 1026937270790029396) (lf 101717107974297) (lf 101717107974297)) (node (lf 136354476007576) (lf 7010456379322219577356) (lf 136354476007576) (lf 136354476007576)) (node (lf 3309935) (lf 7969876236634862157862) (lf 3309935) (lf 3309935))) (node (node (lf 14966579355) (lf 8412697176895033917484) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 1103490770692259866) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778798116) (lf 972862187813158932) (lf 6778798116) (lf 6778798116)) (node (lf 837768490630152203) (lf 972891881070067792) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 1335443) (lf 136354475335776) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 1117012566569861174) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 111055640625160) (lf 13893198019) (lf 13893198019)) (node (lf 2007269) (lf 7969930271034297679894) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 136351925338170) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 1035933474928508992) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 114361557975048) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244315) (lf 972881979022753824) (lf 3244315) (lf 3244315))) (node (node (lf 118759605084310) (lf 1008892084880998428) (lf 118759605084310) (lf 118759605084310)) (node (lf 136902151184537) (lf 1117018066946654304) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 828752500785184780) (lf 1826911) (lf 1826911)) (node (lf 98966248153140) (lf 7453340383171314171946) (lf 98966248153140) (lf 98966248153140))) (node (node (lf 2885984291) (lf 864790089333997620) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 1103500666968145956) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 882802288551657492) (lf 16577781959) (lf 16577781959)) (node (lf 136351656099851) (lf 8191327250706466537534) (lf 136351656099851) (lf 136351656099851)))) (node (node (node (lf 107763146522757) (lf 85772108103708) (lf 107763146522757) (lf 107763146522757)) (node (lf 97318390292621) (lf 864793390553235514) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 101165404733448) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 7674611231267590848538) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 954875281389813836) (lf 1695903) (lf 1695903)) (node (lf 3557179428) (lf 1026943867054456904) (lf 3557179428) (lf 3557179428)) (node (lf 1744981) (lf 999907975236206600) (lf 1744981) (lf 1744981)) (node (lf 3326247) (lf 828755800930730020) (lf 3326247) (lf 3326247))) (node (node (lf 120409073901723) (lf 1035913683719208988) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 134702925594632) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690018337) (lf 1071957875780075532) (lf 53332690018337) (lf 53332690018337)) (node (lf 126454038577163) (lf 7305793455477668479024) (lf 126454038577163) (lf 126454038577163))) (node (node (lf 55528894341157) (lf 8265096207105371308084) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 1103489672657010736) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040960203) (lf 972885277557686292) (lf 16040960203) (lf 16040960203)) (lf 918839882200645643))) (node (node (node (lf 352267) (lf 1026915283241828396) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8486511182484352008250) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 792723697592205320) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 7674737332057157451802) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 119856968892506) (lf 14027202705) (lf 14027202705)) (node (lf 135802505339063) (lf 1117015866581188684) (lf 135802505339063) (lf 135802505339063)) (node (lf 6375923735) (lf 882782497342128140) (lf 6375923735) (lf 6375923735)) (node (lf 3227973) (lf 828759099599880230) (lf 3227973) (lf 3227973))) (node (node (lf 10537353356) (lf 1116998272247398444) (lf 10537353356) (lf 10537353356)) (node (lf 106115691372719) (lf 134700240912404) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 693636807732150292) (lf 1859683) (lf 1859683)) (node (lf 85769423388683) (lf 1071961177267748926) (lf 85769423388683) (lf 85769423388683))) (node (node (lf 125905692565637) (lf 1117019163505508404) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 1103490773510832196) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 882787994900365334) (lf 15906676909) (lf 15906676909)) (lf 126452897726536)))) (node (node (node (node (lf 1106053) (lf 1008926169741606923) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 7822338321638029361206) (lf 12416589989) (lf 12416589989)) (node (lf 396360752573235268) (lf 891789696731021320) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 2023669) (lf 7305766419586253045782) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 1008906382290452534) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446929) (lf 8265123235300205346880) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395977) (lf 972870983906312200) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195157) (lf 891806189405683744) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 8486322014807327686684) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 136353669840980) (lf 136902151184567) (lf 136902151184567)) (node (lf 51683154083914) (lf 7969687071156861091852) (lf 51683154083914) (lf 51683154083914)) (node (lf 10201653259) (lf 7969885243834116915238) (lf 10201653259) (lf 10201653259))) (node (node (lf 35736342749213) (lf 1117015864433705004) (lf 35736342749213) (lf 35736342749213)) (node (lf 140750441922736) (lf 16443179040) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906676933) (lf 107756703186964) (lf 15906676933) (lf 15906676933)) (node (lf 918833285130780683) (lf 1071975470918910040) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 872488965) (lf 136354743484427) (lf 872488965) (lf 872488965)) (node (lf 12550758563) (lf 8486529194683838267446) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 82465519747080) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 765696601867157530) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 1008911879848591424) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 1026932871938015304) (lf 3959873587) (lf 3959873587)) (node (lf 123159329734800) (lf 882809985133166600) (lf 123159329734800) (lf 123159329734800)) (node (lf 3211553) (lf 972885277557686304) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 954848890426392604) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1035953266137808996) (lf 34638576050203) (lf 34638576050203)) (node (lf 778331) (lf 8191102043237306908684) (lf 778331) (lf 778331)) (node (lf 10201653320) (lf 7674737340853250474026) (lf 10201653320) (lf 10201653320))) (node (node (lf 3422904355) (lf 918833285130944564) (lf 3422904355) (lf 3422904355)) (node (lf 1613893) (lf 134702523793446) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 107764488110100) (lf 127008828350631) (lf 127008828350631)) (node (lf 102263910105146) (lf 7969903274725300846660) (lf 102263910105146) (lf 102263910105146)))) (node (node (node (lf 319495) (lf 1026906487148806172) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 1035930175722291258) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 90162369658888) (lf 130306155323533) (lf 130306155323533)) (node (lf 901182) (lf 7305703371390492999706) (lf 901182) (lf 901182))) (node (node (lf 1140957193) (lf 1035940074682630220) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319140) (lf 1035953265466703944) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 46734747664404) (lf 999913472794427400) (lf 46734747664404) (lf 46734747664404)) (node (lf 3309867) (lf 882806693040783396) (lf 3309867) (lf 3309867))) (node (node (lf 8043618172539944263818) (lf 8043591158634331406380) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592315) (lf 134704133701640) (lf 4362592315) (lf 4362592315)) (node (lf 53332622901280) (lf 8191210129628363997196) (lf 53332622901280) (lf 53332622901280)) (node (lf 16644243467) (lf 7674737344151785357360) (lf 16644243467) (lf 16644243467))) (node (node (lf 11611185315) (lf 8412697181293080428596) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 1103503966308384816) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040878251) (lf 972886377069330452) (lf 16040878251) (lf 16040878251)) (lf 1008911876090232843))) (node (node (node (lf 1400971) (lf 819754098428919860) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 1117018064396517434) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 909817289648668680) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 8191327230915257237530) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 123155503775840) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 1117019165116121164) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 972854491231715340) (lf 1777753) (lf 1777753)) (node (lf 3260743) (lf 882806693175001126) (lf 3260743) (lf 3260743))) (node (node (lf 2214846491) (lf 1026915279751938092) (lf 2214846491) (lf 2214846491)) (node (lf 7084410014100092207262) (lf 134702925594644) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 792716001010696212) (lf 15504023779) (lf 15504023779)) (node (lf 819749693805658123) (lf 972885284000301124) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 56628540203047) (lf 8264979114614571089974) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 1103492972668338246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856897071) (lf 7305649325995941199894) (lf 62129856897071) (lf 62129856897071)) (lf 16644104264))))) (node (node (node (node (node (lf 155653) (lf 1026932871938015243) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 7822284278442500816950) (lf 11745419427) (lf 11745419427)) (node (lf 1035941177349128326) (lf 1103512764549021776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 7674593214670058078230) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 981883685014552628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1026926274868215872) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 882796790993436680) (lf 16040730831) (lf 16040730831)) (node (lf 3178765) (lf 101166075904032) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 126454038659174) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 981901274516242516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 7231799293808627335180) (lf 136904298930389) (lf 136904298930389)) (node (lf 3342667) (lf 999900283486847014) (lf 3342667) (lf 3342667))) (node (node (lf 4228112411) (lf 1117004869317263404) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 1103472078725873686) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 747682203089190932) (lf 15504007363) (lf 15504007363)) (node (lf 94567060275244) (lf 972886383511928902) (lf 94567060275244) (lf 94567060275244)))) (node (node (node (lf 1138823) (lf 119854284357643) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 8486457137089800208438) (lf 1400875) (lf 1400875)) (node (lf 12175256455500821782538) (lf 84664140333064) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023635) (lf 7969876227838769135638) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 864793393237590074) (lf 139275) (lf 139275)) (node (lf 106114751783085) (lf 8412724209487914467392) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 909823886718533640) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211543) (lf 111063023042592) (lf 3211543) (lf 3211543))) (node (node (lf 711652314142883974) (lf 1116994972638724124) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288703129) (lf 8486529214475047567450) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245001371) (lf 101164465258508) (lf 122610245001371) (lf 122610245001371)) (node (lf 123154362793995) (lf 828759099868315690) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 10625756950164884652048) (lf 819754093060210740) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 1103478676735262756) (lf 5033746499) (lf 5033746499)) (node (lf 60480052543558) (lf 891802890870751252) (lf 60480052543558) (lf 60480052543558)) (node (lf 136351522578484) (lf 7453376422963449479230) (lf 136351522578484) (lf 136351522578484)))) (node (node (node (lf 2483134469) (lf 16643915783) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 136351656575030) (lf 24741897609229) (lf 24741897609229)) (node (lf 43985633099844) (lf 882787994900283400) (lf 43985633099844) (lf 43985633099844)) (node (lf 17249018073) (lf 936833390257373210) (lf 17249018073) (lf 17249018073))) (node (node (lf 1302667) (lf 112160387203144) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 1026937269984591944) (lf 12550856883) (lf 12550856883)) (node (lf 679955) (lf 891820483057057800) (lf 679955) (lf 679955)) (node (lf 3227941) (lf 999907975236206624) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897410068490) (lf 981870488190664732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 16441835528) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 8191147079233580695564) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 119856969080922) (lf 909828291610361904) (lf 119856969080922) (lf 119856969080922))) (node (node (lf 12013854883) (lf 1035926877187407924) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1103500667102363686) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 122058139484180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1026922976333217803) (lf 7969930297422576746566) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 1188959098322862084) (lf 819749700382408748) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062944631225090188) (lf 1117004870256787514) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 104457765650440) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248821441) (lf 936849887898239002) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473609) (lf 1026937273474383956) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 8043735291414593568844) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154714497220) (lf 76967961591820) (lf 134154714497220) (lf 134154714497220)) (node (lf 3309873) (lf 7969849213937586257956) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 1116992774689177644) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341815) (lf 1103472078054785036) (lf 4228341815) (lf 4228341815)) (node (lf 141302345490641) (lf 7969885229540465754124) (lf 141302345490641) (lf 141302345490641)) (node (lf 837755296490422283) (lf 8781623053369664536624) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 11611185285) (lf 8486511179185817124916) (lf 11611185285) (lf 11611185285)) (node (lf 1026932878448541828) (lf 134703731900490) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857723052202) (lf 1071971067906097172) (lf 130857723052202) (lf 130857723052202)) (lf 136352327884864)))) (node (node (node (node (lf 155659) (lf 136353133191244) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 8486367065097252634678) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 675616911396012040) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584202800) (lf 7674638250666331865110) (lf 7584202800) (lf 7584202800))) (node (node (lf 95118293082253) (lf 98966247964724) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 7822338327135587500096) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 972868784883023880) (lf 14966972615) (lf 14966972615)) (node (lf 3162383) (lf 936838887815544864) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465157) (lf 1116987276057215004) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 1008922872280514644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007636) (lf 6125012663782550487052) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342673) (lf 7969849215037097885734) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 954857686519414828) (lf 6375858207) (lf 6375858207)) (node (lf 4362584096) (lf 1103489670912180246) (lf 4362584096) (lf 4362584096)) (node (lf 1876069) (lf 882790193923571732) (lf 1876069) (lf 1876069)) (node (lf 136350985674796) (lf 972888582535184458) (lf 136350985674796) (lf 136350985674796)))) (node (node (node (lf 1204363) (lf 1035951066443415563) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 8412697182392592056374) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410282221763) (lf 12348194824) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 7969885235038023893014) (lf 1728691) (lf 1728691))) (node (node (lf 90119) (lf 1026922979823222842) (lf 90119) (lf 90119)) (node (lf 106114751766673) (lf 8486529200181396406336) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 107764488110088) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326231) (lf 130854232637472) (lf 3326231) (lf 3326231))) (node (node (lf 119309428007063) (lf 1116998271173656604) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614280857) (lf 136354072494170) (lf 136901614280857) (lf 136901614280857)) (node (lf 122060489179290) (lf 936825693675978764) (lf 122060489179290) (lf 122060489179290)) (node (lf 85772108619804) (lf 936849888971980842) (lf 85772108619804) (lf 85772108619804))) (node (node (lf 10625756967207516209168) (lf 837768491569725492) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235326147) (lf 1103490771363348516) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 936839987327189012) (lf 16577847527) (lf 16577847527)) (node (lf 981884780365135883) (lf 7969903271426765963326) (lf 981884780365135883) (lf 981884780365135883)))) (node (node (node (lf 11074117765) (lf 774704908015599644) (lf 11074117765) (lf 11074117765)) (node (lf 24741830492172) (lf 8265006138411358617658) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912724082885) (lf 999881586956746760) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445854497302812229816) (lf 828755800259641370) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433735) (lf 126454038577224) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 1008926169741606984) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 999906875724562440) (lf 14698569923) (lf 14698569923)) (node (lf 3227943) (lf 999917870841004064) (lf 3227943) (lf 3227943))) (node (node (lf 120407060603027) (lf 1117015863359963164) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155454634) (lf 134701314785288) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610177917086) (lf 909828289194442764) (lf 122610177917086) (lf 122610177917086)) (node (lf 125354527219812) (lf 7305766433879904206896) (lf 125354527219812) (lf 125354527219812))) (node (node (lf 8338730055520019054755) (lf 918833287546896436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 1103503965905731626) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040037) (lf 999903577189629972) (lf 2040037) (lf 2040037)) (node (lf 136351925231674) (lf 7969930299621600002122) (lf 136351925231674) (lf 136351925231674)))) (node (node (node (lf 1138699) (lf 954857689203769388) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 981886980865081402) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 114354578259976) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 8191210137324945391642) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 1008926173499752538) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 8265123241897275113548) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973270551) (lf 792710503452540940) (lf 5973270551) (lf 5973270551)) (node (lf 3350935) (lf 7969930278730879074340) (lf 3350935) (lf 3350935))) (node (node (lf 15944663597068) (lf 864785691287486508) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691405495) (lf 1103490769752735756) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589668568) (lf 8191291194421656813580) (lf 140752589668568) (lf 140752589668568)) (node (lf 981870490002604060) (lf 936853188446388286) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 15369281669) (lf 1026919678603984948) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 134706147819630) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 7305604289999667413014) (lf 1941709) (lf 1941709)) (lf 123154362794056)))) (node (node (node (node (lf 548883) (lf 116555749425163) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 1035927976699035702) (lf 12416589991) (lf 12416589991)) (node (lf 44535120437257) (lf 792710503452475400) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 891813891356016662) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 100065759264822) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622125) (lf 8486457142587358347328) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434573) (lf 891806189405683720) (lf 62127843434573) (lf 62127843434573)) (node (lf 3293455) (lf 891803990382395424) (lf 3293455) (lf 3293455))) (node (node (lf 10182836931262867980292) (lf 6863008536317934354460) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136901614297269) (lf 1117018066141347924) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454554264) (lf 7231817308207136849932) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3252619) (lf 8191237165519779430438) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 8486484153190006341676) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272048) (lf 134701180551200) (lf 106115624272048) (lf 106115624272048)) (node (lf 55531914428452) (lf 93461307195412) (lf 55531914428452) (lf 55531914428452)) (node (lf 864790088797028363) (lf 999913478834339920) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 1597587) (lf 136354475016203) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 8412724203990356328502) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 114354578161672) (lf 14698537163) (lf 14698537163)) (node (lf 2007253) (lf 8191291199919214952470) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 105563317403712) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 1117019164310814784) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199888) (lf 118759604551688) (lf 114912791199888) (lf 114912791199888)) (node (lf 3277083) (lf 999903577189629984) (lf 3277083) (lf 3277083))) (node (node (lf 118759605084310) (lf 1026906483658915868) (lf 118759605084310) (lf 118759605084310)) (node (lf 16711622809) (lf 1035951067114553440) (lf 16711622809) (lf 16711622809)) (node (lf 6510338139) (lf 7305649320498383061004) (lf 6510338139) (lf 6510338139)) (node (lf 98966248185908) (lf 8191210146121038413866) (lf 98966248185908) (lf 98966248185908))) (node (node (lf 2886000675) (lf 8043645206227906461748) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1103503965503078436) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 891809487940616212) (lf 15503777959) (lf 15503777959)) (node (lf 136351656796214) (lf 7674737355146901635140) (lf 136351656796214) (lf 136351656796214)))) (node (node (node (lf 1105927) (lf 954848893110747164) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1116998273186922554) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 882790193923571720) (lf 130305886871693) (lf 130305886871693)) (node (lf 17181868268) (lf 7969759136447480545306) (lf 17181868268) (lf 17181868268))) (node (node (lf 1695919) (lf 981896879154085964) (lf 1695919) (lf 1695919)) (node (lf 3557179412) (lf 1035951066443415624) (lf 3557179412) (lf 3557179412)) (node (lf 48933972254741) (lf 936859778536783880) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162411) (lf 7305676355290286866468) (lf 3162411) (lf 3162411))) (node (node (lf 120409073868947) (lf 1117019161894895644) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 134703328296968) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 7231979437793722482700) (lf 53332689952801) (lf 53332689952801)) (node (lf 10201653360) (lf 7674728336952530599984) (lf 10201653360) (lf 10201653360))) (node (node (lf 55528894275589) (lf 8486457135990288580660) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311491) (lf 1103490772168654896) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906660523) (lf 999906875724562452) (lf 15906660523) (lf 15906660523)) (lf 981890277923356679))) (node (node (node (lf 614411) (lf 1035922482496585772) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 1008908578629353530) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 101166075904008) (lf 6375989323) (lf 6375989323)) (node (lf 3326211) (lf 7969885237237047148570) (lf 3326211) (lf 3326211))) (node (node (lf 114361021636748) (lf 136354072821850) (lf 114361021636748) (lf 114361021636748)) (node (lf 101717107859607) (lf 8486529206778466173004) (lf 101717107859607) (lf 101717107859607)) (node (lf 51682952757318) (lf 891789696731086860) (lf 51682952757318) (lf 51682952757318)) (node (lf 3342661) (lf 7305703377987562766374) (lf 3342661) (lf 3342661))) (node (node (lf 10537353356) (lf 918828887084433452) (lf 10537353356) (lf 10537353356)) (node (lf 106115691372703) (lf 134701180551188) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 82465519747092) (lf 6913040483) (lf 6913040483)) (node (lf 136349911056391) (lf 891820490707484740) (lf 136349911056391) (lf 136349911056391))) (node (node (lf 8412526040113556504708) (lf 136351522357300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6912811079) (lf 1103496271069052996) (lf 6912811079) (lf 6912811079)) (node (lf 15906480301) (lf 891795194289324054) (lf 15906480301) (lf 15906480301)) (lf 126450682888203)))) (node (node (node (node (lf 1138821) (lf 1008926172627337306) (lf 1138821) (lf 1138821)) (node (lf 1450149) (lf 8043699250522946633782) (lf 1450149) (lf 1450149)) (node (lf 396360752573218824) (lf 909804095508938760) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 2007267) (lf 7969849206241004863510) (lf 2007267) (lf 2007267))) (node (node (lf 7526974222789667537028) (lf 1026920780799967286) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 8412697187890150195264) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843418185) (lf 101166881308680) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227925) (lf 891809487940616224) (lf 3227925) (lf 3227925))) (node (node (lf 10256632915856606773254) (lf 1116992773615435804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639129) (lf 8412724223781565628506) (lf 12416639129) (lf 12416639129)) (node (lf 51683154083866) (lf 8191048000041778364428) (lf 51683154083866) (lf 51683154083866)) (node (lf 105562176487435) (lf 7674755353052736733222) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 35736342732817) (lf 1117018063456993324) (lf 35736342732817) (lf 35736342732817)) (node (lf 140750441873584) (lf 134703328296992) (lf 140750441873584) (lf 140750441873584)) (node (lf 15369543845) (lf 108856349032468) (lf 15369543845) (lf 15369543845)) (node (lf 954862086109429812) (lf 1071978769453793374) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 1409359877) (lf 136354743804004) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 1026920778115612726) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 738672804676943880) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781943) (lf 101165404782618) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 1026926278358106176) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 1035940071326974024) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 891817184522125320) (lf 1728595) (lf 1728595)) (node (lf 3244321) (lf 999906875724562464) (lf 3244321) (lf 3244321))) (node (node (lf 50031738740763) (lf 1117009266290098204) (lf 50031738740763) (lf 50031738740763)) (node (lf 34088820293674) (lf 1117019166726733924) (lf 34088820293674) (lf 34088820293674)) (node (lf 6376087631) (lf 828755799320117260) (lf 6376087631) (lf 6376087631)) (node (lf 10201686088) (lf 7969885246033140170794) (lf 10201686088) (lf 10201686088))) (node (node (lf 11476967587) (lf 954862082686779444) (lf 11476967587) (lf 11476967587)) (node (lf 46734143692867) (lf 1103486373450989606) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 108863999754260) (lf 135805726941383) (lf 135805726941383)) (node (lf 918836583665713163) (lf 7969930296323065118788) (lf 918836583665713163) (lf 918836583665713163)))) (node (node (node (lf 581639) (lf 1035913686403563548) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 102262098165818) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 91262015504392) (lf 130305886822541) (lf 130305886822541)) (node (lf 770110) (lf 8191147086930162090010) (lf 770110) (lf 770110))) (node (node (lf 2214731789) (lf 112160387498060) (lf 2214731789) (lf 2214731789)) (node (lf 134152768102578) (lf 125351842578504) (lf 134152768102578) (lf 134152768102578)) (node (lf 48384216432660) (lf 1071971067906097160) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178801) (lf 891813892295540772) (lf 3178801) (lf 3178801))) (node (node (lf 8043618171440365453450) (lf 1116991675177533484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592311) (lf 134704670638088) (lf 4362592311) (lf 4362592311)) (node (lf 53332622835744) (lf 7305793435686459179020) (lf 53332622835744) (lf 53332622835744)) (node (lf 16644243595) (lf 7969885249331675054128) (lf 16644243595) (lf 16644243595))) (node (node (lf 12148056227) (lf 8486484157588052852788) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 1103512762401538096) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040681643) (lf 999907975236206612) (lf 16040681643) (lf 16040681643)) (lf 1026926274868150283))) (node (node (node (lf 1663115) (lf 864790094702706740) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 1117019163908161594) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 972867685371379720) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 8781650062872800903194) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 136354475475040) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 136353132970060) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 999876089398591500) (lf 6510288981) (lf 6510288981)) (node (lf 3293511) (lf 891813892429758502) (lf 3293511) (lf 3293511))) (node (node (lf 2214846487) (lf 1035922479140896812) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299327662) (lf 134703328296980) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1876195) (lf 101165136265236) (lf 1876195) (lf 1876195)) (node (lf 837764092583575563) (lf 999906881764573252) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 10846928735012479320070) (lf 8412553067204515938358) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263053914246) (lf 1103496271203270726) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584211023) (lf 7674584207470803320854) (lf 7584211023) (lf 7584211023)) (lf 16643588107))))) (node (node (node (node (node (lf 286725) (lf 1035940071326973963) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 8043645207327418089526) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 1103503968992739416) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407076245678) (lf 7969741119849947774998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 1008905282778824756) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1035933474257174592) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 891803990382395400) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 855774093314916384) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 136354878128230) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1117012568583127124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493337) (lf 7305586270103599759372) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178833) (lf 1071957877524906022) (lf 3178833) (lf 3178833))) (node (node (lf 6375596059) (lf 8043735273822407524396) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1103473178237517846) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 765696601867108372) (lf 15504007331) (lf 15504007331)) (node (lf 918828887084204043) (lf 999907981276201030) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1204359) (lf 136354072313867) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 954863184077553718) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 2147647496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 8191237156723686408214) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 102264782520378) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 8486511185782886891584) (lf 12953460911) (lf 12953460911)) (node (lf 101553901283135817486237712) (lf 936845484885409800) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227927) (lf 114361557975072) (lf 3227927) (lf 3227927))) (node (node (lf 819738705199775878) (lf 8043645193033766928412) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136902151184565) (lf 1026940569324912730) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410684874907) (lf 855760899175350284) (lf 120410684874907) (lf 120410684874907)) (node (lf 126452897726475) (lf 7305703380186586021930) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 10625756967207516225564) (lf 7822239241346715402292) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13356277955) (lf 134702523777060) (lf 13356277955) (lf 13356277955)) (node (lf 60480052543526) (lf 936838887815544852) (lf 60480052543526) (lf 60480052543526)) (node (lf 837769590141796363) (lf 7674737351848366751806) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 4630618117) (lf 16644104304) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 864793387868880954) (lf 26941055082509) (lf 26941055082509)) (node (lf 43985633099788) (lf 891795194289242120) (lf 43985633099788) (lf 43985633099788)) (node (lf 17249018041) (lf 972862187813208090) (lf 17249018041) (lf 17249018041))) (node (node (lf 1433739) (lf 116558433779784) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 1035944469373550664) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 909834881834975240) (lf 14698586323) (lf 14698586323)) (node (lf 3309861) (lf 936859778536783904) (lf 3309861) (lf 3309861))) (node (node (lf 102815008792731) (lf 1117012564825030684) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 134700240912392) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373598) (lf 855785093665898508) (lf 123160269373598) (lf 123160269373598)) (node (lf 119856968712203) (lf 936849889374634032) (lf 119856968712203) (lf 119856968712203))) (node (node (lf 15235080355) (lf 98963563282484) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1103503965637296166) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999717) (lf 130854232637460) (lf 16711999717) (lf 16711999717)) (node (lf 102262098051083) (lf 8191291226307494019142) (lf 102262098051083) (lf 102262098051083)))) (node (node (node (lf 9740205138888510980100) (lf 837764098891923500) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 8265096210403906191418) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027648652) (lf 107756703186952) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303889002688) (lf 972878684917268506) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 5435957257) (lf 1035944472729141332) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 8486457149184428113996) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154915848388) (lf 738667307118788620) (lf 134154915848388) (lf 134154915848388)) (node (lf 3326257) (lf 7674728330355460833316) (lf 3326257) (lf 3326257))) (node (node (lf 15944730714125) (lf 8412553061706957799468) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 1103473177566429196) (lf 4228341791) (lf 4228341791)) (node (lf 141302345441489) (lf 8191246158425383026700) (lf 141302345441489) (lf 141302345441489)) (node (lf 864776894657298443) (lf 882809992917844030) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 15369347237) (lf 1008905280094470196) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 134704134553680) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129757540335786) (lf 999917870841004052) (lf 129757540335786) (lf 129757540335786)) (lf 112155286896651)))) (node (node (node (node (lf 286731) (lf 981901273039798283) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 864791191529979958) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 693631310173929480) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129789599792) (lf 7969786155846221561878) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 112710479126669) (lf 136351522684980) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 1117004870659440704) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 999890383049900040) (lf 16040714439) (lf 16040714439)) (node (lf 3211535) (lf 792724797103849504) (lf 3211535) (lf 3211535))) (node (node (lf 46731190509573) (lf 810733699665920028) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115288719541) (lf 1117015867118059604) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866671256) (lf 6272586616372495335436) (lf 123159866671256) (lf 123159866671256)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 1117009267363840044) (lf 10671579287) (lf 10671579287)) (node (lf 4362469408) (lf 1103490770423824406) (lf 4362469408) (lf 4362469408)) (node (lf 55531981545509) (lf 891797393312530452) (lf 55531981545509) (lf 55531981545509)) (node (lf 136350984929291) (lf 999910180299456586) (lf 136350984929291) (lf 136350984929291)))) (node (node (node (lf 1335435) (lf 123154362925152) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 8486484158687564480566) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 107756703088648) (lf 13758980291) (lf 13758980291)) (node (lf 1108019663920054450) (lf 8191246163922941165590) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 253963) (lf 1035930179077980218) (lf 253963) (lf 253963)) (node (lf 12953460881) (lf 1026926275673751616) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 108863999754248) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162395) (lf 891817184522125344) (lf 3162395) (lf 3162395))) (node (node (lf 12349284502) (lf 954848888547246108) (lf 12349284502) (lf 12349284502)) (node (lf 12953526425) (lf 8486529217773582450784) (lf 12953526425) (lf 12953526425)) (node (lf 120410617757850) (lf 972854491231813644) (lf 120410617757850) (lf 120410617757850)) (node (lf 85772108652572) (lf 972878685991010346) (lf 85772108652572) (lf 85772108652572))) (node (node (lf 1335331) (lf 8043618184630142189620) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1103492970386636836) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 882798990016725012) (lf 16040911047) (lf 16040911047)) (node (lf 1008906378532012043) (lf 7969930293024530235454) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 13221601413) (lf 819740904289386524) (lf 13221601413) (lf 13221601413)) (node (lf 26391299260428) (lf 8412580091001303466042) (lf 26391299260428) (lf 26391299260428)) (node (lf 130306155323595) (lf 1071939182068416520) (lf 130306155323595) (lf 130306155323595)) (node (lf 2105589) (lf 7010528444612839030810) (lf 2105589) (lf 2105589))) (node (node (lf 1695879) (lf 10201464904) (lf 1695879) (lf 1695879)) (node (lf 6863008549520194945170) (lf 1035947767908483144) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 936857579513495560) (lf 14698569875) (lf 14698569875)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711))) (node (node (lf 120409073885339) (lf 1026906484464451612) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454618) (lf 134701985955848) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843297) (lf 936849886958714892) (lf 1843297) (lf 1843297)) (node (lf 125354527252580) (lf 7453340386469849055280) (lf 125354527252580) (lf 125354527252580))) (node (node (lf 1351717) (lf 1117004869854134324) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 134702523875376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16644882660) (lf 891820483057057812) (lf 16644882660) (lf 16644882660)) (node (lf 105562176553024) (lf 8191327257303536304202) (lf 105562176553024) (lf 105562176553024)))) (node (node (node (lf 106507) (lf 981879286968041516) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 1117012566838296634) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 118753161641992) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 7305793443383040573466) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 1026940572009267290) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1117012568046256204) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376022039) (lf 101164465160204) (lf 6376022039) (lf 6376022039)) (node (lf 3178821) (lf 8191327236412815376420) (lf 3178821) (lf 3178821))) (node (node (lf 10537353356) (lf 8043645201829859950636) (lf 10537353356) (lf 10537353356)) (node (lf 106115691405487) (lf 1103500665357533196) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589668560) (lf 8191327223218675843084) (lf 140752589668560) (lf 140752589668560)) (node (lf 1026906486276390940) (lf 972881985465417790) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 99517413499013) (lf 1117018063993864244) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528771) (lf 1103489673596534846) (lf 4899528771) (lf 4899528771)) (node (lf 1941677) (lf 7674539171474529533974) (lf 1941677) (lf 1941677)) (lf 125353386082376)))) (node (node (node (node (lf 548899) (lf 136353669611531) (lf 548899) (lf 548899)) (node (lf 1450151) (lf 100063074910262) (lf 1450151) (lf 1450151)) (node (lf 48933166948361) (lf 101164465094664) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 936849887629803542) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 954863186761908278) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 954868681635692608) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 909820588183601160) (lf 53331750412361) (lf 53331750412361)) (node (lf 3326223) (lf 936839987327189024) (lf 3326223) (lf 3326223))) (node (node (lf 10182981046450943836164) (lf 7084369465202851627036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 1035944470044786772) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 7305604284502109274124) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 7453376409769309945894) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 1117012565898772524) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119024) (lf 134701314785312) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778552356) (lf 12348293140) (lf 6778552356) (lf 6778552356)) (node (lf 98965106786356) (lf 1071971072872398928) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 1597603) (lf 1035953265466703883) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 1008906379606097974) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 118753161543688) (lf 14698504387) (lf 14698504387)) (node (lf 2007221) (lf 738675003700281370) (lf 2007221) (lf 2007221))) (node (node (lf 647215) (lf 954868684320047168) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 136352327663680) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 122058139484168) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326235) (lf 891820483057057824) (lf 3326235) (lf 3326235))) (node (node (lf 14497022105) (lf 136349911416860) (lf 14497022105) (lf 14497022105)) (node (lf 9150449853405433594008) (lf 1117019166458298464) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6510338139) (lf 828753600296828940) (lf 6510338139) (lf 6510338139)) (node (lf 102264782405643) (lf 7969876238833885413418) (lf 102264782405643) (lf 102264782405643))) (node (node (lf 3422871587) (lf 864790092018352180) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 1103512761596231716) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 936845484885409812) (lf 131407143526599) (lf 131407143526599)) (node (lf 864793387331960843) (lf 7969885260326791331908) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 73735) (lf 981870490875019292) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 1008908577555415098) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 909811792090447880) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449862207) (lf 8191120065332397817882) (lf 7449862207) (lf 7449862207))) (node (node (lf 7600842271574581133446) (lf 1008918476918358092) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 29140413874196) (lf 123152819290184) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216547396) (lf 999910174259494920) (lf 48384216547396) (lf 48384216547396)) (node (lf 3195179) (lf 7305703376888051138596) (lf 3195179) (lf 3195179))) (node (node (lf 6862900449933387776138) (lf 136349911744540) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 134703462531080) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 7305766414088694906892) (lf 53332287299617) (lf 53332287299617)) (node (lf 16644243463) (lf 7969876242132420296752) (lf 16644243463) (lf 16644243463))) (node (node (lf 10773132750418740527108) (lf 954862084565925940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 1103496269726875696) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906463915) (lf 909835981346619412) (lf 15906463915) (lf 15906463915)) (lf 981890277923356683))) (node (node (node (lf 1155211) (lf 94568201453612) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 1117015865373229114) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 855774093314916360) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 7674755346455666966554) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 1026943870544150624) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 1026932872743518284) (lf 105015642841255) (lf 105015642841255)) (node (lf 51682952757270) (lf 909804095509004300) (lf 51682952757270) (lf 51682952757270)) (node (lf 3162439) (lf 7674638259462424887334) (lf 3162439) (lf 3162439))) (node (node (lf 1286284) (lf 954857684640268332) (lf 1286284) (lf 1286284)) (node (lf 105015911309487) (lf 134701314785300) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806339) (lf 738672804676943892) (lf 6778806339) (lf 6778806339)) (node (lf 136349911056395) (lf 909834889216999492) (lf 136349911056395) (lf 136349911056395))) (node (node (lf 1368103) (lf 837769591081353270) (lf 1368103) (lf 1368103)) (node (lf 6912794691) (lf 1103500669115629636) (lf 6912794691) (lf 6912794691)) (node (lf 1957999) (lf 936831191234117654) (lf 1957999) (lf 1957999)) (lf 126453166161992)))) (node (node (node (node (lf 1204357) (lf 1026940568519524363) (lf 1204357) (lf 1204357)) (node (lf 1515685) (lf 1117004869988352054) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 936825693675814920) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 8191210135125922136086) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 1035927980054724662) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126800) (lf 8486484164185122619456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192781) (lf 855780690384781320) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293461) (lf 936845484885409824) (lf 3293461) (lf 3293461))) (node (node (lf 100615582834835) (lf 7084387479601361141788) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 8486511200076538052698) (lf 16711622839) (lf 16711622839)) (node (lf 51683154018330) (lf 747674506507845644) (lf 51683154018330) (lf 51683154018330)) (node (lf 9060286475) (lf 7969930279830390702118) (lf 9060286475) (lf 9060286475))) (node (node (lf 53328528777233) (lf 1035922479812231212) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 134703462531104) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 114354578259988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 98963563118603) (lf 7305793463174249873470) (lf 98963563118603) (lf 98963563118603)))) (node (node (node (lf 2483101701) (lf 126451354222603) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1117018064128081974) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 747680004065902600) (lf 44535388921869) (lf 44535388921869)) (node (lf 17249018103) (lf 855768595756744730) (lf 17249018103) (lf 17249018103))) (node (node (lf 1302673) (lf 1035933477612863552) (lf 1302673) (lf 1302673)) (node (lf 12550840499) (lf 112157702848584) (lf 12550840499) (lf 12550840499)) (node (lf 696403) (lf 909831583300042760) (lf 696403) (lf 696403)) (node (lf 3277089) (lf 909835981346619424) (lf 3277089) (lf 3277089))) (node (node (lf 85231410240267290920763402) (lf 8265123215508996046876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34088820293658) (lf 136354743582820) (lf 34088820293658) (lf 34088820293658)) (node (lf 123710025195727) (lf 7305676342096147333132) (lf 123710025195727) (lf 123710025195727)) (node (lf 112160387686476) (lf 7969930282029413957674) (lf 112160387686476) (lf 112160387686476))) (node (node (lf 12013838499) (lf 981883680853655604) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 1103489671985922086) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941351) (lf 111063023042580) (lf 135805726941351) (lf 135805726941351)) (node (lf 954865381221548043) (lf 8191327254005001420868) (lf 954865381221548043) (lf 954865381221548043)))) (node (node (node (lf 1237127) (lf 85772108431388) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 136351924682810) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062963875027697860) (lf 93461307195400) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7382745150) (lf 882806692369694746) (lf 7382745150) (lf 7382745150))) (node (node (lf 3288473613) (lf 136353133297740) (lf 3288473613) (lf 3288473613)) (node (lf 134152566751396) (lf 136354743484488) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311307530437) (lf 999917870841004040) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211569) (lf 936849888569327652) (lf 3211569) (lf 3211569))) (node (node (lf 8043618172539877081226) (lf 819749695013699628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 134705073340424) (lf 4362592303) (lf 4362592303)) (node (lf 53332220182560) (lf 7969876222341210996748) (lf 53332220182560) (lf 53332220182560)) (node (lf 774704900767711243) (lf 7674755358550294872112) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 15369281699) (lf 981883682330198068) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 134702926594110) (lf 125908377182341) (lf 125908377182341)) (node (lf 15235375275) (lf 936859778536783892) (lf 15235375275) (lf 15235375275)) (lf 105560632983563))) (node (node (node (lf 1155085) (lf 98966247637044) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 136351925010490) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 792724797103849480) (lf 14027448523) (lf 14027448523)) (node (lf 3260681) (lf 747687700647411744) (lf 3260681) (lf 3260681))) (node (node (lf 3422740499) (lf 1035953268822163556) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 8265123246295321624660) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 1071933684510261260) (lf 5973385289) (lf 5973385289)) (node (lf 3342663) (lf 909828290939273254) (lf 3342663) (lf 3342663))) (node (node (lf 4228128799) (lf 94565516771372) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299327646) (lf 134703462531092) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789635) (lf 882787994900283412) (lf 15369789635) (lf 15369789635)) (node (lf 837764098019508268) (lf 1071964475802632260) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 10847144907794593103878) (lf 8486340043499488362550) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 1103500669249847366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584210991) (lf 7969732112650693017622) (lf 7584210991) (lf 7584210991)) (lf 16644137032))))) (node (node (node (node (node (lf 548869) (lf 112157702848523) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 8265006136212335362102) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 1103512765085892696) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856716849) (lf 828759098526138390) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017446539126980612) (lf 1026919681288339508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 105560633049152) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 909818389160312840) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 882795691481792544) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 16644243568) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 8412724220483030745172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762026649) (lf 7674521151578461880332) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211601) (lf 7231979452087373643814) (lf 3211601) (lf 3211601))) (node (node (lf 4228112407) (lf 8265096202707324796972) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1103478675795738646) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859779) (lf 101165404733460) (lf 1859779) (lf 1859779)) (node (lf 1008900880973791243) (lf 1071965575314260038) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1335431) (lf 136354072715354) (lf 1335431) (lf 1335431)) (node (lf 10994466657705893576714) (lf 1117009268034928694) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 91262015406088) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 7453376400973216923670) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 918836588766134330) (lf 385041) (lf 385041)) (node (lf 12953460909) (lf 1008911877164236864) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461298487312) (lf 972874282441244680) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3277079) (lf 118759604551712) (lf 3277079) (lf 3277079))) (node (node (lf 819742003801809030) (lf 8265006121918684200988) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416622745) (lf 1117018066544001114) (lf 12416622745) (lf 12416622745)) (node (lf 122060489244874) (lf 882782497342226444) (lf 122060489244874) (lf 122060489244874)) (node (lf 9060614155) (lf 891813892698193962) (lf 9060614155) (lf 9060614155))) (node (node (lf 87046201075363972919820304) (lf 8043600170231632674868) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 1103486373316771876) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 101166210138132) (lf 16040911075) (lf 16040911075)) (node (lf 864791188308672523) (lf 7969885257028256448574) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 2483200005) (lf 16643915787) (lf 2483200005) (lf 2483200005)) (node (lf 26391299309604) (lf 7822284280641524072506) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336164282380) (lf 936831191234035720) (lf 42336164282380) (lf 42336164282380)) (node (lf 141303956054201) (lf 828753601236353050) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695883) (lf 123155503644744) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 116555749425224) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 936856480001851400) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 972891874627551264) (lf 3162407) (lf 3162407))) (node (node (lf 120407194837147) (lf 8486511165991677591580) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 16441933832) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 882806691430170636) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 119856969113690) (lf 972878686393663536) (lf 119856969113690) (lf 119856969113690))) (node (node (lf 12013887651) (lf 136351522029620) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1103512761730449446) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 936853181466918932) (lf 1892581) (lf 1892581)) (node (lf 102263910432826) (lf 8781587036667273412678) (lf 102263910432826) (lf 102263910432826)))) (node (node (node (lf 9740205138888510980100) (lf 94568201125932) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1117009268303364154) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 108856349032456) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 7674701303260138422298) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 116558434009172) (lf 3288604689) (lf 3288604689)) (node (lf 34088551858214) (lf 954875278705459276) (lf 34088551858214) (lf 34088551858214)) (node (lf 6376071239) (lf 747674506507747340) (lf 6376071239) (lf 6376071239)) (node (lf 3277119) (lf 7674737337554715590692) (lf 3277119) (lf 3277119))) (node (node (lf 18143888187405) (lf 8486340038001930223660) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228309039) (lf 134702523580428) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564909264) (lf 7969903243938975268876) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 918820090991050763) (lf 891817192172601406) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 12148056197) (lf 1117015864970575924) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 134704671424600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857051963562) (lf 693636808134836246) (lf 130857051963562) (lf 130857051963562)) (lf 116553870278667)))) (node (node (node (node (lf 548875) (lf 1026937269984591883) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 1116998272918487094) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 76967961526280) (lf 48933166964745) (lf 48933166964745)) (node (lf 7583957040) (lf 855785094336987158) (lf 7583957040) (lf 7583957040))) (node (node (lf 112711552868493) (lf 837769596450062390) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 8265096213702441074752) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 101166478606344) (lf 16040845519) (lf 16040845519)) (node (lf 3244303) (lf 101166210138144) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 8043591149838238384156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 8486529211176512684116) (lf 12416639157) (lf 12416639157)) (node (lf 136354006204568) (lf 828747003226963980) (lf 136354006204568) (lf 136354006204568)) (node (lf 3285391) (lf 7674728331454972461094) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 8265123224305089069100) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 1103503964563554326) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778798148) (lf 936833390257324052) (lf 6778798148) (lf 6778798148)) (node (lf 136350985707564) (lf 1071967774337515594) (lf 136350985707564) (lf 136350985707564)))) (node (node (node (lf 1597579) (lf 123152819290123) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 981884781841825846) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698520779) (lf 108856348934152) (lf 14698520779) (lf 14698520779)) (node (lf 2040053) (lf 7674755344256643710998) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 102264782848058) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 1117018064799170624) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159329751244) (lf 111063023042568) (lf 123159329751244) (lf 123159329751244)) (node (lf 3195163) (lf 936853181466918944) (lf 3195163) (lf 3195163))) (node (node (lf 14496768150) (lf 981870486714122268) (lf 14496768150) (lf 14496768150)) (node (lf 16711688377) (lf 1026943867859796064) (lf 16711688377) (lf 16711688377)) (node (lf 999919527894007962) (lf 999876089398689804) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 94568200896523) (lf 999900283755282474) (lf 94568200896523) (lf 94568200896523))) (node (node (lf 2617548835) (lf 1116994974249336884) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1103496268921569316) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 101166881308692) (lf 16040911015) (lf 16040911015)) (node (lf 100063074762763) (lf 8191291221909447508030) (lf 100063074762763) (lf 100063074762763)))) (node (node (node (lf 13221798021) (lf 864776900563173404) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 8486367067296275890234) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 84664543035400) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105581) (lf 7231889373497756303386) (lf 2105581) (lf 2105581))) (node (node (lf 1433759) (lf 16644243528) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 136354072313928) (lf 1482805) (lf 1482805)) (node (lf 981901281160872082) (lf 972886377069330440) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863))) (node (node (lf 120407194820755) (lf 1117018062383251484) (lf 120407194820755) (lf 120407194820755)) (node (lf 104466155389082) (lf 16443179016) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018385) (lf 999900281742016524) (lf 53332690018385) (lf 53332690018385)) (node (lf 126454038847590) (lf 7969849220534656024624) (lf 126454038847590) (lf 126454038847590))) (node (node (lf 55528894275619) (lf 8043735278220454035508) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115943860034904068) (lf 1103486374122078256) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040960227) (lf 936856480001851412) (lf 16040960227) (lf 16040960227)) (node (lf 105557948629003) (lf 8191327260602071187536) (lf 105557948629003) (lf 105557948629003)))) (node (node (node (lf 221195) (lf 1008900884732313644) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 8412724206189379584058) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 122052099178504) (lf 7449747535) (lf 7449747535)) (node (lf 3293443) (lf 7453376403172240179226) (lf 3293443) (lf 3293443))) (node (node (lf 14026940557) (lf 1035947771264024666) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 8412724216084984234060) (lf 105015777091735) (lf 105015777091735)) (node (lf 5570617367) (lf 855760899175251980) (lf 5570617367) (lf 5570617367)) (node (lf 3195205) (lf 828755801064947750) (lf 3195205) (lf 3195205))) (node (node (lf 1286298) (lf 864785693971841068) (lf 1286298) (lf 1286298)) (node (lf 106115691405471) (lf 1103512759985618956) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589619408) (lf 8781650055176219508748) (lf 140752589619408) (lf 140752589619408)) (node (lf 1035913685531148316) (lf 999903583229689918) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 125906229502117) (lf 1035926877858742324) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 1103500668712976446) (lf 5302198343) (lf 5302198343)) (node (lf 15906676941) (lf 101165136347158) (lf 15906676941) (lf 15906676941)) (lf 125351037042699)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136353670062164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515687) (lf 136351656247350) (lf 1515687) (lf 1515687)) (node (lf 48933703852041) (lf 882782497342062600) (lf 48933703852041) (lf 48933703852041)) (node (lf 6577340466) (lf 972878684648833046) (lf 6577340466) (lf 6577340466))) (node (node (lf 112711552966797) (lf 981884784526180406) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 1117009268706017344) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 936842186350477320) (lf 62127843434569) (lf 62127843434569)) (node (lf 3178773) (lf 101166478606368) (lf 3178773) (lf 3178773))) (node (node (lf 10182981059645083369476) (lf 8043600157037493141532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288719513) (lf 1117019165652992084) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 7674539165976971395084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 7674737338654227218470) (lf 3219847) (lf 3219847))) (node (node (lf 14966841503) (lf 8486511174787770613804) (lf 14966841503) (lf 14966841503)) (node (lf 140750441922744) (lf 134701985955872) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369789637) (lf 104457765650452) (lf 15369789637) (lf 15369789637)) (node (lf 98960878764043) (lf 999917876880851032) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 7158066364012550996100) (lf 125351842578443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 1117015865104793654) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 122052099080200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 747682203089240090) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 981890282084319296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 954875276826345544) (lf 3557187603) (lf 3557187603)) (node (lf 123159329751184) (lf 130854232637448) (lf 123159329751184) (lf 123159329751184)) (node (lf 3178785) (lf 936856480001851424) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 1117004868243521564) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 136354475147360) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 7305658327697637818380) (lf 794719) (lf 794719)) (node (lf 102264783069242) (lf 7453376411968333201450) (lf 102264783069242) (lf 102264783069242))) (node (node (lf 6644097059) (lf 1116998272784269364) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 1103478676869480486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 104465953177620) (lf 131407143526567) (lf 131407143526567)) (node (lf 102263641669690) (lf 8191246189211708604484) (lf 102263641669690) (lf 102263641669690)))) (node (node (node (lf 188423) (lf 1008892088639291420) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1026922976333332538) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 936833390257324040) (lf 114912724033677) (lf 114912724033677)) (node (lf 901214) (lf 828759098794573850) (lf 901214) (lf 901214))) (node (node (lf 1187857) (lf 1026932875427872844) (lf 1187857) (lf 1187857)) (node (lf 3557064724) (lf 136354475016264) (lf 3557064724) (lf 3557064724)) (node (lf 48384216547348) (lf 972891874627551240) (lf 48384216547348) (lf 48384216547348)) (node (lf 3244331) (lf 7674638258362913259556) (lf 3244331) (lf 3244331))) (node (node (lf 8043492070650799079562) (lf 810742495758942252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244527) (lf 134703730999304) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332622901328) (lf 7453340366678639755276) (lf 53332622901328) (lf 53332622901328)) (node (lf 16644243591) (lf 8191237171017337569328) (lf 16644243591) (lf 16644243591))) (node (node (lf 10773348923200854310916) (lf 1117009267900710964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 1103500667773452336) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040878283) (lf 936857579513495572) (lf 16040878283) (lf 16040878283)) (lf 981890281211904064))) (node (node (node (lf 1269899) (lf 136350985814060) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 8486529196882861523002) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 882795691481792520) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 8191291202118238208026) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 1035951069798908000) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 1117018065604477004) (lf 105015642841239) (lf 105015642841239)) (node (lf 51682550005782) (lf 936825693675880460) (lf 51682550005782) (lf 51682550005782)) (node (lf 3227975) (lf 855785095410728998) (lf 3227975) (lf 3227975))) (node (node (lf 1302559) (lf 1008900880974020652) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 134701985955860) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806307) (lf 747680004065902612) (lf 6778806307) (lf 6778806307)) (node (lf 136349911965724) (lf 936856486981271620) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 30239724199971) (lf 7822257256844736544822) (lf 30239724199971) (lf 30239724199971)) (node (lf 6912860231) (lf 1103512763743715396) (lf 6912860231) (lf 6912860231)) (node (lf 7584211047) (lf 972859988789952534) (lf 7584211047) (lf 7584211047)) (lf 9060614216)))) (node (node (node (node (lf 1335429) (lf 1026940571136852058) (lf 1335429) (lf 1335429)) (node (lf 1515697) (lf 8265096208204882935862) (lf 1515697) (lf 1515697)) (node (lf 99739700883462732043010058) (lf 999876089398525960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 7305793441184017317910) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980976582794) (lf 100065759592502) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124835161333678096) (lf 981890279399964736) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192777) (lf 882802288551657480) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326229) (lf 107764488110112) (lf 3326229) (lf 3326229))) (node (node (lf 100615985504407) (lf 8043618171436002656284) (lf 100615985504407) (lf 100615985504407)) (node (lf 136901614297241) (lf 1008926170815397978) (lf 136901614297241) (lf 136901614297241)) (node (lf 50033282596890) (lf 765688905285763084) (lf 50033282596890) (lf 50033282596890)) (node (lf 112159246352395) (lf 8191291208715307974694) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 53330676293661) (lf 1117019162968637484) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 134705073340448) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 118753161642004) (lf 1892455) (lf 1892455)) (node (lf 136351521865735) (lf 7674728344649111994430) (lf 136351521865735) (lf 136351521865735)))) (node (node (node (lf 4630585349) (lf 136354877718539) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1035927977370370102) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 792716001010696200) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130777) (lf 882790193923620890) (lf 16712130777) (lf 16712130777))) (node (node (lf 1433745) (lf 105563317731392) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 136353132675144) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 936853181466918920) (lf 6107603027) (lf 6107603027)) (node (lf 3326241) (lf 936857579513495584) (lf 3326241) (lf 3326241))) (node (node (lf 85232590831888008332066826) (lf 8412697168098940895260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820228122) (lf 136354877800550) (lf 34088820228122) (lf 34088820228122)) (node (lf 123710025195679) (lf 7305703363693911605260) (lf 123710025195679) (lf 123710025195679)) (node (lf 116558434197588) (lf 8191327239711350259754) (lf 116558434197588) (lf 116558434197588))) (node (node (lf 15235063971) (lf 1008905279020531764) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150531) (lf 1103490771497566246) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 114361557975060) (lf 131407143297191) (lf 131407143297191)) (node (lf 981886979388424203) (lf 7969903275824812474438) (lf 981886979388424203) (lf 981886979388424203)))) (node (node (node (lf 1368199) (lf 136349912072220) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 7822338323837052616762) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 936861435992506508) (lf 96760244731912) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249018081) (lf 891813891624452122) (lf 17249018081) (lf 17249018081))) (node (node (lf 5435957261) (lf 981901277200597076) (lf 5435957261) (lf 5435957261)) (node (lf 134152768102564) (lf 136354877718600) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098997070630109380) (lf 675616911396077580) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244337) (lf 972878685588357156) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 8043600165833586163756) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 134706147213320) (lf 4362592287) (lf 4362592287)) (node (lf 123710025179345) (lf 7453376395475658784780) (lf 123710025179345) (lf 123710025179345)) (node (lf 774704907143184412) (lf 7969930285327948841008) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 125905692565667) (lf 1117012566435643444) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 134703329247300) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130857723248842) (lf 972891874627551252) (lf 130857723248842) (lf 130857723248842)) (lf 136352327852096))) (node (node (node (lf 42334217707533) (lf 918833290231250996) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702695) (lf 918839882200711232) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 101166210138120) (lf 14027448519) (lf 14027448519)) (node (lf 3293449) (lf 765702099425329184) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 125354527031396) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 8412697198885266473044) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 5682272791614206427148) (lf 6510288969) (lf 6510288969)) (node (lf 3162443) (lf 936849888703545382) (lf 3162443) (lf 3162443))) (node (node (lf 6375612447) (lf 136350985158700) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299262110) (lf 134705073340436) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 891795194289242132) (lf 15369789603) (lf 15369789603)) (node (lf 864785690750451723) (lf 909835988728627270) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 10847144912193109417990) (lf 1116994974383554614) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457193447558) (lf 1103500669518282826) (lf 126457193447558) (lf 126457193447558)) (node (lf 13503521126143398363182) (lf 828753600967917590) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1008918475777507404))))))
set_option maxRecDepth 524288 in
private def p34594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af638786bc8cd71c5c33546c18e2e1bba339c7170d81005e33980168cdb19b400b466b8cd6005a333c667002d42be0708055215d442619c818304e60da281fc059207d417607d805720b9440e0bc9102a19311fc864501380f2404a7f6c0611fd910de03d8436814301d4050409d80ea027216ec63505b9083602f820c847701e411d4feb80f23faa270c63309c1048602e812082530174094409b80ea026a04cc0750131027e03a809e82470174091459d8c621672272c63309c9137e31984de89c718cc27142db8c6a0b6a16fc63505bd0b6631a82d88c9718bc3254fe380ee3f8a0abc07702ad055603b815482b701dc0ad43ff80c20ffa200c0610801401e31a9006a0030eb48004fdb80be3f6a369c6d3044d441e2f78652a20b15f41db50afa15e018a881c06f01f2058409e51018b0e00da092c05d024943fe22b84b2a1fb1994329507d81c641f2093c05d024d43ee2f9825ea0d309b4073838705351b5683486d4a1f3198c7f450f18b360f8a345d0f108da154c34587150d6e1c140d48297094d100e0308402a1ef03042a450f58bda0982374c70d0dd11c0e37587028d5b1c5435646cf80da03741228043010519be00b866f0d9d43ce07b811a8db700cc00e83e4816f02dc30386da83fb01640fe50f181d611b405b46918d2202da877c0f108fe0352831c0f10902035248ed063010d244e489835b123943b615280d4a1d70e1c0d050e981da05d2873c6f50ced19d602a80730cea432a872c31b0605432602f90c8a1c710e425950a1a14206a2870c3a30849419683280b6a07f09c481f50df81e24372380c7170e01437603c827d01a9019e02a80b70d161c5433b8067000a410286dc5310cb5436602f827f01a9435e20984a2a1ab12042a550d385ca000a868c039010d433e33d86d6a19711a402a83a32195433602a90cb881a0fe2864c5b308011a5634a80b6a18f02dc34587150cee019a7fcc5531ff1431633d8708a1871a2c05b46db8db60a7a820d04103f942f602a90bca18319ec36f50bf81c201a602a8068a17b00f403150bb81c209ac00150b980aa417a85bc387053d41462a984a880070154001870d0d9e07ec008800520a1000e02a867f0d52000a832d06503fd1b9e38786e6a0ab02dc82a81a8a16b0a0484c5059802e02dc82c866a8db31c3436c50b381a612da858c05d032a048a378c7130de11bf637586fca0c7418c05b468d8d1a02da7fcc0b709523fe434550afa1060682856c05501b2020c03290ab8cf61a1a854c4c1214f14cc28d50a585020dfa112c0710449428e1ac8388a1431a9435d509f8e161bac344507b80ea03b412b907a8ce319c4385466f8e1a19ba349c693016d402e15a82d28da71b4c805829aa13b0ad41a0509b8a6e196a84cc18f0705425e03e8174a12b0ae41b1833c8d331a6438b8678a1270ad419e509189060352847c48f0a8d423602e819305de0482845c2b505a1422611380b720b21b52843c7150da542160d985a104011b2e38986caa1071aec33dc7130cf541f602c907ca10303441c1507f843a097a83ec03b00c51a1638b8684a0f7012c04c506f80e201640d9906f044e1b2483cc7170da9419683286caa0ef01648375075878a1652839c17902c602dc04290638d161c5434146c781ba091414e46758dfa19c605b86750d2919a636386cf0cd219c433b86fb20c51a3e34780b6a0c7418c0335071816e0fe434786f78e261bda837c1b303f941b607d85a88007018c001811aa0d71a14834c7170db9419e03d847d01a916a62d480b68d4b1c4c35250658e261a3a2d4c6910b52046a371c6710dc5418e00383f88d431c54350506180ae00f4070905f80c640ee05b903b0ced1ace38786b2a09b4134363505d8302046a82dc7150d8d1abe38b86ae8deb1c5437a50598e2e1a3282bc6b70345415681d86b682b301dc0ac505387060a041cd46a78d4e1c3c36650518236018c827c6a1209b1c5433b504b8d72412638b8698a08f0d4c32c50458ce21b3a821c0e90341410636780b70ce21a4a0aec07702b940fe0d981fa82bb03fc0ae503d853602dc36dc6db20771c54345503984360e6a81bc0bf070540d6248845c86fb01dc0ae437b86fa033c1bd503381a20dfa0e2c1c3038a18b2818c49f0aad40be156839aa05b023423250258c6a4092815c291071140a625e84d6a04f0fcc279502585760b6a811c19706fe40860698548a03f18e431786610632192a80ec4c10a35406e0cf838aa03318cc15e82da9f8f17dc1f98fc6a02f1984317832f0c9540560468170a0270a1c11d44b98bd610bc22e44af895e030425c501186b60b9a807c4fd201b12f426a41bd837a06ec1a84ff5875a3fd2805c7150db5402605e80c10a850fee03083fa8b531c3c35343fd87fa16a42d8862ca00f0af416c5005818e033401b5003837a06fc316500180c212141fd4fff891e03527fec469094d3fee24084b69ff31c543824ff7850618127fac07b090a10da7f9c5630ca53fc633186529fdf01ec1d38fee8a8b01841d283fc8a83151406885409fdf112c23e84369fdb11fc1fd4feb838208ea7f4c5f30ca53f9e04981749fcb041c0b74fe3820e055a7f0c4c7099200da7efc2970c1d3f7615c835506753f6e0e0828504193f662998fd7898214627eacaa909fe2a227e9c297048d3f4624d849f15e1) (ReplayFast.packedGroup 6 0x1640d78666a4bb01cc239870aa4b709dc0c5868ea4b303740738c0ea4af06bc0ea525581da094404e5253831e0d1c0aa52519ef2104c7c8524f9b7e104c6dc524d891a1002925c47f0965093e13e824f249306ec11d52478bee2b82922c4bf0a35490e14b8388a48300e421e8084827b060407d813ca47f443c343523da156020a89ac049226948ee03c828701a948e67fa92378bd6178291ac0e300c548c620a84d324620192919c0f701f63382918c699022948be082837ca45b19ac33c50cfa19e0892915c241245306cc11252278b0618ec3165225855617cc04782608dab09a414d86d50449488e13481b1047e089a910c18d01fe04a27dcc4851f71487e0c78347050e0de290ec3472025486e0408448a4330d4c111834aa42f096490ac0ed0139484e1b5921185860d2a907c3630cb5482e905839aa41b123c7fb520ba2ca15ba904c4bd09f6135a903c5730c2d20fe2b98590905714242b54811854e0e6a402c32305b51fce33086528ea3201441f84f9241220ac3a8850710221fcc29b84bd201e481c2ab5209907e14243a8432b86560b6a903c4f909e610143f9520580de01cc8e55203850e0e02900c4c509bd47ce28191f09f97123c3024fb9875a100a6b4c56f0ad60e6c8b283969acf0f1c8074d5d8c5e20f632f8652906b140426d482180da01c41f4c1d104950f7e1ef802107d1201641a87f3104220448f9882b0a0201b440291f7107a127c6b4844b095d201641a87f3104220448f9882b0a0201cc6b38805093212bc7e548358fe62084408883f1aba0f1c41a4d5d8fe6208440891f310561404039806d1f72357441e849f1f7647fe22784aea3fb0a5c24f860ea3f711441f44d6780e601b46b384571f96127c41e51f981de02728fbc04d08a247d61d383e0906b172c41a51f3907e197c31786530fe62084408807300da17ac40283c3088d208641084e0a3e3131427051ef8c26163a8f6c2bd06a147ae26284e2a3d30d6419f51e780da01c48e151e583de0b728f1c2bd05b9478604b8174a3bf0c8c16f51dd87ae138a8edc1e905bd4766159835b05d1475e1eb859ca3ab08cc1a851d38af6177a8e8c3530699473e2178526a39b053429451cb8a6a1472410c06f00e612ec2628820a3930a1c1bf51c78afe15f401b51c5898a149a410c51f1041470e14b8248a383043c0b545d18ba2194a8dfc32d073546f611985e0a37718cc32951b984660d2a8dbc07300da46ca8dac2a7072946ce24e844482d301bc036819f02d146c625f851ea1330a1c1a39098a35f016437d86f7208a46b6347800d03f946ae03984750e1546a6026809aa34f059c041436984da0e1c1b451a58b02177a8d1c03f0812439e1fc90e700c93d56204840f1ea946860c680ff02a9467e2f98462a33b14847f1519b818216048995199863604a28cbc18705ca046a8cac271036641f433b905b210e40fc11582e305ca0cf28a9c5e922a5464e0aa8159020e149a8c8c66f03f9463e0c98122a2031624880518d8a2a150a8c5c55f0b7712042a445b58b6a16ec31651898a2a152a8c3c281055d46161d883af0c59413682681fca3070b9407b903f0d4e046a884c47f08051b9e3739108a30304ac858517f835e42f482681faa2fb11b4385517b80ba064c06a51798072104c220806522ef42ac0425175832a04828b9c5eb0bc945c606c803900c545be13a868ea2db0dfc8b5c38122d30b0c1a8516786de03528b2c281032e418a7ffc1971ffd1b0e0d882270d86075a8b1c60522c316042f2515f80660fea8aec1a3010a1a1435c515ba1c20f928acc48f2265455e24584029fff0a3c7ff5155891610028a9c57b0bc9454634d8686a29f153425b514da106068a8a5c3a52293122c1fd514788fe44f28a2c4410109450e2aa81a2a2830ad419d513f817e02f41bf425b84b6194a89ec3a507f544ee01a83e2a2730ae419e51378c92143a82bc70b20ad44d62698114a2670a3c30251318bca15ec2c481f2a25f08f404e512d870a0e02895c193024d44a680181f2a24f19ec0325125891a151219ac6350c5e0cd2891d08b022544861cf83f8a23f17b412f511d851e0dfa88dc705094544662f58652a22f0d4c1c551158b360f92889c337070a0de2888c005221f19ec031510d82f2058401d90aea21703bc22b809ca1e7166c877c3a507c943861d583a90c59435e11e8098a1a30614385505d80c6413c82e50cd851e0e0236bc2b305a11b0e36186d68613126c221430186021894184468b81d61a2a369c2690da52476036891ca0830164820506580b24192839c0db20e50ff603083fc8ceb11c433a466980b619a2830c17b20c1430e07290d6a0a311b482850b784da42da85dc07321c1421602d9084a15b01b4856506f82f643ca38bc06121dd1c560bd90ba8e2711ac866471180da4342387c27120dd018e02a806280cb0154032413d80de04f20fdc05903f5021e0368086844f01c4113413f80de04fa0a1c06f02850fe602d83f8810701b4041442180e610820a0c06f0281080602c820083ff01640ff411b80ae046a20fc073083d108e0398422810b01b4042470d893a110a115c071045510960398424845301c4114466d8e2619b2361c7130d851a6e389869a8e171c5486146678e2a199a37fc7150dfd1bae375870a8de71bac37946ef8e1a1c42362c70d0d89)) (q (ReplayFast.packedGroup 6 0x13f43ab873f23e630dc87f80611b1a366c0b68c2519e52dee6118de316f64af42068dbf0e923694196821f1b5636d25bdcc2308122dec207840d185230d46df8dcf1bbe19242b087571ba314149884c35819a032402e855f1ba204bc9618c351ba747c42a54c37819a032405d802502ae43fc0ba4c3580520064618c5c707c930a65bd8de51bc2374c2b28c2708aa194a613c0cd017612ca612c1630e55308e61b930f18461d3c96c85111869308e02f8c2700ba308461580cd184a13ac61a855f186630b423580e907e613bc9898c29262a01b4039806f181230c46118523254930a602f8c2704d6087c614531380be4c4c613531582f64102989c1b7036a185a987cc3700ba2d0c097930f0abe15842828c33185a4c469708652a61f378c986c74f1061378e2a68de2a617087c652507380de41ca984c7010d914c1e13b90d2a60b087c7af4de3908a371e27f85569b4b08746d24dab80be36ac13580e3035e01746c080c91b3a05ec38a90bd21a60b8433b8dc720b643340fe85a11bc52dee01480190c6618c41f28b7aa60700e482f53019f024bfe2048f76a22b00a400c9114a2a30454268850a9c83059c8a84d159a2a39040b28d289a2b059c0b08d14a5fb10bc2ef52fb8a46151a97cc5f3012e1192422c49f0e9e211297bc4e3098a150a97ac1af25714bce3a7850aa5e30e8c20f52ed897e1352973c2e50b514b766068c251812058c6114c0d981a303c0b28c4e981b059c0b08c0ca5a307442ca52bf8b320f8a8a8c08522a204523a7c74f25a2192497692bf0a0e4b7295fc061005200649738cad257e4b8a973c0290032103420292e6a5df4b8c65652eda5a219249748738a1cf005400290e6a5d70d4c84d52e980ba04b2973d2bf195530b60308c2d081a104c6e64c2d80c230bc2028c2ca5cb0d4c32d52e3881a104c7b952e1805200642cc83e4a5bf10347c252db8be2194a968d2db0e9e4b44969806119ba10347e452dd8e92127c3a952d18e724b6c19992d083f342f433b81f90e154b6e96c805d259f0ccc09951a3873e468a966c06100be102c20b8c848e9f4b3419992cf259a033405d806100be017410f821d0b9212dc96c8cd71c623c747e18eeb1d8e3d7c39c826b0e321d3c1f89060a5b31d2427f8738a5af018402e8cdd189613ac66852cda5a64b3296ac5f70cad4b4e06680c90a914b4606680c90a923e5a967c0cd0192152432492cd819a02ec96452cb9f0a16847cd52c9896e3e4a963c35b0cb54b160a6816e8d33045434c8062a5871d3c1f98738a583155c3a452bf8b960f9295ec0cd257702ec25b436982fa0da295cc26b208119a633481fca56f189c31581caa56b0b0c1a652b3835e4ac613c81fca55f128c893d1270e114ab60108029005e00d47f084dea557401420152a9891a100a953c5810bcd4a9622892a3874e10da950c26f01ba1a3a94fc52106f94a7628b8142a53701c40378c97068e315a1dac3b50c594a662918ff4840309c41005297820604a294ac223083a179a949c315072d4a464438859021e238a947c05d025d1cc6395873f021e1cc2946c1390a354a2e27284c707c54a2631c831d0c950c461889024a50f0f142c75285885e118a93ec5730b1d47be8f782d2a4ef0b0416e51618a6a1462826c35b0715362628291f09aa701340504d0b80f601e48b04cff872a1f1e148860a8f8331fc77c84091df50f9e1f3807500f20a9c87a425d84ba0f9a3dcc07500f217c40f7826284bb01d403c82a703c209723d9c1e105bd1cde33085070c950f9e1f387370f951df682680648e6f0f9c68587370efa1f1c3e080c701721ee425b849f00ea01e46a68f2b0482090c7a2821b1db91cde3d985090e6d1ece68586611aa50f9e3d9927d19fe0f9a6a9cd530c9533fe685866324de33fc6a9864b0a121cb267fd27719fd354e06380c500f601e431086371c6d33fe6c480c501860e0c67f480b85720cea1f3d26f0f66342c3c7877707ce01ec03c91530bd617942c085cc87cf01ec03a807900ee202c040915307ce4a1441343e79076202c06280c300ea00bc00d8741102e0f9c1c183c906c6354a942c1391a1d4a0e1228d3aa4ff126c304527da4fe14c493e928180f601dc295527f8f66342c06380c501860e0c2a483631edd49f629c8537103549ee1d19058a4f3127c3045277818a00b42e4820ca4e712742ab445f896e117a3d9c7b30cc2342c06280c307060e5a68fc07b00f2454c03a802f003617ac68f526b8792163a71bc6050bcd364e2fa86589b0f36546c3816319d9342e1978d0a9a3f0f942314cff9a3e349419c8cfe9b0b0acc1694d7183a2422a67fc07500ee33fc6924d1f80f2361468f816302ca364a68fcd8500ea01e467481611a3d1d0603d80771ae11cce3968733021e1d026f3c10f05a5360e0e6908a9ae313142964d0b865a1d6a67fcd0b05ca35c46f3816719fd169e2d3862c9a1701d403b8e371b06059c6854e3d892218226c2c07500f201dc6868e3902ce36126cbc2b924e5349603a80771a2334449358d9702ca3492688cd111c7949d631a8652a4e704e419e5271896e1182937c07524db01dc0b84d898056030c0944d1782ce058468b4d119b12059c688526b82c2058c6774d2d82ca34b2934d04f0235499e026809ca4cb071c0e4862ca4c701c41348692a4c3152405e84b4a4bf) (q (ReplayFast.packedGroup 6 0x319c074805d188a05ec284854d01ee017c64280530ac23344236872703461aec352906f232e0b843ef47278e86198c030805d188a05ec6168ccd0a9a017c6428cad0d1602ec00c815f02ce306404d809908721c9c650825119260c6c8c187dfa64632ea393c0e904d61c9c30387df070e1962393c0530e4e19c2966c68b00c21d0c6338c2d16aa02ec00c856d0ca614c49708cc3259a057c0b38c19013617cc04c52cd8d1601240308c2d199a03a402e8c4502f61d0c2a680f703461aec34d8115257712f42794dd582ce4572616c68b00c20174622874318ce03dc06680bb096610e46168ccf025e13f439f84e508ae30646e6c0411b57036c7204c2d80c215945aa8daa8e87033405d84b70e852df631384e28e8701846568743066601846668c6716fa154c4184b7d8e9e21144184b7b89d213fc986474380c24b6466785110e9e1d0c6668c670aa61d223a1c06125b2333c288874f0a62143406680bb09621d242998743098a149c22584e28d1703345bd80bb096e1a2c5be8c2c9b6701846328c6b080a319a6d4c4051911305e60e8405182d308e64f840519492dee5be8b7b00c2308c6338c2f80ba13c461c4c2396fa2dec6118c2e9b4b494c6284c2f80c232b402e8dfc98472df40308c23185d35f62b286531aef033405d84590965308e5bd85310d162df4611864f0ada35dc0bf80cd017612cc22c8d7c98472dec611868b16fa2d0c329856509e230ce02e8c43080a311a616cc2d186535f627883f1819a02ec02e80531886302c202804501b6311c259821d043e10e461d83f1187d35de5be868b1846018402f8c851906101464485651843017c5a58daa96fb30846118d7d1aee36942b2806116fa194a6d2c0cd257635de6bb8413184201846eb4da385ca1c526bfd14d00c535f66bb841318422dec6be806100ba35fc6eb8de3265e37546cd807308e608746d94d7d9aee104c34580cd017601846d293009af309140434d7798421a2c0308dcc98432dec345840909e230826bac21f1ea5308602e8d7c8e7b0b84832468b98422dec34580cd0176017439e840d096613c46c0473d8e7a1a2a6b9c26b0b421c948204c2580ba05fc0c48c38984330945bd868b1b4613c421c805d1b02115c66f8d7302fe308410f8d789843017461080d90072017c6bb805307e208746ba46718ce2129a6d1c68b081a1cf65bd805d26491a2e6128c2316f601849668dd70d16154c6cd468b80c230bc997864900ba35fc0c4846d01ca017c6d480530d164cb434786cb0e7a17342cf821d03fa06bc6d1473d8b36368c8308d9a8d170184617932f08da01746bf80290032366c34583e30e7a166c3918db3a0c2368a345c06100ba35fc617932f03120394298805308721a2c67984511baa149c92e84c50cee445485e8da28d17018402e8d7f185e4cbc0c4846d01ca014c0368039123a1a2c6d95331835e07ea997c05f00c236a41358db3843e36ca996c0cd00c201b40398cf3254a3752995c5f70b454ca62fb932786b61962990c50b06661432612cc25259b3d5c8838c231e334af4706c5650ca538166158dbb081a36fa612cb7b00ba309470284f11c2938165bd8c2500ba10346fec4f1188130960308dba98472dec02e92cd1bfa308c612932b09ce3096030805d264e333a611d30f00c201747028c23082e13a47144c2380c23094298805d1f863d6c715846d04d6087461185691d82154c39190609c0b0174207840d09e238c26fed2cd16f6033405d805d00a64ca49908f190812103c702932d1c1a388c071821d1bfa12cc6fb803d0872115c0bf83f11a114cb65bd84f11e31381602f805d09e2381278ccb7b00c2017c02e932d1e3213a4700532d96f64b349949321019a02ec030805d00a64cb47158e09082a038c1358e1f043a12cc6fc8df3089600f40bf8e2700c6497433b532d96f64b34030932d09d23d6a996c26b2652038c5bd8189257a14c400190d305c213a40308fa70ad64c8e06580c90cc60e02990d32900c22dec99193211f054c8e0308b7b00ba103c991532996f6018402e9329199e4cae2788c48a6532dec030805d09ce4c9e2748c44a64b13c461052cd96f6018402e821f259a018402e93211f064c8e2748e12a643017420784f11c2d4c3e030930f2642103c2068f90a6433e0c20b8f80a63f2fec2098bf0a63b087c7bc531b8366410298cc1d105ad4c5e8838bf4a0ef09c483b4f57819a02ec7ab4dab817603346d55305848a48fc3884563881a103c98a8563260a3e4298acf97043e3d82763c6630196032402e85631d8e38c438a82e105ca0e047d65313830e434a987c061195a32cc2058cb0a59b32b462084eb19651b7633986dc87e309ac0d78245123a021c1f8868725871b2c0fe510780520064319863107c93d5e22a84b29d87053495a4de3819a02ec22684b29bb73a942068ea09ba33ad42068eb69b9f140c3ab4db5843e3d5a6d5c6531b4b17ac2594c378c62441a61acec9081a3b0a614cf770abe3dea612c06100be3c649668f1698473ba420b8ee696f7378c5bd8061185e308c6eb8dbb082e3764324883116f601846178c231bae105c6ec8c2d16fa376c2b08dd100c237646dd87538c921d5a39ec061185e105c6ec8c2d005200641f085050e7a126c3a94c2380c22dec6178ddb00ba033405d92bd0abe376409784151b9a) (ReplayFast.packedGroup 6 0x318438c817b01d21cc464786a5232e41bc65482e107da340434886bd1a0b44b40d44d018e32017462080f700be31fc029826b03ee326c3368047043631ca647c05d188205ec02f8c7f00a6009435d868f034609dc138815f02c232a46d28c8e988b033405d8c45096d324e020806d01ee05ec3ef80db0d0e1a0c352866d0e1607dc08d4c4580ba1b14620819909d632cc278855f196930a606680bb21fd1b1661480e101b2066420480cd01761b142598d2308ae3a7a362c061185203846ed469d817600a400c83e3013a1d242c5823d0d3a1b140eb4c298d1600ec0318c290cee1a8433c868b00760664207805f00ba014c09687191a02324c7538e171e022e34837817b01ee3e2c23883a318893406345805d025a1c6433b86a10cf20664206803b00be014c7528e151dfe41bc0bd80f707da0fbc622cc450cd5324e345805d025a441c33c86850332103401d840f019a02ec7ab8e0d096210e422b8d01192614c49604d019bde1f7c6804c9380ba04b438c8199192613c47544c938d1603dc33b86a10cf200ec0cc805f00a641bc0bd83ed09e20fbc3358f03188b07dc3854c2983321034204840f00ba3de47088c4509e230a2622c1990812103495e8f768e9302ec014801901360f840af8748971b00a400c844b1fde47c41f04b7b848a020a39fc26b01c64c4a393c29707190eee1e384fd1f69066603081991d420eec10f8e9a892b061c98343bb8d16018402e81991be603dc02f8e931d421c9c064802520fa09ac33b90870d42465c75683bb02be12546948d1524a6055474c83372455125634587270332018475083bb02be01746f980f700be3a4c83e86770d42465c33f86e304d6038c05d8019013208f41c5829a8777018402e8df301ee017c749907d0cee1a848cb8ead0cf219cc824868501c600ec08a84d1092a3afc39f8eb507860eec0428d29043a3a2492f80730e3e113c75e473f80c200a400c83e10872115c0428d28892b017c0308e9301c602ec0148019004e12442098dd1222a0f841f28e890872162c0d7808503ae34a411e823f01323a6490e816e83331a2c393803b00c2017c02e80e10e7e066424a8b7b016605ec7098e011c52382420984170e6241f470f8e2b0cf219f434086490ce61af437581ab171a20c42828756971b0174030805f1c0200a400c911507c20f946fc84390b1606bc253829703ad2dee393868b01c200ec030805f00ba2e347c08f171c523d6407b907d0cf235fc824854d022a2dec26893211f852e36393868b01c200ec3988d7e8e93134408a449583321c9c070868b0076018402e84950e62087c5c68e128e63153464944958e7e018410f8f8083331cfc393868b01c2032405d806100be0174012801902be059c0b081991e2e38a46b08e7102f602640aa823d066e125483d82511dce3ce485e81af04e2433a24ac0250192055419b805d00c238a402f8f171eb2359483e90d30cee3e94843925324523ce20ccc68b02ce057c39380e100c202ec02f805d00a600642098d5f092a384c7008d051c3e026c04c8451047a087c7138e091aca01cc234907d0cee19fc38586e303320a6a24ac02502be032434587270826357c0aa816700c202ec02f8019092a3bec69b8f0d0136026410f845108b63bcc78a807308d21cc462283471d9e3c2413690608e63087c83f449582f61a2c0af80250e4e104c6af816102ce038403084951a92087c69f8d6521a6355492991951a791256064802502ae1cfc39380610d1602ec02e8019013602642f9849520f6087c16f930f17c204b43a492e30ca61cc42b0845109ba149a24ac4951aca02ec00c809b013217cc064802502ae05ec20980e100c21144291931f1ea23edc32987150aa611b486982e11ac63e749918722892b359405d8019013602642f980c9004a05ec0aa841701c2018422e91070ca6373c6b1846d092a11a424b8fc11f7e15844164dcf80e201cc79b834721a63e8a6b2c061004a09ac13b82711e96494c7924d6382f6038401d805320bd357e0b0815f01c2018405d805f00ba014c00c8d151c92397c6f58e6d013605ec2288e6f043e01cc2348e591ab741f4135903a971b05ec6bf47498e7e018402e8f81025a324c3a4474b82f603846bf473f8e9605ec02e806102fe38b45c692bd1fe6157c39f812f1aee1cae0ba872a8e97033405d874b096d3286855907c8e971c9c34580e100761d2c5c8d10f0d751d2e2a6872701c2068c39fc0610d161c9c39f816700ba341407b805f1a6e3524070803b0e963d5c6ad84151ac619246f1821d1abe018c69987290742497c33b474b80ba01846828b6b1fe6194c6b2856509d2358a39fc16102be018406480bb00ba009400c809b08ae11645c881570e7e2fc470f8ff31afa3edc2748fb48e7f02ec00c809b089e018420a873f0c3a2ff42af85268e7f02ec00c809b08b2113c22b809900ba3fcc6be8527025e139431587310e7e0b741e381ef0e952e460308b911cda35f420a8e729927154c42247df82ce1f7a622c0bb0032094c04c4c2d80e206cc3354c1980821f7e06d80848e4f018402e8c45195a30b46668727199e13a42088cd119861f7c60c4c858d361ac260cc06116aa033406486531ba64b823efc05d0c8a1d0e09787568e4f1c9c0308743195a373c89b472789f21d0c28292cd0d1601843a18c2d199a)))) (q (q (ReplayFast.packedGroup 6 0x5ec21c844f0d4602a423b8dd5183d1a8e02f80530d4631f46498c128d4705ec0738dd50e3519b62788cca827b2d1c6f18f18804f06642b1869d06d21aa468086c50d1603dc02f8053004e04f423883a30cda320c6328c9f197209ac0bd80e725cd19b607b805f00a601243368c5b18c6465c351866b035e1c6610e8c588cdb012407b805f00a619b464e8c7d232e1a8c33581af043a31c2336c17b00920334064805f00a6039c3368c810c920e1c136874309e206a4646854d25ee142a336c0e702f603dc029826b0d1e16a433682e5035e087463a413d80be014c6348c87194632f40bd80e704d60e1c3a181a90a9a4af2013c1990ac61a741b486a91a021a2c07b80cb00be014c013871918d2321c6628ca302f60e7c02480e704d6174435786850cd630b40d78c9518f21c7c90e823b18aa0cdc0b0813c8e3f08f412991a718351c660cc85630d3a0da43458719257a157c2b28c2708721c7c6178c6e8e3f30841d1847100a6324c38dc4f1183d1c6695e855f1afa13c45ae46e98c6618bc28546a98d5201cc06680bb0dd2113c5ab8d7d096d1ba606680bb09621c7c2828d7d0e420f0c5a946a980e601b406680bb1682306c6f186a59c1a12da2e8c3ef0d190da60cc869d0e323404611826b0d8a36cc073817b0d16014c2e883690e6206a43a1832d0e350da638c826b1b66039c0bd80f7019200943a4919705ca1aa435286e90d760da40d0833702be05840aa8c568e93331c024839f1b661c6465f832d02f603dc029871b0e8606a40d0854d1a3a1d2464b8c2d0d19174634e81990ac6305c23c846b08ee11c466d8b5919b2334c3a485610ba1305e34e8d010332308c2b186c51b660e1c1c28c35182e1c6413580e702f61a2c06480bb00a6009400c8d19080a1cc465c8d290346057c0b0809918a608f40aa9253066e32440d982250db2498a694c17b00a61aec3a186a500e201bc8378c9118a63486170921e9a3336cc1c3871904d6039c324817b01ee014c6638cbf073e012468c87430d1a30b464b8d1d034615346824d1d804a057c0b0925318ad34661c280cb01924a6c18d83789a0b03dc385869722a130d60cc869d0e323404611826b1b66039c0bd868b01ee014c036804102ce1d0c0d1854d0e62331c1cf87490e16324c34b83c302291d2606680c908ee152466c47438d6e0fbc385471980be36a4641469d8ac60664204869d0e321d0c61480cd017613c46478eba8e871c6434e819908121a2c01d85630d8a017c3a18e911a3a087462280d91cfa10e410f93051d191d0e362821f0e321a742b186c503321a2c3a4874301b2038c6904743988a10e406680bb0e8613c461a8d2f191f157c25b4c45819a02ec0148019096214141f04c35a0fa19e4342803b186a021a3a1c03b01ee014c6908743043a3a0261ac0f720fa19dc35091970cf21a1401d8053004a1d0c042824102be059410e8e851cfe494c71a47498e320664204868b00761b1407b80531a4e03643a1821d1d0d1c6634e819908121a2c2b186c5019a02ec0298719188a12dc0bd80e1007600a400c854d0abe141461a874907c210e46ea84f1043e350a61acc290e9313c46da471981c21a740cc84090d1600ec2b1805f257a157c282871909e230a478947198ac6157c0cc805f0e3213c478947198ac6157c2a6817b0d16066402f802900320f8421c8dd509e234e234ec1990d1600ec2b186c50e321a740708c35191e018c206840900be3c3c01d80f7019a032433b86790dfe412427887491e3e0fb41f7843908a2150c78d8515083d323e0708409081a00ec0298c45043a018c6ba8053188a103401d80f70cee19e4824874907da114410f8f5d1dae01cc92f4c4582f6038483e826b0cee19ec82d83f307de46b261acc35081a033406484f10a9235aa61ac64901c200ec07b816700c619e482491508e8701b43a1469d8812103401d80f700c2017c0298dd11d2a1a74695806d01b208747458743835e42f41f6922c8d3b1a7410e8e8a8d3b017c74a803b00a606bc34e8451043e3b1474e8073074648b483e47198a0a1534204840d0e32087c01d80bb00be00a400c8e9d1ea63bd4070817b07ca44542c58ed7217a06bc6bf867902be059c3398d4121ae075a38cc505043a038c01d80630cee416c02f8743220e1c623a1c40d08123c3c772826b0e851c6607b80e30076018c33b86a109e2103402f92e10e322e3478f471989e210348cb8719171b15843294743835e0fcc0fe471980c215b461a8faf0e2a0b8499145638e860664622840d081e1c6402f8f1d09e23f3c2b78199081a103c76385628e331a2c622819900ba04bc38c8409081e017c02983ef171a3c4498e8eb91eaa03840bd8d5a971b06643a1868b01ee31142788b8d081e102498b8f571fe5322e0b381611a312e360cc840f08123ef45c68c2903321a2c01d840f0d8a017c7908d6d1f9a4c5403683a320fa19dc92f821d1dd91d0e0cc84f100ba1d3c3a14c45988a13ac0cc4c4583320fbc345805d025e1c64636805f19161b140cc8c4505c20b94660817b00be322c06680c900a6087c653826b01ce1a4435e84f125ae152406580c90a9a3412622c71902f603dc0298c8f0b52039c6224d01843e1b12647c05f191609ac622c21f194d1b163628c4519620664235868b00ba310407b805f18fe032c0648053025a) (ReplayFast.packedGroup 6 0x1cac3fd478580da01c42f685e90f0e0fa441447578a061fbc1e487e68ea717a43a985eb10051d4e41085ed0bd61e123a4c2c306051cc6148839a8e4b1cc439247438a06192a398c07300da1e5c3ce872b89361112394c4df0c46192a392c5eb0f31045e26981168e47038c33447218c560c1a38fd04f00c91c6e09a81268e3303bc04f4669a1ce19a2100c1b304011b161e4921a8d57322c6968e4487e300e41f846a3820e4a7a34ec1af04ee07ea345c4c50a51174631690e10b0a00da2b1c3a10876107a277c3510705129e2d692a887e3036491e806286d3041c292837c85c7121c97d41f781fe42320dbc5eb0b0e10b42ef4199807648d2086c19307010336119825e819719cc36440bb84a2014e026809880530acc30b40198b424ac200bc019002e0664345805d0052103c2048e23081a38c46148d09025e37dc0b3872a80530174624840b080e311c6218f57257a00a42738c4a805301745a28ff28033017400b81990196006461c80cd017612dc206805d1be90066065805d002e1b140cc868b00be07dc01d840d003210e401492bd1c06341c10f87df1942382a014c019019a02ec25b843901c2103402e80cd0192017c029810d1c06114410f8e2f1c1601cc23883a304d641f433b86ff0e16107c0bf85150a8e38ca00cc0e1081a00ec02e80cd0176017c01480190962043470183e30b16166c10f8dfb1c1606bc85e86790d0a19cc0db81d7225e341a0fbc01700ba032c36292bd188e1cc42e841b782ce2dea065c01703321a2c06581b7081207dc01d855f0aca153402e80cd0176194c6be8f571be2389468180e102fe438c6ea41f780ba441c5c541b78196017400b86c503322d14706855f00ba312c6128c3900be30f47ab8d7707e1032e02e80170d8a06640148019021a06dc324821f187e032c2cc83e308b617cc10e8c0b187609143c540cb80ba005c0db8c470d8a066408691070c92087c61f805f187a087461d81af0ca603ac235805d00be30f42b08c4b184a032c2cf87292571032e02e805f187a033406586051ae631320dbc199002e043402e86c50d1600a400c803b081a19246fa80e10eae14141f09115087237ec85e86770cf21bfc34287df1a0e47dc7178471027b0e8c210410d80ba30cc204840d1c41009e0208dd4802f005c2b187530d89005e0cc85630d3a009c00b805f220e033406484f1191a152428285612621005e34581990d8a158c34e8027027a03dc02986a30a0a005c63480730746445410f83f318b2317c02381af04d6464200bc0270ac61a8c282868b03321b1434e813d06d24b842a6910707e613c42778017021a06dc0398b8d19a906de074817b08d603dc02985a905c64ae40db8616821b1a2c0cc86c50ac61a74013813d06d203a40bd846b01ee014c08680730e8616a40d482e50711043610f8ca2802f066434580f70ac61b1434e8027027a0da43518029003214141f083ed01d205ec2a68053015e09ac13c84a70d561afc83781a303ee005c086810b064e1e6a253c19901d210e42a6846b0dd6182c25346a383321a2c36285630d3a009c09e83690e36158c36285d18c9220c21b4c02900320da41f283e30a0a10e435187190e42334c63585d101ce4c2a2e8d30b02f60e8c2388073019a0324029826b0ba213c4380871f19b11c861b4802900320f9428286a30e320f8c21c80cd0192014c6148c1b181e01cc23883a3043e05ec60980e704d617442788701183e1c7e8c6841e8e33017c6448c2918211a8e00c802907c610e41f284d101ee017c02086a31b56316a351c01900520f8c21c80cd0176014c35184b718d50da607b805f00a600a400c836900da010438c8cd3191231ac23883a302f6059c06d86a308720f8426885050a0e045468286970d42199c0fb906e8e330da41dc8c4508720f5c10f804109f203dc02f871918b6321c06d87df08e20e8c72086830dfe4bb420f471980fa014c3518c5f18d24964135847107461c640c48c6f0abe4bca38cc0530d46010403e806d01ee00942d485d105ca1a146168c63010a31740af925318191a8e020806d02f6036c35187de86d30334064805f00a60da46148c451836303c608843900e611c41d1817b043e304c073826b0ba213c43808c1f083e1aa62af918c86d331ac985817b19a611c4039805f1912441c07b805301ce09ac2d484f105c20b9466c8cbf25a614149919310827b009c34e85630d16066406680bb0052006409e836907c210dc26885050e321aa460e809b02de148c2788cd88e33066438c87ff0e3713c442247198932126c41646a98082145407b8c6b02f6059c08a86970d5a13c409f8cd90a46315a1b4cd0106d11a8e34285d1016a0fb46494369804e11442b1813d0d3a0664014801906d201b460e8c0f0e621c8c28283e507e6171c3924369804e114421c8563027a1a7436281990d160324012836918d6317c607846b01d61a8c0c4818118de313c291817502ad1a8e020805f18b609ac029891d048a1c621b4c02708a210e42b1813d0d3a1a2c0cc80c900be014c012817b06d230746088c1301d21cc4135874309e2068c60f815f181a19b6291815686d305ec34e868b0332017c029804102ce036c60c8dd50d0a1cc42e88c8904d6329209ec44b1889009e34e85630d1606646808369004e4af409e854d0abe19b41cf8049184e)) (q (ReplayFast.packedGroup 6 0xd3a938c5ed1fe1498e04582ab04c149860e683b90b29497e2268652a4b723a427e88cea4b348840b75257829a14b2928c24507e142360e882d10c264234272524f8c0e19c291ec52d0a9548d61a2816ea45b02fc05e8380a457267c0e889f0985b10ec6165229874a0ffa901c66323a70dac94951ad85020e028d3d0ff05b1378e6f18388a2a30f248a8519d934207444f949c993920f144dd519587e615cc99551918182152a8c1c5c9160145e61ad9242a2d717245165151878e2afa8a2c4ad09560352897c535225d44de86990a8a25f1304649cd0906a6324a896c3d109c544560e8910f85a2184c84684e2a20f439c1a650ff83b6079c01b50f18a6a23ca84fd09f09451a0e37f8682957b0f241e38abca1cf0d4c68450e5826e438e26090d78a72146a869c13702dd433e39b8623210942ee9758396a16f13ec6b650ad8aa60e32853c353248542361dc8592a10b141c270507f863e192a30ac51b0c2a0b4283ec5c912f541ee2998556a0df0744836c2d10c261642828c4ff118940d627e88c69fd73c442964fcd8206049225ac0d109693f1e20e90349d8b12747624fc1893a12645634fbf856235d27dbc35124060d327d7c5f70c153e8e13e834a9ebb193c1cd4f5989363f7a7abc32d02693d5609b816c9ea70f0c8074f51803e00d41f04f4b87a6167279cc9c713ce14044eb4f378b424ae2790c481084e117278cc07500f602e406392708e73005c39c402380ee008c7844f179e2e3c6278ecef306953c6e78c84fb11d13c6658684fd15ad3c5e27d84ff15913c5609183009e2715fc0ee859c9e23121c2a44f0f89fe21f2786c09d02e93c261a6834f00f23bca77ac07700f20d3a759c49b08913abe7578faf0aaa3aca757c5510a9e3aba758ceb11f5a154c7d84ef385920b2c01b4eed88c603bc25b4ee7822a412c0d14ee580ae41b276bc4ff0ab13b3e29b8dc69d8f127c6e34ec5893225f2649cc930a35375631d8dd49d7b171458e4ebb9c020b4275cc5f70c113ad629c86569d5b126c7e34e9d8a0e139274dc5710b213a6614b8df49d2717d43054e31852e38c2748c49d1d1b13ec73f4e8b893a02042224e89852e1832743c2970c153a1624e860e9d03074441f4e7f8a6e155a73ec53525a939ce2fb8dfa9a33130468c4e6f8a724b52736c499243539666e789949c9318ec2c2862c9c8b024c720c3d908c938d624c85569c63067c1c64e2d8c520d2a715c3b909c5389e18d8db29c4b0b0c1ba834a9c47039c97a45d18c761742710c4c51c3f013c2714e0b86b60e22704c62f058618e43164e0387020d2a6d9c20b1b653806158834a9ab7055c6ad834e9bf714dc32b4df98c720c641814df5871a37d41264df786a640aa6fac16705ad37ce1ad909a990f12f429b8c869be314943164def946e373c4cc4deb83a231226f1c3530695375610590e49ba707441684dd1809602826e7c1d10dad0ed61d983b49b6b0b0c1b5834c9b6718ec3a44dab8102111a3d4c0170f5136a6025809a9b4b0acc6ba4d7f8416170a6bec3c91af3043c61a4d7786a60e226bac1cd05a130d661a84d89ae713ec5984d6d897a35961e484d49ac714dc2ac4d5f83ca097a623c3a7188d356e0ab916a9aab130430b4d4185860ddc1a54d3986a234de1a5818f02ad34be2e185cc9a5b18dc2e14d298a6e13048134d1d833e23d268cc5390a31342629c865a9a0f03441c04d0587b2138a681c3150601340600b87f88f9b005c3e64cdb86fa05c266ac28719a7063c1bf4ccb826e4272662c359067532f6018837c994b12443074ca38a72483a650c4910ad9327e09c909c993b043c8054c97860a32560c680ff02ad324e09b834c992319246304c43854e310a646d24f1855322e4d8835b134532261988396990f135427984050aad320e087884e98fb013c1f24c79833e156263ac4bf22c131c629a865a98df49446594c69897e429a38dc71b0265319615582648fe718bc3f94c6386a6450262fc35914f131761ac909a98b70a9c1324c59821e482262bc10f1b09315608784d698a70f6c627c1f10b3931364aa810f1631312e2fb86588fd7005c3f54c49821e0b5a623c1e50b391e5600b8794988b18f43164c4383ca099261fc10f09b530f61ac90929877135c61ac61505a530ce28089c6985f067c2ae4c2d81ca4aba614c04f21e1309e0ca81288da701c436941178092045a013c0db004d309603692a098470f1493e4c2180b2496a60fc0e10345306e24092608ceb039433a40cd8bda033260cc0431af1305e0c2929c982700f492b4c1181be4512607c0f12495303602091a69817037c8bc4b8d81d241425c5c0e7216d2dee23a8424908b11c485d483184ea4212416c0392159158e234856285c70644171466d832219b205dc0ed01751f7e02087de8e6f0cc439b4821832e4332401c32123b51ffe02b906e8e23036438847fb8bd2474a351c1910d451f9e0c8919c8e570a147f547258e5617a441b87250bda1e240e887e68fdf012c0f947e780da01c412587888f3716843344799829a14aa3cbc14d0f1714a431583508f0b01bc038909c8eaf123c3a9c28901a91cae32787250ea617a40368073088e46dc3c284450922126c3c5856f0e561d5c40a478b80e601b43a98445092246dc3c2864f0f1615ba395c3c900e601b439587ee8f171d4c039806d0a06) (q (ReplayFast.packedGroup 6 0x8cc9095403842a0e52a00c27904d62f6a9ffc1af27fb09ac0fe53fb82fe009a9fcc21d169d4fde22b91a8a7eb043c4e6537581ca4dd29f9c10f12694fc632681970ad54fbe4a5810f16194fb631a862f0c663ce4318930103a235ce6b98b12a7d718c431990eea7d322340e88900a71301249c440b781d602da9f3c3630cb14f962f693e38b0217829f0c32f23694f7e999830aa7bb0c0c1838193261a048a9edc22f06a144ee00f913aa7b3038c85e53d787ae137a3ccc42f0f314cfe247848723494b360c8933e8ba34bec2e846dd81c609a40d8803d047e0a6c36e81d4834f154c0d350c180aa038c13486909dcf430485e4e3f8a0a139271dc0f702f63b9a405c363101537c66f883509a1f38fc71d8d0e877f091400a80070d921a143398c1903ae15d41df858e9c7f059c6874d9f84ee07fa6cdc6232599293e527836314151e6e23c879a9b3305f407486949a4f11fc2004d139a2605940b08d269a27344c0b38e3e9b1b36346794d9199f236440b18d9e9b17362c0b18d989b1b366c0b18d8c9a1f348c0b08d0e9c77059471d53d590761e3c0e887a28dc31af437053d3805e0f8a9e8c03901054996932823aa547121c29192a2a79f063c1a3919297232e440d553cd8746145c21253cb8a2a055a9e4c59b27494f1e9329012a183430414d53c58ad61f9e3f384e0a787198c1cc505584da41529e0cb9103514efe1d1847107f14ef601c8064a77702f406884b2a773198c28281350ad604bc2708317032a4a5a9dbc08110ed4ebe00e93aea57f00cc00e85eb257d4ed60c88154a767065409353b185f60bcc1c94d0d80e201bc68640b784de02da36ac1b1047e1b529d7c03307c542860bd90a102354eb62cf81af03f924c62f68d5c925f24c429a892ea287197c2b74eb181d2450a757ceaf1d614cce07f9332a35f46bc1fc800f002a41029c3c5e9270d4eae327825ea75310bc29653a788d212929d2c04f03e54e8e98282daa743121c21b539f8bd61fca9cec2232281251e1b98392924f251c4934cff8bee33fc625539b854e03324a4c4350a4d0d9e0c58367272d251e4a4894b0b92251c2fb87c7273533fe1a98cfea737252c2e4832f0cc2251c1ca8353189625229ccc31707250c361869024a72f03ac236903ca72b013c996539380ba3c2407f8036a18f145c723472384d61c8a372c055218d0a76075829d094a1bac3725391a65e404a9c7c03b01f20584070813f26a601929c6c0f902f204fa0e4c23b0392177a60fc55102fe307a9c5c0ff0cd948c601d9230a7130e7c20384d307954e1e2bd85e0a70b3c041728f6c86af0d5c1c453838b021a729c0c13721254dfe18d8300898703dc26184f49ee33dc42d08f66a6fb10742ef5083827242a23f5c0e10342420c032474f8fd6340429b874ea6f718a43108306a6f331fc2d08cac85cf0ae41aa82e6a37b1a741198e2c8d3b17b48de466f835e19bc34e4c898cc232228cfc097233d314e2f98c52a3af17bc8eb4c1981ba3062942c5eb250920ae32f882a981b036c60653778c72197c18f936883f301640fc45a980ae16a26b4c6631ad14dd6209803f00c94dce366867d00c600140fe5371a60a0caa9b7c2ab054603529b6c6330a1e2f9a9b5c5f50c114da6284864aa6cf0b0416d53658a0a13829b1c5050ad531960458c64a6c301340b6535f80ea01ec231535d80ee01ec296516d823a0c1a011c07700f2030c062916d00454d1e9a38a96a6b70d644d553598c52188418253578afe07749aac20503954d4e3578678a6a3030c2a445bd8b7a18b2447c359111d4d3e0cb837ea69b4c5c01b534b858e0df29a4c03702923c229a3c4fd15110cfe1118137067d4d1611f8388a6870f5426384e2a50701dc03c83509e473c8c9418ed0997b32f411d532d80f64cb29a0c54705c64cfe0cb834ca67b0d6419e533b8b7614aa623c14b188d4ce62a4852aa66f09f414185e0a66b09f411d44b5817a12d2999c18d024530460228c10a65f0af416d532d874e00da995c0d304754c961d98436a31f0c1c8c783028f1715ec3c553238a7214dc5905191817a4642990c35907153d867658fb1070e3d826edcddb18c14c760a38528a62f05240b753159c2e32cc7a38f010e2a3a9a97bc63b25f618b295ed2bd25ed27d61ac89f4a62714dc53a531180760192987c3a526094c36183930b820618b2982c2bf058200da97dc2c525f5442e026910aa60325fc4cc8501131904ce0ca81328f171e2c2f052fb858e00da97bca5306c6283a57ec53715f94bce1ac865aa5cf150496c8548a5c349dc16e82bf006d4b660a3816ea04f130429c9026a5af3f8427052d3812e1182966c62b06054b067b68f47070e3a9a57ec53915f9414629b853911d5291e27d90509407291c1b18a02a57b0d6c1ac89fea56318e41638302a55f0c7c181478b8af617b42f2848903ca1e2a950c35918954a7e24d860ea53b126494e529b811605c2623c4cd0a511e2e12f85c71fed11962bd85ed046617842328c47029a1e2c1a7828f032e45b2623d29b188d4a761e185011f754a6e2f68233012e079413144658af617b411985e10bca01ec31892712536311c3189271046615ec2f685e50bc21224931809704c6166c25b8464988f08cc2bd85ed0bca17842448c47086d459e1b69166a537498c0a6878b069e4b4c7ff5293828a) (ReplayFast.packedGroup 6 0x17b4784823a85e7060c07a800b0a96152428a854d0286338c1ac81a885db040c0808b610b0218b2155c46f08f233dc7f68cf2830b0bcc081810100622d84106818519e616e42e0862c830b2d840818101006208341558cfd01fe338410985bd181251dc176818519f6120467b821528850bb65b082ab181233f423c805b00de0bb22decc090056009400580d501ae2d840818101006208341558cfd08f2016c07f8ce100de084c13882eda8fa417a138c17919c5084e13385bd19fa00c413882130b5e0832109c271042633ac13682ec8b7b520c13845b7881a3022155c5b70b7909c6673827119d209dc67782ab068e428413c8cfd00161ad467d946f099a152a35acce704e233a413c8cfd0bb633d413b8cef05560d1c6708337016a03d40198517182e1ad438184250746129c67942ab99ce09ac675800b0056099c850827719de009406a827119d200c480982ab239142860128ce721be33dc1388ce904d633ac13b8cef04f233f4053826701ea002c5b0848f19f652341c1837f05c20b1c6718385071e17642a9930d05fe428466f548d84f233f42448cf5091a33cc1d1848f19f609c4674827719de02d407a8337068e338428b8c170d6a1c0c21250df84f233f4005848321bd48ce0bf8ce29ff305fc7fc519788de11e423a8cf719e633d403d8716a1230a0c848514f81c2019238fc275044d002e604800b229e33dc9198cf301a2104ca40400ba29e33dc005846919ea48cc033d00119e5002e604914f19ee524c6d88ce700ce01bc000800b19c206340c78cdf19de1c7c8cb406799c6453c67b9493291a36c467381772922019c67d827704d6154c034867d0d7a0e240d4549381ca3022a46c59f246633cc0688400a8c7019400383f8a46736c4673923319be064c6778277229e33dc67180e91812103423586690b4233f406880cf28d948ce8a78cf708d636c4673817719c603a42788cfb032e06446778ce1246609dc172806f0b5145fe23b946319e5453e6048db119ce01640bb914f19de063c0cb8ce319c233ec070806f22fe33cca318ced043e451c6758cf104d600fc82f546388f611cca31517fa29e33bc0cb8cfb032613c466f514fa8ea338c070817701a202f41c3917f229e06a28bfd17f19be338c070818d19c201bc0ca8cfb1b62339c13b805902ee1adc35e870b26e611dc2cf948d19e52e2e3048b8aa2ff36c467382e504ee338c0708da322fe339410d8ceaa92336c46738177032a065c66f948fa60e33baa46c4731f7233d2a45c0e31811522689e8cf285db0bb467754878caa33eaa42c3af09c5519e23c847528cd51de0719476a90709bca3b4213842633b2a40d13d19e151fe0c98128a8fb00f4107547b88d251e61d08420a8ef0854675547599d651ce10f8ceca6170404985547199ea3ee46795113871e2082773c269047e3b9c8898224a8b713c4a2d4ff988da3fe2a37c197247b176c91e420f99da083c672546d8b3e1812a35c17d04da1c2aa34c07104e61a3a8ccd199025633b286fc26b04e233ac86f8ce8a8a7120ca29546799e6400467a546588d611a42378cf328c733d467e94618b5a3ee28ccc11d023e4662a2fd1851fd951761d68feca8b704a466f545981ca0192179c2f319d90bb61768cec802b016434a90410e060054212531b80e24c6aa2bcce928ab487c670518ba31633eaa29c55f0a915146a258c08a89f168423c86f70d960fe4a26c0150031512e0758279081a1e6aa24c23f0e1d511e13580590d261bbc2ff5445800200343be544399d609bc075840d0f363a5e6738db1842e33b26d6c1931b43049c6768d87825630242078cf89a1f338c0bc922119c116ae00c8cf28b4f16ac2d34cc9811605d262fcc5f199210347dd4c5f880a102466b4a4f8aa63a5a526cd0f1b0d292e6d08dad047e36c2504cc5f155d27ee4fd8a0906c629324fdc35b06b227ea4feca4f06b60d644fe4a07940e0d8c525544181c20682430ca971256043c4db484b90d6212c08788609bbb51046ee843f19ed5106220843b19e950fe07b85a8a3f70134318863323f51c1e21d93a70e0e1c0421053a788764e9a893c0e5082e449c25453eb809a4faa448c351031e0d2a447c88f112150f61e2921aa87707340664d2d8b0234b24fcc35906b627e22a3c54726720352a1cc10502a927d61ad89f4a86f007ca1ac03507c9466609a9199025d36462f794348d571aac6c8543587ae4d7a621c5f1188550ce03a807921e94ce606380c300f601dc99c54318bda342a12ed1ed04b94a9e03d8079254d49ee8b185e2a2d311c493d4d8d80f201dc8b44d159a2a363271bc0c7018a01ec03c8e36a85f058c0d15351818e4d428f6c07900ee47b2a16c03500660b32a15c3d716fa475aa14c03309964ed629693b50a4d509e128828106a2063c06a5425a84a08bc78e5425806e054c7845423884e14f429354218af600cc11982cb0d3a454c1a8848902a610daa0fc07900f6454a627c5f107ba313aa0ec233019a098c076809a8aff15fc0ef91d6a8370adc08482d2a83314f42b6541782fe42baa0ac6310c36186431785cd042a170aa09c489226542ae47d849d11b91c468558710a82310345d5484d90f22254087884ca81f18c4317820b0b99503607280e317a906d60d781b505a1502e30982d0a81305346da5407889e03bc23e84b2a80b))))) (q (q (q (ReplayFast.packedGroup 6 0x93c11e8385207a33aa176c3f300d23022142c2ab19f60a142de8cfd05da123ca3685c08baf0034679801519be09fc673805704260b942de8cfd05da1a3c33d86cb0b820fcc138c27118111706109827f20ca339a2dec28504fe339c0068cf30426168483285b9855633ec0a18ce1004a00ac005807319ea121c291919101a90a161558cfb0286338400580d3050a01cc67a83fd8a46152a142c27f19ce005466f805704261a3c365828519fa0a2481f8ce8850b003467982130b4207fa13fc2ab19f60ff41428ce900e2084c13f8ceb2916005466f8057051633bc0c386950e0616d4069800b0a9516d60a18ce1001a33cc28a8523108a33d21fecc09001a33cc00a8cdf07fa0aac67d82f3042603d401885b9030616d22dcc00d19e610341558cfb02863384019800b00e6000467a8065090e148c21b86810a8610e4375854d094516d602b85a90d2a42e417086fd000e08342cf871287fb0aac67d82f3028633840068cf3002a337c02b82130066002c67b848119c605ec60484eb19f2157c2a185150a4633d403983a30d1a42e4380803f007a107c6788ce5087230a2179c0250056002c06b949301aa120467b42ed80e201cc67485db19e90aae00a8cdf001a13c4679414385da050c67e8db119ce005466f818100de0034679821301ea0094015800b05060bcc15580d501e233dc2358ced09e216a467d82e105ca444c67742ab828633f400a8cdf001a33cc24782aa85db33ac1768cef028633f400a8cdf001a33cc012802b001613c42758cfb19f23ffca2980f285db36c4673801519be30246d18ce2828736c4673801519be06040068cf30426168423c82ed028633aca4583fd05ca16d4677414385da034c0068cf31b62339c00a8cdf030203d4005827d050233a4677833905ca13c4275883107fa33ec67c86c929261abc67b86a902850bb6176800d19e611e46d88ce7002a337c0c0806f00ae084c3499045003230242d5c00520bd0ff60068cf308f2005466f8181042601bc6d88ce70b424192176c00d19e6005466f80250056002c06b949301aa33dc24082ab89e233ea006c3fd001a16cc673400d802a337c0c1801519be0aac1728cef04260ff42cf85ab0b6a0b840058ced001a33ac1c78380801b00cc2538213291616ac1fe859f263633a400a8cdf05560b9467782e119fa0bb4a23800d00de0e14a2a42ed99fa00cc30382ec801b522ca23829f001a4b0c36f45b585020a1c6758ce929164c6a2d5c03308ce0fea277c01519be0094015800b22ca03c467790d905ca339a1fec03307fd0aae01983ff22be122c67d801519be119c0c4847f19ee524c109848519ea01cc02b8693208a167c2d981ff19cd09c6032800503f5083e66f818382f6338a00ac033030633f410785b9002a060c67e828319d60a3467380ff19c20a3c677828919d20ce40d9948b042633b460482711b0e01a433b9087045509c600a818319fa0a346738271051233a481f82e10016049a138c015030633f41468ce701fe33841478cef051233a419c81b304261a42107c015030633f41468ce7051233a41478cef01fe33842cf86b2830700540c18ceb04fa09fc6748ce7041e1b24138859f20ed09c610786c9002a060c675827f19ce09f467481b30b56005406980330805083e07f8ce1002a060c675828119de09f4674833904fe339c0d982130b81060e0c18ce701fe338400a828b19de0a146748339041e0e1c671420fa9161b54107418380660aaca45818300b203fc670806f04261a3c00a80d30066002c1fd8cf30b42513c83282e11b41060e07f810384e2338200ac103020200cc5b08183002a0ff467942ed9fda33da0c2ccf50b3e3ee200ac2ed19fa00ac012800b0306035406b801519de061467380ff19c2084c2d0847909dd0bb60c1860516c2002c07f81010206005467782ed19ea167c2da85bd19e50bb62eb85db05da18b22dec02b004a002c0c180d501ae0054677818519ce03fc670821308e213be138806f20ca46bc1708dac85db0bfc277418383063024071947483070054677818319da0bbc687418388ce0614673805901fe338403782130d261a3c34a90450dee1c0c0c18cfd05da121423e8cf319ee1684a26871318110bb607f8ce100de084c233818519ce016434a8703030633d467e846700de084c02c86950e061a3c37b86930dde1fec176851719f6122c2408cf319ee16841d185ff07f2126c21042ed88ce00cc00e842508460e8421c83e319e1060e233848d091e12246798cfb279a33d200ac18519ce016407f8ce100de084c0c182ed05e60054233848d091e122434a8cf319f633d438193cc802b0bb417980ff19c2060c0c28ce700de040c080821300162d842de859f0b6a33cc3598ce9247a176c67d8cf508ee145c00a46b3842606cc19c90770d231b242e0d079045516f630282ec8b734aa467942f3804a00ac00580d7292603542418cf685db0094015800b19fa0bb406b949301aa33dc240948685db33f4176948705e600cc8ab8cf319da061467385a100b203fc670806f0426060c347867b0dee16e49d98d8728c630222dcc18519ce168407f8ce100de084c0c1873c85e711e423a947085db33f40c28ce700b203fc01982ed0c420aac67e8ce103060d4c03782130066007401280310d221acc35e865519f60bcc243933f0bce) (ReplayFast.packedGroup 6 0x17922a2d28507a213be01b858904720e3e217917283db07b416e42f3813203bc25c42e581de0262146c09307b2118a115c5f325a5084e31486210605083e07382f283f3223c1ad8363114506ce17287ff0d4e367a0c2c283055d04ee074917c8207013499640678c0a12242f2401580ea024c9a4400d8852002e2f591a48007000c74b4005a4a6332490e400399da000c135821f19d5000e001800b000a03cc0068cf5002a019a006c10319be11d4239800c8017061400180b30206337c00280d7017e302400580f1232e33dc67e846d027633ec6738ced2226523a0c2c00305c2061467394650206337c0028c0919ee03c4671871519d5061600a8cf30276432467b413b802a33cc236846f19f633f42df9154802b040c66f846b08f211dc67b800d99fa005467d40039d2e04ec0818cdf000a035c05f8c09001a002c0d98ce5035e083c33b867d210e416c35e81fb05c206146758ee719d2000c1c28ce302f65104830815f00de0a32001cc09001606cc67281af000a035c05f813b041e19dc82d81fb05c2421c0c28ceb1dce33a40fe810319be000c90f81f903023382107c1b319ca302401e800501ae018a0d9c21d19d9000e0818cdf000a035c604807100de02b46748ce11a42000a0c2c13b0206337c00280d71812338c0bd800319da0b841c7818500e201bca2b41858206337c0028ce302f603c467b80d70182302402a870b20be19dc01f806919e21034a44413b82763a5a0a1c11b209e42f209dc10319be33bc0c3800501ae4c1c6044103801a002c1094005820633cc0a18005091648cc67d40058286083c09d8cf70b72040c67994751b62339c1358c09001a002c09482e1030a19dc82d81fb03fe00142cf8fb90a8a33d42778cf0830b04ec67b810319e630249ba9480828704ec67b85b9020633cca3a8db119ce09ac604948b028633c401f84130dca511403981848287040c67983a5020633cc1fd813b19ee16e40818cf328ea36c4673948b091a121467e8cf50c0e01cc1ff859f288d04ee0818cf30bae16f467a810319e611fc00580610b56170491d8ce91b62339c0d985b928ea09ac00690770d9241e4380822b066e12cc21c84230a2a04ec0a145ab8b7a33d403985ab020633cc2ebc59f1a4d16ae2dc94751b62339c1358c09291601542d590408b8333bc0be8ce28b7b040c03345b9a8ce33f40818cf304e316b49264103801a002c0818213824646640944103820633dc138821319f909c660494751b62339c66f810319ee09aca45800b0f36103c278918b19f1040e1f594751b62339c1358c092916002ca258271081a11ac67e86690b3e040c67480790512035402e8cdf0b721c742de45b9830e175c67741039b62339c604947504d611aca45840d0cd2167ca258cfd07d609c42dc8cef051e17042eb8cdf22f601dc08145d78312456467d45c19b62339c038846b18121034a3a826b291616f602a85bc8b7336c467381b300e211ac604840d28ea09aca4580550b7216f638585bc8b73302420694751b62339c135948b0b7207ec82d85bd8cee01a22dcc18719be0b8468745b7896643e425b45b5889612ca2a1c40d28b113be24884131bba0e84a2c84a78cee1bfc21042f384de1a3a14fc46b080a4482138ccf319ce09ac02d949308ce0034005945119fa12242478cf519f601cc2db92330d261c2c822867728b60b84138428583860be4106427f8af61672109c4910bea120ca398ceb291633b46718c0900aa085c673826b043a33941428cf9042609fc03486770cfe421c3719223171633a467785db22b233d405a8cfa850b3024672803d04d6338ca458483001a002c324829f094e33cc17980650cee421c142922319be33a483085db00e633d2253c5ad0a8a129c2e683b10bd21672179c3f3035e09aca4582ed83fa0aae82d867721790a7e006917f19f600548c08cde84ff16b4679859f181251cc675848319da085c673826b19c6522c2fa8491042601a439186770cfe45fc82d86e304fe33ec0ff8385070e0b844108cee851b494c67042858256048a13fc609053d093e0be80a8842710542078cf119e616b42a24201874a129a0c1c5ed04c9050e1be8ce0816b05fc92e40a9870e06a2012c0f1212100566718c09015202cc05a801500be00946738ceb19da050c677911305c2000a0a1c0a90166017c9838ce6802b050c00580150506418a0a1c00d005a006c017807b19ea11c467985ad2555009605480b30016017c67387151b46005c1708cef00d2208433e83850d7a06a42a68024802b338c6048ceb002a119c0a18ce70b5e18120a1c0a9016602d400587151b460b846778821070a00942a681a922b21af42cf9372804b119c2a44015851a0a3c6738da319dd0036005802b004a00cc00a8cdf001a33cc0a18ce10306119c23c847708e211ac67e8cfb19ea33dc291843705c6338c8a2828d05060a3c6738ceb19de368c604418384fe339c1558cfb001a33cc00a8cdf001613ac67c81832926522c1798cf719d6034c2af84ef050609f42a18cfd19d2168410093090b69060e00a8cdf030609fc673800d19e6175c677821305020a1c1478ceb19d233f403881b31e6d084e2dc801519be0a1417085d719de0034679805704261a3c33d82ed04fe339c0a18ce1002a337c02b821300624c6c8208ce9035e0d1c90e921f19ca)) (q (ReplayFast.packedGroup 6 0x477c53082c107ce4ba487f43e7865a1ecc402862b225a4f344b285070a0a0f9c5988af713362b744a78e2b1cd90f9e402862b225a0cb43d993cd12ca1414283902507ce258c51b8a1d123635a450b43e787ce259428391df100a18ac8968505039a406483a903515e140664b285070a0a0f9c81a8ad69ad31264a1e4d2f865a40ba530c323204a09724b2c805124318ac2704737842234ba1f3c323204a40641f387370f6f35a4282928e8e6f201431584e306461ecc8ef804f0e6e0c8c80c902507ce2014160904f24c2248401b80170f6d24861dc88050c560c8c80c912d07aa29849e6896514ae126490d89208f6f1edc01b5261a4c2477a9e6c323204a16fa39bc32320322014312873714e9413e15f88049b3b18e48274d2b9a5605940b18d9c9a57000c0b08d2aa77b14e449e40b788de02da9c7c64d07353b960378ee4a71b1c04675511b8aa6446a061c0c323da0dfa9b9cfe109c541c61e4844894a30d8c5284fa9873e383a274cfa909e213a47d34fa99f5213ac7d84e0f80b611e48384e079c1e0e1c7035363899a132c01b535588de181c2545353a1e636829a5c5ab09121a72936c57b24d94d0659b84fb163141a629b8b2e8dc70fcc68a467f8cfe1b8c8345321a1be4d4c978531d8bda162411885e0a1eb08cc87a475780f21d5a868c06f21a1446e23480e9016a446a98dc18f068a50e282fc0e300aa09bc23c905e95cb2aec57283c715e53ab605e80d1096d21a643a88731d5a21a2987cc4b133d4c362c384350bcd4c2642e810f11154c1e1bd8ef31f6d4c0e06384330a5614b47ff86270bcd4bf63318394819350e48c580c908564c12978c03b01c2018a977c07104d21a3a7ccc0f1096d001e7cc8edf1f223e0c0038f00a5b7193c2b7430f861e4092969c62b098e132487f82dca5873ae424885690a624b52954c6a309c1386627384e91c314a5e230805308b949b60f285fea4d708c42c49354a4bb10bc0055259a7ae189c8eb4d2989fe34a2835c2310b12072a363cc1920d61b1a91ec01b27a548ce2448436a46304e484a4d259a4a1dda90fc22327c943ce30191a48e431b541458720922b013c8794913922a244a370c1d903c600da14dc0e705361b840d4491586b20d8c48a521d91d2217c087888ca4170f1c61f427384ee09cc77751af91f222fc0cf885ca33705849905199833e4c828cbc10128fd462e082815a89e7130429c84f28ba304742e84cc782f2331a643c4fd190d46160bc938ea303065ca29442b885650a2860c071218145fe23892f0a2fb10eca3d507f8c3641fa1dfc0f1077d45a63319362a2bf198c2b5512181e20612889c3270f6543e606c93bca1bf05849c64023805e008a686c06d1a1905760c6815ca1b303bc9fb50c9890e4d02850c2c7261935a62828d688047006c0114e49858a3922848c3a529092b2e29b8aca9f6740048a384608ea7177c2f2848d0ea5331e06d942e998709049e846fd80ae061c34946d1809a0e9c22883e2800f1684959905b0cee1b44003854319651b462d092b30da21bf43898cb28b6b11f42da4c5f8722194a390c6230e411aa63548c5f081e102c2038cc68d531aa4661841508223332661cfb3082e330a354c6a91f6942269778f80a0ff18843148b6085b3198416c4fc78aae3f1c28c507b9a720d0283bc2950bf2182a652c2911949413e283907ea097127c677503d9ff6120405e8548a06b0d8c84d4f378a061382791d29709c13b9e331920b0d693a5e1828c95069937e618a86b49bbb082c6814db186b234226d6c63125b51c3e2f991ba85cf0b9c3878fdc9b4715cc2d146a98d523f0a6afc5f1054e357a367d43503e519ae036805501b24c0a1dfc483096d07560d78059048a010c03686c9077e1a14339866b0d9e506c0ea4da18bca177c6c3c2890c09291e331927491c3291c81a88e09a7301c48444d21a85a4612687c239039533f62fb85a486733bbc19c8ef699f70884145820c85b30c9416c86250c9533e62b9926a8ab305842ac427f8bd209fa67bc3b924f933d62b88d930bc133c61c7862727510bae175864d19f233c467a8171032e0a3c8c8814d07060c5481742eb851e065c0b8848f05d633da55ecabd158e0f1457342eb99f233c40b88cf5091e0dac35185b90cc6456431d919b0c5a0bac8174cf99a0217248ac4cf78a9605341c14cf5851e065c0b8848f06fe05342a54cf382f6068a678d26d1ffd33be27f907a85e715ec1c785ef04fe4a14025825305e533b6030930e99d711d4a3c4c7780fa090479140458072010c0228c7699d346141fd4ce790b62394087888899cb01348ad4ce386464cba670c47d086d337e758904b2269333e07c9230999301cc8b44c2980aa09ac82f4c17846650842328d38981317b43f94b8ba38e07bc2ff4313862640925b0d18507fd228e2f2826309124a92447c53f263921162f592fc9063186487c4821806a08ec14481b68fff16241c7477d8bda08cc131473d8be60992391c9a1133212744c1471d8c9e0e52377c53716391b9629b8b1e8dbf0b0c9a546d58c4618ac18246b58cc60e5a359c18b272d1aa662f8413199d1a9e2c0857b0b991a5633094031bf11a462f984b28cd30b048f245bd858616f22ffc5f10b39175e2fa93868b8300f43be45bfa4b204b22ded1cd24ae4b3478845b9832e15222d5c5ed0466) (q (ReplayFast.packedGroup 6 0x4b32a68c1510a591bbe29c86eea99f0b7c0f393a2a96352c412f54cd865a16faa65d1910ad952be0c88548a5b752bc96d4af587862bd2a64c0c1055d531e0258174a98b1324a5f54c386d60e4aa60d3630a4d52fe0f581dd006d52f67f09364a9771fe41cb856b22ca15ba815c5f1205552e6247856ca96f047c1bb8300a96b0c5c1b9811f060152ce42d819f11ed52c66d48260a38f0f748e354afa21605d2a56c01d013907260e485e2a95714142b754a1a9420c1aa54cfe10c5943de05e90f6a94f18cc262862ca94b18cc7f092f6a9470dd41bb80d4a9430aec17782daa93f1384a4ecfe107b21392a4dc549032214b2a31c2c328c60d32672c45d19ca1182710c4c51c415266013824ca92f065c06a4c9785860dac64b8db4a51b0dac1cb516d898214e494642c7858e45b2a4ac3a31c1d14f629e84330a4d38863198e2122512b061b583151b652ade7c88ac1156d524e1968512a9230cb43fc548f865a1edaa39cd830e794e161b18c70959714e456552d3a4de4b4a678d26f19e1487e86d856aa2a3025c0b842b98572285c52e9151159e41c61b1865b0a6241c489c515199462972838c1370d1533c696984e08b830a9c110433b86421eca15cc33b15ba2b8450b8a5d138e0ae42e0938527ce17d42fb82d510162b7c90f94728b83285c1b18ac90b8213e46788acf212a202c09b822315ba2b2432d85310cb214a429585f50976189c78b85e1085e193c8384cf186c60ae425f86170cb615c429885350cb22b5c40585f5044615ac32785e08b832b745648cf10b822b3a678c36305722b2425f92ed0c2e4f4440585eb044633d219dc33b15922b745708a1714ba425440581370446291449a93e70bea17dc56f858119e2179c9f29151157e10746d5897e948b434c84a45c186c6425440581370446196c29885290c4e35b41c78abe86770cec50b8a5d06c6291219dc5c115922b7450b8a5d159e0ae41b184bf0cb6185c29a85710cb20cec56b85f50446198c2f085eb20e13b9e9378d979dce457a2e0c5c113ea291649a8a1714ba365c5674a018c02180c06a45c18b820c9c0b7815d025917064fa837b24b6143c2e049f593ea291450045c18b823db2a46c03d0e9517062e6821f042e08742cf8f4f1e163304771826b035e038c2e04a4593ea0d8c5225457a8ae4692a45cdcf12f552266e7897ea90f0a8415480d4a90b013490b536f828a4dbaa41d1010bcd5206a409483087a10ec6a354839eea11046a554819a9a3e2421f8f76a8fb0f8ca3dc04d02e9329665292f8a8e751cc4e35477a66605baa3ad42d19d151ce0e8897ea89b063ca26856d08b205c2a38c18f02dd519ea338850a1db0ab48764d6981da027a00bc0171ad14dce00b93728eaf005c3ab5363802e4d8a969c01725a51b8600b86e0a607005c98145d1802e1742983c017260d1d4e00b87529dcf005c77352e1802e4b825c5c0171715005600b8014a0cf005c8334103802e040a9cac0172729009600b8024a84f005ca135425802e509297bc01725ed471e00b91c68a8f005c2a350ed802e43b278ec0171e394dbe00b936ea6e3005c9b853a3802e4e8a9a4c01726914d3600b934ca65b005c9965167802e459a96bc01725ad4c1600b9304a28b005c8a252fb802e4bea87fc01721fd3bce00b8ef29e13005c78450dd802e437291dc01724753ffe00b8ffea2cb005c8b25063802e418a06ac01701a900de00b80369fc3005c7f05071957e4f4426a84f902ea15bc03e849120e151b60e8883f0b92232aa33c10f10f951961e488c2a8c74ccc182544795c22afc9e8944715ad516e5708a8928b3490c4bf5457a002170aa2ac10f2051514e74089b0a8a31724569544fa32614aaa26d3bb0ad9512e2b88844a88f12747dd4fc7a5da0ee47e3544584461782a21d0d321253f062f9809704c52b067e08ac0867b0d4c19e544181de12caa1ec62f0b9913be1e883d909dd38b61198e2d0b5550d61ee84e28a8b005c2a283d9250950be6a984e2a85302846a9804b04fd500e99b93f781da0aba9f9d3f3068e4ea29f9c5eb085e0e3c2f1858122b14f3e8e787990c4e4f3a9e9c48f0a914f3e217838f279e14aa9e8cac922a22b724a4c01726c6252401b44ef802e0f8c9d4815309dd4f363169101802e44029c2d3f31591469e00b91a6a617022c87a45d78446175a974c5ed0ca5473600b8797239a08bc9b14d0187a2137a0a1c0e3028501769858122802f340400b832f00b94a3e90b8174a4c30e7c1e5502b83de09927eec5eb148d248649082da8ff3198c1cd47f198c232d42a98cb08fdb14dc7cb41ab8bda17820d2c92105b902960d580a503491e5628a84368f07145409f474f85ba18ac271405f8be246ea00bc01700be1fc42e487f880bf3f7402f80171a021fb41948795107e07443c189310e9d3f762e58d009c3b0d549a28fdc9a5b17d474344e989d2387239ec0970e791fde0bf81a28f9b4e1470b473989c618ac16d40618a0a137a02fc05f1a01017602e812d0e71017e3e6806100ba017c00b830106a6172c2e487ed0fe220fc0e6902b04411ea62b983c70b1d01863d487cd002e1fdc993806100be17d42fb8d2d0fe1413e31b864aa033211431391ce9cdb13a470d4d698c564d8c530c23906a1259611991d5069e18a41618197219a1a72402c62d069249921f3c32d100a) (ReplayFast.packedGroup 6 0x8ec0334feb886a4ed27eec663090e15b27b1c4850bcd3d7e2a095109eb7161c77590050c093cf621691729dd3161c2f34cd79fd614a263dc86310ca21bc9c2886c98df17ac0334af595ea2c42401c42d22a5117e03a807b0172031c22f46dd8bd63c6488043e7929e2c9c53c923114790c962d98220864723fc1e388e686433eb42098fa085b315ec2f4875284bb0974401840908263e9212ecf9f197210347ce4207840e097416c83250cc20c8c19083e70a1a1fe435a830d265e42d40b74583832e51321f3d26f28de1ce2190c20705b21984192927529c64a3c77442d984ba081c31a832105b249bc33187f90646143c39c817529c63fc4a37921685b3142c1f3851084bb0974a8a82d8857749bca37425d8b060c8466b8f3d040e3d5c1908ee729fa160ca7185cd05764d9c12e94fb299e43bc36e81e107560ea401980350c6a06dca8c85a7057a208236ec5eb1eae49d436e821507221f3445046dda00e0ae47738f57070a0b3c1c982210e7a40dc3958c7b18de1b74483849f11f53cf610383210b06329c66bc59b05bd329e67883de98df329c7af840d1eb51b7666b86dd1e79160e2c18a4783d209fa2c1c3210b9a160c32782bb04ba533c7b18a47085a1172523c5831ec60c8427286631e2e31bc5234f638b9a0c8410382bb04ba533c33184af1d5a193c21681b708c6023450045838b0618d488c4583840e53742c14a47895e511a2c1c4af0b9a0c8415d90390b9a0c8412e94cf0b0600d480382b90d5240042d685b304420a9c99a85e691b72b8455f849d15ad081e190820683fb4acc0fe826b1ec5230e46688c3093a231a401ccbb080a32fa362c59512011a9e6da836b26660c02103c20705bd0cee2d78220840f1b141039521067607a4a8d825d29f50cee35383e70a223f743318a4725c60b7c186833b265e200c91e92bf03b6086c9ca839521024e4246ac8db11f2126c46a420785be548436281e92a36097410384df0d8a0f9c10d87f90a215486a8a82deaa2f4004a8b551fa00249343fd550faa1e31fa15dc20b0575547629c88f2aa37173410882ba889b349c22683b6a9fb53f446748db8932127c46d504f8cc2413aa88d3231f2d53be03d842d234d4e468b390131eba1792362c3210d8a0b7a8efc1e90b991b160f486c52a223ba42e646c586421b1416f4c5b8bda316a362d1df0b92171c19081e703b607849c886c5119d4e462c083df07ca0e9c2f5917321e64cbc11d46c58d8a07840ed91df0b92143ca8883210d5240042c085ad234a179c9c8871c8d8b07848ef85c70b92496c28783210922546c7ee92e307be12cc23f94ef15ba24d4564897f0d8a2afaa8dc30d2a220c841c9932f206d5446190821b05bd542646688cb0bee54428efd50923bd54661ef932d22e5520e259848320ce031ca415517a49a179aa84c21b2a12545610d8ee8aa272b2c32d529d9fa22bec58c929d166d544645293e71125543e77d840d1dfd019e03385e0aa1b40042d687faaa170a2411d55079dd63fdc033858720093bae2f085e300f64402774c3252a0131ee63d8eeb081a3ba2191c3232a0e0e5a637cf1718dd53cea798ea499d33b3469a82431ddd16c62d88ce8a06f42047569037096d542619187f90a1604d2a50c47f1f310aee15d863b06060aec31d94a0aa0f0b6c17b812caa0b00ec01c8002aa0703840d44cfb99f60e52a80c661073553fe240856aa5ff14e459352e38cc640ba844d08925c64bfc658546f87a251baa7ec4ff11f553ee10384e083ab06bc0ea93fca9f312bc35454f78a6e3e12a77d4ef1ef153d624c8afa8dcb14e437252e3a5c61014655508181a64202a79c4131d3d4b7e96f8f92a9e3126c1e1921aa9df32cc2048f8299230f1c26a86110b1d31b66488c6ca33730f48cd900aa93b0ee422452e18a0a47927a5c1cd28551ee6a1583d70afe07c49b941ef83de17cc16e87b90c523d2a3dcc1ef0f720b74970862918a547962f78d9107ae4f5c789949c83db1ee40f781ed23ca4d0c1ee9304a51705d404891e126ca1414945546fa8de0b6aa76c223101553ae47b849d11b1320e64188b4a5f34be4996822a994b329439e5309a612239a577c49f15dd53a604580d4a9c303a471d52d3a5a6138a93bc25f17173f6c11045ffa2aa15b20f6d277171617fc31481ec9a3b216468e88baa9570ffc1d784dea8df18aca7051cda50247329aac0eb26a9330e06c8cc2834f03a40d353e18cc652aa8cbc66127c10bde17b9196a25b131c89648a39146178234ac3190d291c1e23487068cdf01643374cc980b63322614c0e3185151ae247946e972303845c8542780ea509a63bc29118ed5076073946a827705fc09d45458e8215129c9c5ed28391e6e13c879a834f05fc0d34ef59dea4e4a3c5c5ed0f152e2e3dc8b8aa84b3bd4a124f1d9dea3c72a73c3bd0aea163a1f3c32123b60f9a9b3d3670249380e4488e028197032c0fe48d1878e0f144684a5f878e0f1452f54e5a28a15b2061c0c50185538e0f382dea1ff43fc16f54e19a0a4c12a6fc2972145469e19393a2840f0c8431584c9098e469a0e5c20703953ede0a68fb6a9bb0c84773521584ae4852a6dc12509921382117c327265d072e11781caa9b30a9ca48489b91360d6c45d50cd831e4332a6bc145046e0352a6ac5172641534e0c6812ca9a30544a68852b0c56)))) (q (q (ReplayFast.packedGroup 6 0x14404994408193478c064850f0d5216b4800800b06f64af40f383211f3e105c65c41a5840e028410e91e306521ecc0d282170e9e0f9c26e91e30c6a1ce431282dc8e7316042e185810b5a400489e94570bce034c39c47b381420ca4193850f0349176604a8036891b02041e28eb2834b028410e821f040e0ca419381a5091916fe6608f0b1e9e3b8c6e48e1b1f5639a47d380e3007a09ac07b8181199112362df91e3257a12322dfd1e305ba0ae495e837b0bd6347c3d98265012a4c142ec81b70b5a16fa2ecd0d919da17623d9d2bd10ee241c92188c08e7317b4932472da38a4142371c8c528ca232215fc589057d17fe87b944e8b7f17fc2df90388bff3e7465c840f1f4104ce099871a8bb3496c8f645bf882a101c65d448d87be0ae41bd81e70a1e496c7d043b18e5a138a16fc91313ea1b8c4fe42bfa202176403c8eea845f04a409641dba5024d8c29440a1a65e0282061d1551a4e15b2050c2db0142030c3148e37299e008415f862b03b60b7c0f081e9045e401c21a83b11e6e40dc1ef8a18876f1c0435c43b18186477c16f42c18bee241215dc64f0ad908be0f082c102ea401c0b7809d017a0df2061d32f01850326064945a81870b6c05085bf045e00842e485c705820afc3148625040e0ec415d83a50b6616b439c850f28ae06dc77483b70bda492405f80c30bfd0ede15f86290c4a515c77485ed266a0c921d8c5c90b8e18a4312820701421ecc16f87370bea0b04010802f057218ac803816f02ea47e404e81f9211202f41d3837d0a4e14c432e432b829a132c21a852c84bb034c68341dba65e0284117825d03b606da12ec1db04ba0aec1d2873906560ec401a85df0bda40da195c3a5040e0dec2e485c7095e3c5c28582b9257a4a747d6425d804200cc017803503b602842c3825d0bbe3ba42f6823b017e033c069809d19b615244a4425d874e291c19584af0b921ce421a820706f6214c12e9512865702841d38a470b9a0e9c39c85c70a1624820edc0a103b608be93794ce83b7076c117848d0b921002117c1db074a1ce41d782bb040e0dec95e822f06550eae2d685cc857701ec1d694ce83b70edc0ed80a1109e172c65394e305760f9401a8033075639ac0f092f9077e1cf2653c5eb26be467ca6785871043208479e484f840e076c31a866522310ede0ed807b085a533a117c5270a5a123ca5741db909e172c11780a103b6538c16d862b0c5242141ef83b724de4dc20edc7b3109e172452f80a103b62a2e933817483b712bc10385f503b61aa44fa865894bf02fc06086048bb344042ec85cf018a3d6a50cc62b0c522862490c4af194e248250cc3b71c6e533a427c0a10b7e081c050851119e23c6c257884f040e0dec95e91ec845f286411780a1222601eca6780210912172430280bf1e192866117813500f6533c1d387390a15248635482b8845f01eca67822f074e1ce410388e129f2213e1bd884e845f01eca6783a703b71ce428640a183b608bc05041db8f66076a1f3d2bd1b250cae2858f170a824c8c7d841e79b96374458941db8142079c195892129c653bc68f82df234e076c2c38e6a8657476c05081e706560f9c10389fb0cb614c44154a038cbe15aa1f3c0a129c60cac16f81db07ce20ec7f591a68657297c05081e71406197c32586250655280e50c85cc9243141449049f794060d641ad89f69433297c49085c914320ae252fc0a103ce142415c850514330b7c0e68dcb0b29214e52f89f483cf02840f38fd105bd079e50c8d250b962a2c1ef8207216a0b7c0f393a3018e0fec99c85c910a542d66928a190b962a2c1ef8207006a161c16f85c9206e214c21a84cb076d214e0e684af06f6214c12e8acb14224b1c5414a19951634942e5820713ea27ec2e48a189fd700cc21a93632769349610392bd05be07a415c8a8b06f602847e883df095e349494e8fad1f3e372c6b94fd183ce076ca7785eb1cd6161c78c93a29cd717ac8b9950b0bbd37461e183c715ed372e1e283c715d13496545850a91b73f4446d4a8b840e0dec05082df05b618ac1609085257a349487f912d216a37448c593230a8239ac6e58d5902ca34244a248538cb616442b986ee8e5b189c71b8fe0889b14dc59a40a1a65e0282064ca8906b6285a050c20706f61cb406480a105b6189422686c58cbe192a2ffc2b906f6496c91e444d840e1b14064837b24b648c2064c7b3040e13e4362837b01420b7c16d81cd03b607a40f382c1006e4a3c2e481f92a12214c22680c9077235742ca845b1a222162226c1f90cbe18a431584f906f6214c6ae844d0bfd214e3158dd11fd6462c5458d111922214a545c859115645b44764a5f93f628664fe85730b1e308c1e38a5f14320d54545528f8a1e1b163628920a3db3eb4660840d1f4d1b16050850305be1ce40e681e907721b122ffc5ff2111030e9dd84b301a608eca4140a1840e02848f680c30e5b01d403b81f91a221cb291ec1f9064148c695e8f6ca42f034ca6440a18f660282190c3211981028616f81e701420b6c803c2bd260a208480340a185be079c10380a12745213e4fa8f6c8143028401982db265e18ac7f5884ea1df53cc63050b580663faa63dc0cf017a0aba427c1f906f6056c63d8d11109e214442e88d51fbd4206a5988bca07333042048fa6a06f10049959516a00f18a479e9304a00b) (ReplayFast.packedGroup 6 0x16442b988d68d2b0b0c1b586949c6b347c71a8155003a1d3a6f0c541095e16fc8288ec91cee37848868cd8a5b34b6468f529da31e05bc10a9333060e1b7c94e947b23d54be61dc92f8a72707a48e2526b858a49aa9b0d36109c54e462a09323095e236ca7e85111f9d4df69588f14a6e3198ca0c90eca5b3189c9bd933319ad4a362f580c1085212ac94b42dd8cc61fe481792d9251a0a9410a84ef26ba0b729b3c5eb26ce4c1a2a2cf5b0cc64a347d88544a6df189c410935ca5b30dcc1cb529da812252496c8549091e47ac069929d07c5151633187f90d6a40bc15283730a8a13ba9b3d3a902960afa9aec6390c5e4ce6313862b27b936869998da11c694cbe4638e7311992b9625783df0a162b92996c2c323710b9602582e4a65714048064fb3a0023ecc231530f83a20a5c4d84ae583ce3c5c46d8fba830b297c0c248d78b162b941e488d6a61b141c80f48db91b62cdca7a8ae0a4d707649355307a39e21141c793a921ee06443ab52d3a5f24b4c97c883f260e260c1e2897ea5f34be493e899ea60f07442c689cd250e271a71ac4c519ad113657c844d1c6a2b7a982c6331a0a3eaa981c5eb239e10bc0f452f9a5a249f44f852e3893e3ae2969cadf078a2be294ec23b26194a3e21481c89a1f0b0c68750e9a1d20aba940c2311291495e04a9372a49f0d4c6cd523da7ca17943009324a46312bc2c583df0dc616fc7dd5215803600bc1f2935e885b047c09643d19e7a0f44216825308c51ace13b86b28dab0dfc36a51eda6ba508c06a518f80620b14102918ea3c74314034515d8086036c8ae513183e606ec89851df8bd611842ef9173011a1d5a8edc6272202052c9d441e983d2177a8d3c42d006d44a687a821b0ef9414e89d8627225125266238948982716046094dc58bd610a4241845c9b7b414c1cb4daf9fc24f32383cdb91b5e36fc6de8dc5233e181c383519f81d6462e0718cb0a2a706dc91b8239006d304e5008c12802b16242c3801502e944ee2179256982717ac91b85df046e304a894c42f108a1e64a6893d2a24b498c8b35113a2764ebc0814e1ba06e4d220fbc1f702dd1d0635a821f2785151626282dc89df05bc70d837c82a713143a086330bd6473c9d48ff109de054c7fd80ef0a8943fe11980cd0efa3cf403a80951de63c7412e8c64a16b0ac40e68df6a10b02541f250398466380a81bc2391e3913be26284ef097140ce2fa800aa05717d49c14ee5885e16ac71686271dc9401e11991b9269648948b3460384664e0c3018e029bef46e46fb80cc9ff3160497b4feba916284a7e8c35318e133f62b98cfc91af0f1456248d191ae238c1e188c88dc72344371429d8c0e0a722c2c32d0a0a04cc8b442d9a83e0b620e5c58503953ec631991189e7b161c79e4d01898e34027d5c0a122513e8e0748ff88e0f0e8438341cb8592072a2c1c64f0b05252694089489dcb4fcc9e7418183023b927a7c0c12605319607694268a7b17b4066877d18ca01d40488f4f22ce4d2c31491010292475216ed26f0a7a0b727cfc233272633c400e802123d63e7c3148d3723a93e7e2d5934b086d3d6e31992709e9f08cc716834f237a12249b74f498bda08cc34e88911402019a6e8c41d23651c666a98719013e47ac6e84f0d8bee49fa785c26f249d3c1e3a084c525ed3ba699694c09dc70b0c9ef834c9dc353fc2b74309a4fe0c24735c5f526f9343e1028d0e9cd3034c8194e37862e0e6a68fc4c51a3e529a70dd4ad02e9374633194ca9b970c5c3fc4dc9862a08849d8812c9b4306543454d8b8b7e3e42692c5e9111f18c47f8432b9fe2053419593611e12005c44793069a3f50e466b4d13885e21142d58da1091e0344a2748a38466228a388c71122e10a6e13683870535341e4fa83f313f933c69c9804d0ef933b621788451b42297c241929699b71074669c5f50ff5332657480811319329e2c09456982710a406a4aef80964852523c4af1f212866111841d22a5281e27d8af093f313f481449219662253c0cf8aae861f252c27d893a81430c3c05048d5a28a1182461cf170a824c8c2858f9690a7126c57742c18582241a427c3f31b45079e0f393d09043081410490048f672c5c27d8b348e9f189c2c383e309c51ce66898d8b000519a62f085e30b0e10da2dfc8d51185150e01e8542865344044108036864f334c9a7852883df07d40f6c5730b4907a62478da083c317dc74340c993f2281a050c0a106520c9c06489068243088c66240c9840e0284194874f257a03242e38a4703d2085c10f83270f6604840f6873882431ecc95e837b0af617a40f081ef109e40ac334873d23ee02441f087fb1b420ea4068848f0242149c1be850f24b616fc78581af1dc5213e921930e83df1ecc95e8739205647dc3fd8a5f03de46a239cd2430e72267a3d9d2bd18962aca3a7c0c903d2478a39cd32911410f9e040824885bb223c06a40c981420ca406485cc83c33ee489285de834b41fca8b40cb81a60832064c0c901420ca4103821d042e478c16e86250c5618d41f387388193081c0508329019207848f182b906f6069411e92d30b3e0b3c10f82170e7a4af40f38cb91dc23c1c7a48c13035e09ac065432181e2461c7d182ae819316040d292d301420c9c1948207043a085c16e862501920c84300847f0b850c8616e926f0642401c8fc81748643)) (q (ReplayFast.packedGroup 6 0x198c61b467fa8ea0fea2e7c0a1135116f62068f66868b11a421d90c2859b0d141664597868a48ba176cea501ca06bc1008eab04f248a42cf82ec8a9700fc032937501c23a522a2cfb70a9513a670c84e8864f326479d84091e690c1e31c86c4833342441ff415b80aa016c656414388f611e47c2405185ba056c02885c929fa3d7c31d918f0b922f9c2a286651fd2050c3f793a52509050e2e18ede80a3056c02882dd033253f47af8143284e3e0a0ccd35d09c22384646830728ee06642de83011e8e0a04193430791c232cc6e08c8d0a2a4a44753932124623994983933326f5056e28885c905ba0144288850d02b618e48c7935d0c5e138ca3b830126f60c1ca388e09214205bc81190a50dbe47149ca822082b70b74028851126ba14340ad86391b420c049bd830726363824811852882b7165c16e80510a224d742e78639231e14342a08a47225a341401b92fb25620c1c999819323aa44fc1bf80d3051e12dc0ad459785ba0144288935d0b9e18e428685971b4238849bd82211c1231ec68f45cfa0fe100470480d301a20dfc9be45978a820b742888639231e01449ae850d148e44b46829305006e08849588281030a0abc078815b8b9e2b2c3734143919e0fcc482405182b601441088215041612bc0a1850d11c2362a0a1c1431f7245548e28a468287291c6d081430b2d014610a82110e7a08f410580510a1a23847538dc11dbe32cc7a38ce72612011c07180630cfe312a028c211040a1c6492b80508e33082c2e6820507b23f8443445cf8a82414496f8cb48b2f4cbc465415b85ba0854108815b0a1a238476f8f470b2e0666a3b8e17033205ec75345979b823a9c8d7929110964c3c14b88b4828712bc70282e11bb616fc6588f451dba385407b817b0285056e0ad84c5148e08147f0820b0b9a0f642cb84e482b7056c49785cf0b7a291a2e7c92f0416173470486330c720b0c5b08211042a291c6d08305285e13841bb864319ae0d1c32985cf0e31291e2a084af0b7e41447c9492f84161734434c5eb09c2190c8dd42fd890618120adc2fd02b60824102823b0416138c9d7817524ce040c0268a5f0e9e179a0adc2dd0412081411d820b0b9a18e41088215034a056c71a942f01a2181438cc4af0b7e21a47a28c771a99056e2a084af02b6422456585bf1f25056e1dc93af1aa6056c52687191bb624bc75447199a3a170693e885a8b2f190c7d842fd841617347d8864326dd0b7618a805d0c620bf416e85c10b96165c287925b1dce48746e045c18b960c5428894fd0a8a3d7c2bd93068b2f017469285cb062a1444a7e92590a8b236c52342fd80ba172c18a82fd0a1e496c6e085cb24b6143c1058209040a0c5490e8ee7191a50242bd85e9200a170415381e50e790bf618a805d1b1e151402e8d8f111e081410a8d9f05ea0bf4318821128561c64028859707ba52a2028c05126e5367e18a805d25fa363e2e583150a2253f48f88f5e991b15048288f968dcf32d47548f031f363e14070879a8b874fa443b42dd8c464ce20ccce1719660b846e0819901ee49a202ec6e7062a0b7431d918f06d6017433188112026082c1b98371191a0ab42e142dd85ba1732646c3150ff11b9e6fc805c8d9b00c400e81f280bb0b74a7e85110b9a0c545f382e10c76082c560918f0d9a0dcc3738f2d20261604153805d26291b9e18a820b1e0232cc170903f20b619dc75392f11b811b3618a820b1e0218ec8c78ac10b3e0e141708f6d1bba0e4c6cf9333054e4cd43668e650dce3cb2383cc8d0e0d0b7616e8de091af4c242fb8ce685bb17246c783150c72463c34a8c092026069418a82dd0e86407c27c8fbb07be390c844849111ae4a4481488e291af0c5416e87430b92235c9848eb919cd390e18a874310a221f446488c5021e235a6f0c661203e14346c78e431bc246ec1b9901f0a1a0c5431c939f0bda4ec494e82209bc3390c6c7869506e60c5480f850d0c724b640ac8385273e3782721c215062a54026c7c315261534ae5048d089a2f2cc459d8e7316792ae68558906928f34ac7218d2b1a2e363a390c627189e3f8236ac7210da9214e429849d1571223e2f8888e8b8307942e382a7188617049c88947012208149b18cd7029615ec7d7803690d321a44335427a2aa3ee41ff83af0a4d13de0c084f6a8472b7c4cf8b3f1eb22be23a1c6390e850b76773854505ba143aa0ccadf162e3d4c57c53f387724f960e6827ea7bf15ec03353dd89fe126473f4fc7897e3f1a9e9c3d728563c4c0f5c1eb26e54f4682982f2a79f00fc85752599a024964a6293d69e4b090c79253b58af621128e3c4850ea52df68e38b7ca6df18e4325864f26de13829d8c639231e1fbc0ba53a388660722985c661072d443699b95069f5f17b421a81e912913d8e20e85e49e932c5c087895294972634087890a9393107463a47438cbe1d0a45acc911169170e2c08a0101aa3d8c2e142a9858646e48ea837513923d24154930a9393161c0a491010dc202443be42dd8cc620449cf82dc91af407c27c9029203e140c2e4862f014227241488a4b11ae44340e889d51f5e274a4e4d01f0a061a540508639231e17244a38fbb11ae44344e490130e564df2886c98b12ea46544c44fbb8c5e292e33191189393162c1ef81cd03a227245254ec99e36144c0f383df11b612bc7dd48d78b2a) (q (ReplayFast.packedGroup 6 0x70c70140b389ba0f92052c07122dd01a61968069014a02cc10d821521de376c7418c6105da3a3a059c2ad02b60bac059832d055a01a40529089054e2a2ca0a815b072244620adc32d00d202940af838506d6119c245848f02b60154070837102fa068485786b700021c2c13d81fe86e3056c1b5848b065a01a405285bd1ed5056e1968ca906d6122c1c2832d06e2123c27780e902be05f482186b702b632dc6578425235513be19680a51961109613c827b042a32021b5c32d06d507fe7ca8cb7081a3e1a052c481014a1ad47cc4069865a0ab403480a50d6a3fea052d26f22c901a60528069065a3182052c069065a029465680b3a4de02ca052c0a500d20cb40af82ad070a109421893bf03fe1be435e8cb1208605f46544431996e168410a8c7e83ff0cb4052806902be0e149df86f90df61af482294cd03fe410c65841ff85c202c40bd81ff18820bec63f4425884a0bae7ff807505d5109690683970c9e342c500819102dd02ce196848b09de43b2052c06906e20cb4657406986e20cb40af82ad054a0e14353843100d219f435e8707034205f40bc80a51cc23da403b917b1ffe122c7c78f7f0f36533417d8efc814b0cb42f3843100d219f435e838502be1c1c052854d034202cc0bc817d0cee1bfc82d86a7054e1ccc1d185410a2a10923a7c49d02311cce2a6832d299a0b8400a854909163d9c72f8be105f60bfc35193c71df640fc7934707865a0dc4751832d0bce10c403486790d0a057c38392410e661d3c24790ed00ea348a3a7c32d1d551cce0af832d0bce10c403486790d0a1c1c92087331d42348c245807521d91cce196879b042a3a3a383c32d1d491a9e196812c8c1b10f421045e7865a13be0ca812c886303840728ea486e30cb403d848721da065c1b5c6b525cd08d628a854083bb0284a0f82dd03ba0a9c0f28dc883bb507c05082dd0b9617a42bd941f03920c5400a83850b8e20841b594b503ba0dcc2f482c526ae08d4789857b2a3e507c1b8843105fa13bc9e988c289df150430644318a8217a43fd928f1fde18321b8c23506e24e8a1b9d0ed04410dc628a82350bb6181417e81e92726119c78b850b1ea23e0c7c88ea71f163e5c21c80e90aa60e8c0bf841f076e06a21b5c5c70bd215ec00a900506e24cdc9cc41c981420dac16e926f283e0dcca1980151bf249bca0f801b01420dac1b9802d06e20c540f981c90bd610c403d80790bce006ca0f80c7017200bc1f184b30e9e1ccc3834431818e0c5419d86048393031c03d807922c607221b9c07500ee0c5405082a7149a1db43b0875f03a220fc3bb85c90edd0dae050801526ee53641b5941f0f964f5484587a286d7198c71b836b26ee37e41b990ed0862009423f87fb0b9a18ec2c08d7e886337e41b990ed06d653641b88663002a10c418081c888630c546fc87b706e643b4156836b29b24ddc33180150bd217ac2b69371091613bc1ef809f2902422455f436b9b9637e41b98371055a43b48338fdc86030094a5c401586d60c5435a82c3250602841b586a7086236d40a282c3250643b452585eb08620c0416192831582484c11c836b0d2a3f9c00a93490bbe37141e985cc94971a541b59213046e2b0418a8301086250241cb864f149615ec3fd81e905fa1832525c69515821732218c36b062a10c41c9460da646236c7c944318d2a0c0418a8ac1280a36d41b5860d149610c47c68d691a9e296c21e84af1f25296e57c92d515f5292ea02869501420ab4161928306022b049098237259a483483187fb142a4b4c68b4a158bd64a5a218ca1506020c5456084310e391b9e525895a8c1b14c4156829106020c545609213046e088ca02836b0d2a0e5c32784310bbe17d417e92970dce2684391860c8dcf14dc4a583e715e110c631386210a4e325a180c6e7042a1b9c218831505864a0c6da836b06011b9e18a94c288630b0c94180a106d61a9c6da814502925024161928323a6198c17192130bb60c5411b82390d2a0ab48769067090a10c401b821528f6422499186e68d4f4e6416e43018d4e0c04a5b8c95086643b250acc95042a340a4e2c5c71abe0a9c0f28b8a92fb065c91d48cd8cbe4da208cc11915c10f6e1ed827e900715ec62986311dca08cc34e85ab10063c74779941323aa401c44886031fc63fe208cc119119a426c56a48cd8232196c298882b119904662e58adb023228541ad8a87040e271452d8dcf12f9296e08c8a1506b636ca08cc3531b42296c18e863928c60b0c31c85cb15b60c7c9bb830515aa04646ee8dc1158e40944e2908d265a25f26e0cad50a6e13ec6e04ddd8a6e046427c8507158e370625e84f499e317c42bd8465046609fc451838f19e136ce1a99197150d36866d08ad518ba2a1c3308319217536869bb88cc9b3f0c743a14d8fa48e2b7a6c5c3532659356e18e8db29a3f37547714d1da432091a63bc40d18ed344e4d181d112b933d6544835914b9335e1198d5a99334d6c4d84c8d83e2077c01b4c77aa0a0192503ca0715d1291e3169003020a4e52497c05b00e611c434748b584d64cc2434c07500f61182425c6331a0a3fe23f7ccaf0f3332d428b8c508e7b06ec05081f2845710bc71e822a8e3b17ac6898cec8c27475431485aa8243184c0908cf48e3317ac217913b0f32534430e86271fe6477a36fc2910e39173e0e885ce8d8b) (ReplayFast.packedGroup 6 0xa4c251935508723c142ed8eef04d24bbc00786f70e09003e0768ef100b6035c007839f0d1a3be483c804d08491c163d980871dfe03b477893551e0a31fc389860d8b3e297a149ce8f18fe021c77f87b301ae1edc38240b19e060a4c3068efd016234d43dbc0ed0f6d02c614980b118fd1ede778826f04d202d605a8f04816302c43d980d71d1e369c0b3914d21f118360438eff08da1834384867b18fe1edc747460d8f66021c77f80d7094610f421d8d351df203b4778826f0c190a4e0438eff1e061ecc0048d3501da31fc778899f26aa0a4c7828efd04020d1477c499f98fe3a3c0438eff0f66035c382c0550e121c1433d813b00020192149c7b3010e3bfc9aa829280130024747460d84023c12004c06d010e3bfc781846d133e1bfc09d80092002183477e499f8f66021c77f80d70e0a128c21e8953a0023bf248dd13d1df51ece3d980c1123644f477c491b810e3bfc2098c7e8f67021ca874425874e176c1f18eef0b36488c76640b58bb63bba043c0ef1a6a31fc8b880871e0a31fc74780ef1a6a03c4778849101ae10943d988c3016a369a482c73d1ddd230e20a840f1df2080477d47b382fe1ecc7818f01082a103c420cef91043452c77d4425810e12442124293a8c23c1205ac67d0d7a19e4342867700aa059c60681a30342330c1498eef0bb6155c05a8efc8f6705fc0be8f0323023bda043cc7f01de34d401c80d70f6621043e0806510823bec23c88211e0603c4778826f18fe01540778d3500da3a3c06b8677010e1c2c0bc8e469083208478187b31df203c4778826f18fe01540778d3500723a3c8008efd08ea10fc8398e47010e45c2410c0f11de209bc63f80ef1a6a00e40368e8f01ae11ec0bf90b88f9743e463f40878cf21a1433b87b31df203c4778826f18fe01540778d35007201b474780d70f9650743858ef702f637fc07f8087087e3bf4291938b02ba057c6618803868e3bba043c087010a09040af92531ddd1f2e05e80bf017211e423a8efb1dfa4a64291914520111ece0788ef104de31fc02a80ef1a6a00e40368e8f01ae451c77d84790f663c04207914f0cee1c2c0bc817b1c8e37fc09a93328f67451c77d847901e23bc463f805501de34d474787b3184a19ec3dbd2f11b4d1ece747817f1e06157c87b479b8fbe369a3cbc36327ce17d486d90188eef4c0c30e91188edf1724584475f82e6088c66544e9829a08cc27444cd829613349d447218c724aba2bfc1d91291135e2f68265223e0244940444da8ce2312212c60902310bce62689f2800f087c10a80068547119440141eb884a07ac2268f490546254c3838b16854711340f58b17167602844f88f49186a0f1c56f41eb85e607ac26b870f0546199426b81eb108215fc39093d70a0a2412179c4d703d60a8c1798a7b0ede1d7c87f476f85e629ec16181eb09ae3b948dc90e716511db632a855a89af07ac22682f314f63e7c11985ed0ebe135c2bd80bf0ec34cdca58475f839a07ac4208b3b014227c488784c70e67132437041eb889a254c4cf81eb162e02844f88f491bd62cec383cc3527e631220f5c2a31566267c0f58297167d07ae05089f1133e0a8c559844d12a607ac59d922b1be907ae3838af9108217bc1eb8f1303d61c1ca158af88e0f0a8c559843928451bee1118e008df3088c1a98eba8d4f0d4c78e44e992ca1e5a226c2f314f611341a982a315660d6c52082c3069a04dc27490e3165113a61a982f314f60a8c5598ec306b62902226c2f314f634249628b2885e710941518ab306b2510c179430da1460a44a3942f392a60a8c8cd8ab285471134179830d05460e4c1968904861b11341868a7b05e617b48dc82330c52019a226c30d14f60bcc1b6844d1676135e2f8823327bd11361868a7b06da0bcc2f6823309d23a6c033433d8cb217d4a769386861b241419e8b2905e60c34520938529b22cd219ec33d162e0c348388a40867b109419e830d148a290219ec4d11e920bcc48294d9097a13443d984d685e7113459a82f315f24f7456f42f3889a1a9c59a82f31676028459f92f923d62ca48258ade85e71a9c1eb8b3f089a0cf459a82f3165214d4420925909f240c456f46a7884a2c5c19e844d166a3d24904444d8142349459d922b061a29044f882b3067a2104226948f120911367a482d4867b109419e899f0d4e1b142268b3a8d4f0cf43538b1727722412353c4d12831179e29a8c750b7b39ac32b444d861a373c520433d933e02844f8830d14820cf459f80a113e2113457c830d148217a42bd86d7039a09fc1dc830915bd13be2fa94451015113659a830d1482210481a8a7b20a62ca4638853506a6195c2fa81b71fce386a19ecdcf16750c3619e801514f60c3418889f1211648ac0ee8b3a867b005453d844d061a0c444f882b5054e05bc9cc813706790c36186884105b91136226831712091136277801514f602844f882b510820b4c7a489050f6e2cd456f84ff089913be050801514f6254c2f38b29027216f44f884ef002a1a9c53d45e78b7a27c400a8a7b0bce4ea409b908b0d4f427411184e88bcf189c38e45bd93e2077459d922b09df00548458a7a89d30734153911e884b02844f8439188963fbc25791f307bd0dc6070905686d7342c50042ed8b360f7a175c91b021e289a101c4e91cd907fe29193a083871204a4b415b8406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1413482bb05b20f7a15dc2bb1f6509a61d2804d186108ee6d38195032237fc7478e4702c233ca0d3cef90a9a3bfc0078c7e82af4dd48628344828300fc8a740fb887211442d884a28073036487c80390cfa3c0c35e87f681e7001425940d7a1f203648bb408584ce035201cc0e9007243e433c867d0d0a1af40429241198e10e430640b581d2478a058c005041e09b47828fff1ded021e2e49154801f4dd434086eb068a254a004c0a105ba049a002c0b11a6a31fc02a80ed1de200147818e8f02fe021c77f8553001211b400787b301ae02f40798eef016a08f485f829b0cee19f43408ef70d7a1bac2cb81a9171a391c14a90d081e701540bf846d25de19ec85f40b5816234d463f805501da3bc40028f031d1e05fc0438eff0aa611b400786290c4a18ac06b80bf1772071c11d88050686391c77b806f070e4152004c005001e18ac294800902be021c77f80051e0611b400780bd020a4c6c0aa8ef70692062c77780b11a6a03b463f8ef11d1e43042a983870d7a540a058c4a900133a3c0588d35010e3bfc0028f0308da003c3d980d70aa6002477b82f71bfe02d477c80051e060304278891a816b110484f8c1080130014781817f010e3bfc2a980b11a6a035c0d180051e0605fc0438eff0aa601b423687b301ae1adc35f86eb0946195421e8f051dfa176c13980090e16016c77d40b1810e3bfc0028f0308da003c3d980ed18fe3bc4747805501620bdc77b8387034e09a435b40b1810e3bfc0028f031d1e154c06b8dff19e61aec33d80b0800b003c3d980871dfe035c747824f000a3be463f854b007e19dc33c867d0d5a1a1435e80b51c8e050460887eb034634d42a680ed20123bc428a8387027e3bdc07d80f282833a3c05a8e4702c2369a05ac0051df21ecc0438c7f0a9619dc37f80b5001e3bfc05e810502ae19b40a044a989523a3a05ac0b51c8e057c0028ef9001e3a3c12787b3010e3bfc06b8c7f0a9600fc60586770cfa1fac69a86ad0d7a03b40d18ef10a9a0e1c8048ef70a2a0bdc09f80fb1bfd02d60af80051df2003c747824f0c52189431587b3010e3bfc06b80bf177231fc02a854b181619ec69a80ed016a022c0468ef1100a4a647778efd08d24bba002c00518fd093e0be817b1dee03ce17b8dfe800b03041278dff000a3c04275891a802f461472340059d1e093c6ff817b00aa003c0438eff01ae452c77d846b01e603b477880170cf64bbc77781c7000a01cc0378efd1c8e04140814005801e3a3c8a58efb01e603b47788055049e37fc0bd80871dfe11ac06b80170cf64bbc77781c70c56148477b820f1e0a51ac08280048a433a3c8a58efb01e603b477880871dfe11ac02a941d0cee02c2127c0551d1e003c3d980871dfe035c05e82f7020242c40948ef7058a369c09a803b2296019477d867708d603cc07681031de23bf4039941c828314542b18efc816331fc00bc7b3217d003e0a08f0118fe150c69a8e8f010e3bfc2aa80ed1de202c477d846b001e3c1430391270076369a007cc7f1d1e1ecc85f80871dfe150c69a86751df201340a08f011d1e15540768ef1001e035c5dc867d0d7a005c1278ef6802f030405e80b9232216e4899856f0b4e198c88e8521002d19d60a08f0118fe150c69a8e8f010e3bfc2aa80ed1de2003c3d980b50a961a043759355068a3c1477e83ad0b5a455a2d8c4691df9150e7478c7f00720504780800f0f66021c77f8555229e19e433e86850d7a331c72385431df21e6c21c843d0b61150e63f80390f66453c33c8685010e3bfc220879a8953059c6d3442584e23c120a0c00f095202c477d8e8f01e734d463f80871dfe11ac27c87b301ae109407986870d621aec384829121f219dc2a18ef90282128c6638439087a183672385b1a5463bf20a0c06d010e3bfc235805b01ae153480485150f3610f477e85231c8e058c0bc81a102820d5c3854543a1f219e4360803908821f7c814926089531ecc63f8e8f217e021c77f800f01623bec23587b301ae19dc34086eb0a8612a42a690f68a871bd400780b1016a3be474780ed1de231fc0438eff1df611ac02d87b31772181c78282691dee45642cf85a7219613748fb8efc84d30d4c1c3941d07261f3a05ace8f01da3bc463f80871dfe3bec235805b0f66035c01f91a300ca167c33b86810cf61bfc37580b50c0e3c148ac8ef702fa51a48be85431ddd02d60438eff1d1e03b4778846b00b61ecc06b93a709523bf42a682e31c8e01bc0bc820f25de02d2058c00f01822ee42d89154801f003c0438eff1e06154c747400f9e0602c477d800f1a6a3a3c036805b010e3bfc23680d702fe09a4347842518fd09a61348c7e8a87176c77e426984d217d40438eff08da1ecc06b84250e12128c21e8efd0bb609cc32c44258f661092134cf0518fe3a3c02d87b3010e3bfc13485fd171a1c24212c67b21f109a6747806d010e3bfc3d9813b0cee1f2a007c0b11df6016c78187b3010e3bfc0768ef11d1e003c77e807304d23c1413786071f4509a677e8c7f010e3bfc78187b3084a09a477c442588da00fc61642699dfa3a3c0bf80ed1de231fc0438eff084a3bbc134860d0ce910960268efd18fe021c77f84250a86094c2cd873c8a8731fc2a18ecc884b021c77f86770dea183486542938bb63c12007ce8f02fe03b4778805b010e3bfc23687b301ae) (ReplayFast.packedGroup 6 0x3c0c240855f000a12da04fcf031b4e001404f8c7f0076038403286790d0a02c4240855f096210e422b83448163369c7818c7f0076038403286810dd619dc35686a10cf6027c0078efd00be3bec238805b00e63bfc01c8d35009a03cc6ff80f702f6046c38580b10322065c7238ef706c2440a079cf03013e00e469a804d00ea3bfc02f8efb001e3bf41d18da718fe00ec07080650cee1a04375867b00b613e40398bb9032a02c40bc824f02fa391c77b80ff24420bfc8708037035a130c33340b180ea003c77e847107461bd41fc805b00e60014385826701620354778848f1e0a02942fc8eef02b2129201ccda702ce00e204fc005013e120407984b6813f003c77e805f1df611c41d18ef901e6027c33c854b18fd03ce77c800f1dfa15342af8eff01af055c63f409f8e02003c77e8005013e3bfc24084b1087208d420f409f8e0208d42b1405f800a017c8a5848b07f60ebc0d391550b92027a05ad49b0a81027e24583fb075e452c271850a80bf122c647400fa002003c69a8e8f1b4e059c01c805f1df20124079843918fe1f0406b400f8b4e3a3c007844f1dfe10e46d3805f1df2045c723806f01f205e40b08113016a027c03d800504ce03540cb8ef704f60a4c1394113880a11ac1cf805b01d20124385868f20b21a5c37686f702260f342a1829e822f02d40078453022e2ee4329856105c502d6007844f1dfe017c77c840508d63a3c07484391e06154c25180b518fd027e007844f1dfe3a3c0748da7090e109c78181d702fe154c0d1815f02c2391c2788c951bfd003e747805f1df203cc77f80e9001e119c242848709123bec7818f05080a31fc8d180b50bee2e32007c5a718fe03cc77f805f1df2003c2988e8f1b4e10749ba86770d5a027c2a682e31c8e03e40bc81611fae04fa04fc0f31dfe017c77c93750cfa1af4235805b001e3a3c074807b1b4e001411d80d504ce027c1fe8e46813f01bc0bc816106e1003e74780f31dfe03a402f8ef91b4e0014781817f0aa6075c0d1815f02c2027c7238c7f08264dd405a8b8d0cee1bd40078efb09e20a7c6ff8c4b2342362c910400f9dfe017c0078ef883af017c77c86bb0cf64dd463f41598872495202fcda700be34d422083ad0071017e026800508a2499c1d3811707c21b4402f81591dfe11f42b284b082b300142289267009a026c1d383e10da2162c2688da718fe00ec0af90011df608f403d840d01ca019433c90490ce6045407a8011191a075c766411788f207fc1a18d35022e025c6d38f0108a23be4269844f1dfe104427281591c8e24b46d381611d1d045e1a18d3503fe11442728ef9000a369c0ac8e4701f210e42278eff022e02640af8f01226a1a7c37993890b4d045e6d38f0109a60124208804b18fe3b349ba86790d8241241e7811703a225d20ffcda703fe3be424381591c8e3c0414e8021086e31fc28a8415230a3a3a14ec1ff1df20d0c69a80050136057c7478da71e02056472380f9226a1a6c0bc8cdf1dfe0ce40ca82d883ff05641a18d35000a05bc8d44159868634d4780807b000a07fc77f843d1e06121c291819101aa4a941338ef9082212a40af866d02b20074082809b013246e421c823d1ffe0a047828ef108de0a72254c1ff1dfe3c041a18d35087a3c0c2438523254a3be46d384d3009212a46ff8e8f0aaa5382254c43d1e060644291848700f6001407f815d184e04d4a518f1483ff2ee400283431a6a07fc23cc43d1e0507fe2278523032207fc01980210b0e0df404e85ed0d3a3fcc84743439e02369c03e80411d1e036c0b3843d00723c0c1a18e470a463fbc77c84d308f237fc71d854d05c511e60ba938a86873a3c21e8f031b4e059c01c8f0101f205e416c819506721a6c89a83431df21ae47f786af0f050ce635d8338834f138c0d340179b4e063400b8e8e887b3c0427385a687e311fc2738efa875b059c74740dfa28e3bea01cc3ad1de231fc2b780df009e369c01c80f91c8e03dc6ff859b07e220b411e824112090fc663f804f00ee3bfc5dc950f082e0e9448a8f0107fe4ccc91084dd0ba10eb610d80df81be0fc463f40df88f231fc6d3803901ee37fc07c8e47031a15bc77f80df008201f40028ce921ba018c33c868524823bf425484871e060eb474740398ade3bfc6d3804100723c0421e85b118fe035c87c84390cf2412408a84d107be172c09a88ce8b63102c2d3d0011df510f601c8f011dfe369c0208efd087a31fc20b80d680733bfc06f8da7008231fc01c8efd247e490201ccc7f09f23bfc06f8da7008201f48008efb2a1e31dc33b86790d5a412408a8e8f1dfe369c2b783b9075a00e4781854d05c64bb486f8e468b2f12643a7456f9dfe3be46058c7e8a87073c41f452186923a3a254c005200216d4a87447998fe3b349288ef08883112c07943ad9b4e059c2a9803881e711f407943498a9a157c0d1817f1e050d0e6d381611e020d0c63f43458fbe34d219cc00520ce11f46d386b122060d1477890dd05020ce21a2cda701f205e4358813f0a2a001483383451e0a0aec77b828706923bec1d692390b0244221a4c17900de016c23c820e868b0a0c1478ef105763bda1a1cda702f23ac477f80e1183e333c7818ef922963fbc77d8515081e461216ccdff09d6517477d42bb81ce43aa134c5c72451069e0d383a5200248a41fd848b01a2)) (q (ReplayFast.packedGroup 6 0x13c1f1405f812e1d7c7e04049805a01e400d807b03e617b42f24041806a00840f94039a8fe04c2013d379196d005e586801700722a3a00bc38500822c340138b090142005c4e840418b922c3201ccb0b0cc21dbc1978cfe804f172c583401796162a3c83681cd03a2261c00b8a1f254229941618df6802f41b40e981d1039a0acc6c2801714ca0d5489c838907160ba414c81611c75005e4c38df7019a18a41488e930d39003e5848b0b002e261c0078b0c802f028474089d0801f2c242fb9047232d00167478005008205fc00b8eff007203a42a98d35004e3be400784392352057c0d186bb013e005c01c8d35004e3be40078439009a0e9413483e2801f003c02a8c7e801f010400b8eff0aa603a40078efd08e605fc0398da70092446c09d868d20ae19c435b907902be05840d48e472a1e005c01c8d35004e3be40268eff001e010429883a5010637fc02f8f05227a181c0688ef10712464c05d86a68107001400b80391a6a009c77c804d013208f403a80ff192a468401b9425066e0d1c0d682251ddd01260138ef9009237fc042809f04023c1413780831de1027e00b950f0cf6005c77f80e91b4e4c4463f4085802e00e469a80271df2013403a80411dfe154c074817f0a62003c77e8da7000a1aec38481a303523ff40af8161052a02647238ef104a2095c07f8c951dd24adc293404980923bc4041805f1e09020e1338017007234d40138ef9009a00145dc827b04ea3bdc777925504a2116c62f82ae8093009c77c8041002e3bfc2a980e9001e3bf4239817f00e63c2c0248f0480bf009c77c8041009308042788efa804f005c0208eff0aa6003c06b8efc802f017c77c804102fe003c77e8da70106005c69a8533004d005e02f80491df61f0400b404981be021200bc0171b4e017c77c8049008205fc0078efd013e24bc33d80fa8107020c0428017001e3bf402f8ef90742369c024804108e605fc0798d3501be3bec04f892f014e19ec380841f078603ee0328c7e81bf00145dc80de81e70e8421f87df0d06107a06fcfed004211fc35280b188b21a448fc40a7802e003c77e804108e605fc039805b013e1a32041cda700be3be40248041001e3bf40538e4701f2058428b80830229029e04f80a70162037c6ff4027887e009a06fc54d002e369c02f8ef90092003c77e804108e605fc298807318fe01541b8868f02be19ec64a80650a4e1f042658fec8163021405385650a9a369c02f8ef90092003c77e8041000a2ee407b8e3b0162057c69a84f11df63fb4010809b1fd20262053c017001e3bf402f8ef90742369c024804108e605fc0398005095e12dc21c847f1df6016c04f868f0de21f041e5409f81c231fa042c017001e3bf402f8ef9008211cc0bf807301e63c02041cc8521bd005e63f805f001e001400b87c108fe10042d6800b0965005e02f8083014e099c6d38ef90092010400280650cfa1af40428efb08fe3fb401783af01aa005c096809f0a42138c0af80a10899027e258912d0a1902160538267001e3bf423991a30b3e0bf478285f90231005e0078efd031a431c00b408398fe3be46d38f01026a134c20a84e51189017e020805f1bfe13c406f405f80be003c77e804108e605fc0398da718fe00ec07080831c8e01dc0c680851e02027c28a815d217201dc002826701aa120c782827b04ea200c77b408580aa003c77e804108e605fc03980050aa20fc40428370813f451c77d8c7f01c2369c02f800f1dfa4bc433b867d0dfe1af48bf8349087212ba041cc7f1b4e003c77e94d50081017e6d3815f02ce436469a4041801e3bf402084711df611d4212404180823c1402f8f010106230c63f408380823c140418ef702fa017c7808f03001e3bf40398da7000a31fc01d80e1229e045c33c867d04da09cc34286bd1de21d5c04f823b032234d42aa8e4704a23bfc0b08ccf22163be204fc17d1b4e059c01c8c0d0576068411e8ef1070a4482020c0831dee05f4781800f1dfa01cc6d385f504f6044c77c809f1a6a010406d816701f6045c8a58efb00b60e8c70791ab08621adc15d8ef0822f015409f40fb82263be402f8f011e0631fc2078820813f044c77c805f1e0600145dc80fb013e045a09fd03b229d03ee0898ef901063bdc13d805f1e023c0c0028bb922963bec02d80fb022f3bfc240910b08ae1a447f984b081f705f40078efd00e6001407485551b32415c375815f01f646a2089c0831dee09ec0be805f1e02003c77e807301e7029463f40b1887e3732052c055082a038481d81408107017c7808f03001e3bf46d38005032e02c4240923b1dde020c77c804909a60e8463f813500aa105407081410cee19e433d86ff0d820f2c21f8d3500ea3ffc78280a516f605e40bd85151c8e37fc0ae80ff294645d2041cc7f0162017c7808083081e037a041c0e11b4e00ec7818197000a02c4240923b1dde453c33c868501e634d40b38083198633a410d8ef081e719e48248677210e369c01d8197000a120491d8eef00ea442c86c8fff0386459411e815f1e0a099c778871f0452488c00891228163017c7808f03001e3bf46d380051dfe00e407485551a6a01d47ff8f0518fe00ec0ab8417229e449c77c86770d02181c02690870dd63bc407d809d24aa2bbc11e8eef1d9a06c438f409f9e021044205884080bf3c0c02f809f2a1e) (q (ReplayFast.packedGroup 6 0xd26330864b0c463cda1a0d04f06920d044e943498142413c2e589c31ace27a209ac6610ad500e609a803885b713fc7cb40398cc218bc88c834100721984325862505b6413c6738ee711ca240c47b94eb09f614dc7c88c1b1f2d00e633083490c961884311904f06c200e4270801707e20f3e73993031a522c0a01cc3610b960d2401c8017079e0fc6739811880731984827864b0c460d242e5836107e2137c9d7803887e30fc48f884df24520dc41f9854120a23e121f8c4af002e238455b83cf9ce60d965738c2316210d86330864b0c46138477385cb0c4a0b6c827813511ae1134427929086930d24330864b0c4a0b6c09a81a686930d2477384d10cc2192c31282db209e043c2e5813510b2235c0bc8da286930d2409a84d106e2172c47c832326550d2609a85cb06c2359c73988f48683198432582278c4613820ced2eb191100e6330901f00720e5a07ec63b194d03d605089f28177028411d40a58aae13e40ba84e500fa527202bc04f1f55004629b854d017610e424e8dfb0bee17ec2fe92730cb640d42ad84ff06ca06748db8057095e057c19b80a50102058c73b91a11c661bf42d486d9002203f41138340814b11240528cd880af10e40af83371836015c2a48487091603d40b18449014a3ea466640f581ea0d248d08e75292a39c21a4ce2f292a38a207ac4eb0b5239c407a815480af06440ca83491bda015ca1f85a902d6004407e808120f50d260b081811b0102ee1fc80bb0b9239cc29b920f18ba0d243a8916d01e62c021a4d16d153a23bc9868a2c81770fe431783cf0bd60fc40af83370a9a10bc213871d0c4e18a431091cf27520d2487b8ffb23420644790848f142a118467285e31812094c05d91f1239246ec323935924ed109e217862f0bd616040068637260e18ac2628ce5096e3ab42ff43f9879e39cc0f583f9084b49741fec5f51bf50fe629b916d1d8e2b3a1f8c5371d8e0f3c29b8e730cae17d49da9083159e171456643d1a126058480543cf879e172429b854d157e236c6e343cf879a39cc55d43cd8a6e3b1a1e5c57b03564f7c52f8760875b22c42e488ad115e0eb473981d6875b0f2c1d688aa87970f2c05081a706e222c41e681d10b2a0ee41e388a90a0613921e6c39f11610f2e4538371079622ac1e280a1034e4b4443285ed049e22ba1e5c371114e22c4457849b1d72171445643af8bda093a1d6c5cb11610ea618e83a5814201421cfc39f0cbe18bc7f4439f86e221d42e4919510e50dc608c8361919e172c31783610cc24ba44338207034e51b4134436191660d842e4932911950d861b088670142069ca36827286c3224c45980a106c222941ac85ed034e0d9e1c4908b052207349ce825e86c317b4317873b265a0aa41a98851203620f446343558a6a19721a4c42f016a473a149c35b1c160e2c14c8292814f507c05340b3875202ca166c10505990d162f983d08687162468743398e32414a198cd910f71072e0ec81ca801b180400641fd835e07f217fc6db2a310bae01e90b885d318cc78342bf8b020afa16cc3310a123b9a15dd3870573088c7e9412186b20482139c273013f027c134429d95120a5c4bf409f8b96027c14e82b9283e0a8c16c85e90af6171c75a8acf0e3233b215cc2d9002a2a2408c82b905d20aec4bf42e98bd2507c2bd81e5014e228a16cc5c71b1d0aee00a8e8715110ae608c926d053f25fc2e3829e853b027c2e5829c853f363c743429d8bd2005431890fc813f172c14e8a5d0232171c0f592a11896027c544429d83ba199408c8a8919ea36b4a2c427384d2172c50b426984d214c456e853715a220ac464426984e62b441348a8315ba196c1a9832f0d6909ce2a6826915062b74330862f02324464429855709f62b0c86788c884d309cc508811904d20a72139c0a104e50a769948ad884e727041398a57056a466c99e90d3126509ce13983530232312c1348ad885270acc99392c70dae404423d817f25e909ce56e86951506046499689791d0e17dc6ad8ad884d3172456e425783920ae2127d287078a15c4184423b93ce172c4df823b13c627848ca89e4847717244f342299922005a112cfd30bae3a1a0dcd2f3267a47a429d81b91a7107fe0e88e98814f029c67841f19b7e19246ef41d794ea172c53a85c903ad077e27c8c9083af29bc52a8a73232a29c20e1c3670c1506c61ac8ab4835b50ec1684115822a258a0d4d1c5083a13148e788dd1c561c320d3c87d1116069c442849f1e1e39fa0d3c88d034e140c0d488870b9222240d6862319ee137a0d6c88d034e140c32f85c9251221e4444888b202e4ca443d41a9834e22340d4888a834f21f40d6887f1116126c75c81a6835b223443e81ad110e359c44041ad910206b443e84fd0cbe171444481b1204e220a0d8c57b0eed06b64408885190e21f20d4c65f0a0606a42e2888883534b54298856a834f22242e4888c8343332404093f4831b256c4c686e7186905e622683f319cd056644086d71129055e29c8ace828302844e3413f85d626a209dc57d0b3904c646e93b710bd045e4b4835912e104562e78a3c822717a432940fb94024e0a079c537097a13ec6b190291cfe195c32d817d01d211bc13d943f09e902c607780b081bf14947f140d783ca33c2053c57b0b56077c0f89421086a00da04fc3531bf10216256902c8107) (ReplayFast.packedGroup 6 0x35646b78d6b0106127c24e86071a864cd413e8c7b003e17241b48cbd26ce1f92129c5dd0bb602b423e80011d5a12bc25b80bf108a32f2056c0ad0bb602b4000806f00da17542ee81031a3639ec8ff8e772806396c30387dd25e61f120a5c44f23f1040e29b80aa815b01bc0388d0d1caa47fc72880ad0c5e028424040ad8156153c3218e52814701c4037808b863a392a041c7dd06b21f12000c17500de01c40a58001015a0dac3ec40018106052c045809104a6025c400808b0122057c051800100d601bc03891d50bda184c1e78465046618a416182cb057a040c4148eeb069e393c9a587ad04760f24147917b1c72361471d8de884a701ac037807123aa17b43098233059647fc7758e51069e3ffc71c85531ca9052e041809702960c9c12987dd100e046424c825506a60d6c1ac87af256a1f1212ac097064e022c048806f00e601c473a8e511cce0a1c25491cd090e065c2a34253812e01bc03884e9037209541ca8e511cce094c1288287269e135a1cac06f00e212748f487ba84ab025c12a849d06b21eea12ac62f00de01c472882550ca619147314327a3fe12d499d41b980de01c43da909d01421e4a0aed1b70fa1052e27480ab8fb201bc038836a8107129432780830156051c0a5808b01220afc2ef85e504621d5c4a440af80de01c48f440ab847a057405580ad80de01c490287d523d21efa055c0a3015602b4057806f0fb220640dc81d682bb020c252864f01220524082c2bf0b55020e08282e3012215fc1ca84a5020a094c3c581cd0122025c1f080830fb61f0c6d8881c810705741e78ff504a60b8c327862f00d601c404187510c6e160491e8a4726e60c9a041c59f07660ec41d3808287670ecc29b87d125e61eea1f0c097079e022c048806b028a052407d81030ea24dcc41f806f101e31a440e43b380e601b422383c9102639bc4064395811608f405180ab015a02bc035806f0fb220bc1ca88190372075c0a280fb1cde1d421cac7d900de01c40a6836ba3d2075a082c4a50c9e01ac08283498116024404b84e9028a052411980cd01f60f3c15f910c820b01ac25283e10122041431e80a1086a00cc1be806b076618bc9e6942d063a534c028410580d612941f086d105c6193c0488097020a4eac1b589491fea05741a48581076201c4193436b8116025c1ca931d028e10cc1b58ff6820b024431782310bba00dc7f2810518890f8604880970f1609fc11883a70c864b5c1f044a980de01c48db87dd23d21f12193c3270c864b3a193c8e10a1a0c9c5658f3e894b18bc9744479814211e2251c5cb0fb511362e58836887b10f422682070cc618bc240c7250ca511e63928d5c889b114c1678725089a3fc421e444d8ca218cc40a844d0eea10f4331806f00da470493a87a0889b10f4035806f00e211e424080a10f4249c430d844d09174d2c242c5ed04664492240c78d087a349441c80a103921e846e787b088f310f49e1829100da01c415382490f1911563c28452887b115421e8479240a209223cd2050e8a48140078507101a321c3f44455887a110640c843f898201bc039851e887b10f421f87751066110419c8809236e211a220c0a108821e8221fc43f08a702843d0443f80de01b4229878d2382205421f91ea88a720cc039806d108e46cc404806f00e23b94226d09d0f9111063c287c8887f0ee4039806d00e20fa441c8dab07ae202221ec0a10e4a1fca21bc2330bda38b430990cd0bc510c6069928e87f31cc474243f180f201ec06280c724f50f3e01a83958bda1624118834886cb00dc77993da86c301ec8d343498bc248cc2f24049a83e01221a0cf411ece0e1c7504323a43a0b4a09ac4c521a900e605f90b2801f0cbc1ca800f00720284007939f13960d046118118807302842e589ea801f0c8c01c8395209e172c08c8135069213f427f800e826b0e5433081190b960c8c1a0864b0c42188c82783f106c2455409a8017079e0d921b0c395064619842e583f116220d0408c83f300720d8432586210c46413c7da8abd079e003e1fc800e87e30d041ca811907e6172c19187a907e22bd47c1904f07fe49340db43f186c20e548278fb522aa04d48348fbc86470d84330872880730d84330864b0c46137c1ca85cb06c200e46dc832302310d861b08395068200e482785cb245209a41f98dd9069313fc27e8b2f06922c421b0c3950072407c1b083f1263225821cac395068217dc3e34395868217dc82386610729109e22a84ae87f3407c099813486c300e46c240cb87fe100401a80ca8683172c330904f00720d041b083f9084e10c421b899d0a6e4b948da44378cc2413c1a0836107f2407c01c842708620f346c28a1288632cb44cb8ad3236a0d4c6848b1d1ace480400b4427884e4c645964427a6322ce41e6826887f30fc41dc83610682198432586210c46413c2e583f9084e2ce413484ff0a6e127c9398cef15e64c0c5914427a5a226744bd84ff0a6e127c9398cef13024c0c4c943f9965a4b444cb43f18cc220421b0c6610c96188c79b85cb06c2198432586252506365a1b0cee7068200e4330864b209e407c1b083f1147229dc1b1865b0a6204d21f8c3f112320acc25e861705ae163426c43f1a6320fe46be83f087f31884418871d12ce45b44c943f19302536446c4361961e198431792e9263226221a0c0a10681)))) (q (q (ReplayFast.packedGroup 6 0x16044798d051bf617d40db85df10961074450851d241e31c409b88b106a63c220b9c5eb085e1334262828d0dba4c1a051c0a30bda21dc483817310be1234467417382e602840d380a30bda162c2e1843911f62ae40d488e9079206e6a0585928353241c0528531035243c20b9c0a1034e028c2f6858b0b8601c446081c90dae22820b4c2330b0203ec2459292814701c446080a10eb6028c0aec2dd1141028e000890700e202840d38755014616040f582c125aa312c75c8e810385028e05183ad09de4f9a051c0a10b1601c446080a3039a4e6c2e1414b9b9e2282051c0a10dae069a038c14b0b9a01c446e8907014622c406b88771eb20dc20a5c14b00e2241c05081a70b1623748368371075e170a089c5ed015b0d641b3407180e2028c1d6407180e2241a055c83f03d501c603885eb015623cc05688e9022605748f0887682bb490c1a9834f069604dc3148f632361044e03880a10eb6088c1198877052e091c92181cd0b860d4c13f83db07a6386a056c75b015a057448040ad8bd646ec1c28665015a21dc14b80a10b16170c31980710bd6069c3ad86d71142044c11c9115293e38347228fe082270b0c6f140ad80e208cc7e08f3d039a02840d3875b0e66443a038c0a1034e1d6c42f80ad11d2241c08981eb02d224040ff883f10ee07340388df682d3241c05688e90eb605762bd82a323ae21dc0e682248227044c0a5c5c71201044e2c08907014202b4474912d10be069c1c2875b03fe21dc11985ab00e2072c1a888910c06037c68294a4815b217c05081a7015a24046f58877015f379c85a8c48815b02840d3810f0e0d02ae05081a70156240448380ad10be07fc43b80a311623b9446e8d7d11d2131488781cd1f3d02b60558901014622c4050838509d20ce42e188dd20ea233a055c3850c6202ac33281128157028c458890701560a5c06b8876815702ac05188b10c6202840d3875b0bd202b4450832b27ca1b5a056c0ab014622c46bb8ec28157241c05588dd0b8e07ac7868370815702840d3885f015623a490e870681570f5c8f540a78b8e07aa051c0a1034e028c8cd885e81470d640509443034d024e4e689110102256a045c45b02e9020e2f584291b8a177a038c62b225a3414779406f99e2073416882b1066201b60538c1680d708cc15183ca800310f4000806f0efe01ac036807101421e4c1f484a28003020c0378001011605a43c3408b810601bc3c4808300de1cbc041806f00d64ddc3bc85c926521d42041c08300d601b403891e707d21132041c0a123ce1e72039cdeb04d1000621e80010eca01bc3ae91e70ee101be037807301061102039c93100d501be041800100de01cc04591cb0ed1022e0b48083087a01bc03991cb0fa9020e000843d0116020c3b287dd01263b9400887b48127020c21e87dd02ba022a041c08b02d2022c000807300da020c772876723661dc2045c5ed00d618bc21e808b107a1f62045c5ed00d6022c77280a71aba2004414807300da111c1dc83c923d6005a045c5ed00d60004057876303ae197c93a879100de01b48e091f30f79020e000843d00de01c43b191e90ec901ae041843d0fc200043ba806f00da05a441987591b1220548e0845280030004035878d087a1f8403680712386211a035c06b087a13a40008083887e2092035c0010f921154000c43d08f20004051808b087e1eac2e487512652208a000c0a3010618bc31c82c3012601ac0558001076a02b2000c0930106052c1a382370116000403990e9063a3da475183871e85052e0378073037202ac3178083058618e41da806b0146024c056c5dd099e3822055d317010501ae041809304720b0c31c862f00d602ac9a680331b5d02ae055806b009a012c13f8e9d075102ae04180a30a82024c039806d02e60d1c18e8d4b1a9e35142ed86551aa1024e04180010146028418e82c306a2052431c862f00e601b40388f291a760ed48648f2f015a3b440a58093009a338413f80ab10521e1c0e8823a829701c431782c30c7201cc79483b500d60d0c01b40ad80e201cc794806d1a76012c0a580ab0a722062051d2c50105022e04187d901161f5419c87d1236e1f72045d2050fb1020e041808b0626028a041c08b010602b418e806f00e601c47308f2919aa0d647b440ad811618e4041800100e601c40568353063a3ca43958ea306060e1c0e393351e8506e618e8e60815b01bc03981b9015a39820dcc07300e206e466a831d1e5106e60398f69015b0c7c1d6408b81060004039806d00e20dec04580ad0ef61e941ad8f311aae1f1414b8f4d04fa4fda056c0af011701bc056408380de022c04180ad8f6a42543d34083810614c404580af258e1e92045c0830a62000405080a3011602b2051c7b50f0a1e4a045c00101161cac04182e300de02bc3e2829707120d4c39a831f0e42395c0e393348117020c171806f00e2028c04587b500de01c41bd87a706c63932051c08305c601bc038810301460dec3d2835b1c99040e29892f2810701c4041810303721ed439a825306f61e941ad8f3284a70c7c79741b9820601c404192f303720c7479741b980e20dec3d383631e6502b63bf92f30ef502ae5278f2a810702b4000810304a602ac04185d50c5e194c2ee940319aa190c32281b91ec23aa42aa8f92810700042ed810304a602ac0568cd500da) (ReplayFast.packedGroup 6 0x322c92141698bda027c05780a1136226ac4ab835924860462057c157013e02bc0b485eb14fd05a608c80af0bda05a42f5897282d33a1c05785f70bd6017c2e48aba815f046404f82cf0bda02bc0b480010396257468992431fa60b441a986fb13e9072e02f831d0b9241bc4bd8cf900be25dc3a1897482d317b404f906f12d502be24e85ed00be18242fb906f20f9027e327809f00be0cbc408409f80be081c327832f0232027c9cf85e9137209a405783f9047502be02f800f0a0602ba04fc09f00be172408582691fd6042c134805f273e003c27c8e8112e649f41e489750a0625dc7628e7e82af042c13441418b92017a085c5cb00bd02be02f800f09f2081c4dc8d6d1375027e0e481190bd209a402f85ed273e0c64327809f20de25cc1fc8976813f081c02f8119273e0c64327823b07f226e2039d0010ea6160483f405f8282017c54481190ffa01cc49a809f0bda000450b82a902ad00069948000813f017c08c80af04d225fc14e81d1013d02be02f8a89015e17c4085815794ba33d41b3410b80e624d423280af80be2a2414f8118813f046402f8a892116490c12386f914b901ce039805f23362a22039ca5d021609a404f897f00e6285c161805f15121ff4057926b1bee2b240e681e31fc2443a085c0730b1609ca04fc07300be2a2408c81ff04e501ce02f8119151201cc14e8e0a80e70acc02f8de715922a241ad901b00e22b5c282823300e6017c544901b15ae193c90f407380be2a2408c9329264e07ac2fa93e280bf081c4e3805f126a042c4bf8157159201cc2c5810f1b0a027c50b41578232081c4e387fd02ae09a404f8a170dae01c40e6942b291e2afc1298ad682af081c4e3810b20de25fa085c10b15ae53641b8410b80be24d408c85370022297473981cb0cad017e085826900be297410389c70ffa005450b9489046614f42f69263039a05a4055410b80be297408c815715ae081c4e381dd0bd215ec50b8253157e0ce456785e708f1017e10389c702ae017c085811915ae077450b8253157e4e143cb8ace821711f44bf405f840e271c08c815715ae1ff4153908b039a017c62d911f157e236c03e80910462042c22483b926e6079a0abc1571a4a095a0abc16f026e05345678157203911f66b8826888f31b5c7a58ac8800f086c003445580f201ec8b9445385922982227c2a300d9113629992450ab240a2034c069237d111e74385f7014d1106a4c82d6887f14dc9de410d821a3bd221ec76d0c1110a699392c708f60d6c159838907161b5c80880e702fe0e1a1f4c31f058d0f4e54b83d30b922a4a1edc0eb08da0c8a1e9ca9707a60f6c54043e18bee15cc41f88b50b490f6e8ca8a9487a7172c548413b87aa04ea1e7c4c722090a4e93c80168003000414940f3800203ca175c00105d50f2e00090568783000482f43b58002388a1d9c0011851083e000820e8763000485c40b7800202da1d4c00120b10e560009396870f000497a436b80024ae21a1c00118410cc6000868c86570004385432780021a3a191c0010d250c4e00090408613000483242c18002418215dc12d00e10ade1ec8fe0851b297c17e84830b6a4d4a12ac49d1d12042c2fa81cd0575094e6d2810a844b4f8c0f541cba05607aa0e3c6492111070e2e588ec8353172c59241738a0232420aec503001d052e2e489da826309041228ed2821318cc317850e80bb028402e40a3826e4072038c0a102ba05cc47d80710146240413f83b90296241c08483d706e223740988eb28213052c05081a702120eb415a832280e301c4460814b10be04241d680a1034e3d6c64e88e882e7028c480827f0772052c42f80a1034e15ec483854d021623748eb8f1b187e23a20a5c0a3120215ec48380711182349447d814b11ba05cc474837125c6127c0f586090bea06a20aec1a70212360c1d6414b920e01c446080a31202349447d80a1034e04241d682b51aea042e24e827f07721c3466d86088213028c48085e900e223043188ff111f6052c42f80a31202042446e890701ae042c43b8131039a3a2c50c824a8297042455c88fb014624042f488dd0af64b1447990f10bce0294474410b8bd215ec13f83b906120dc2084c0711182028c48086c511f6028408493d107720f5c78d833911d2487426d4109920e028c48090f125aa029a051c001120e02840d387550296217c051815d05ae042c08486570cb2062c1b894e70c12164430584a1092e15dc136905882bb02842c585c3039a01c446082a7019a0eb4051875b27ce0572051c14b10be028c46e85eb0b1602840d385f5058249748d2858111e610742f082230386170c1198c9f0759070e47985910c22547428c414b814623742f5858b0142071c2c091e110ee170c0a585f50bc2088c84b824a8297028c46e8071118202848f088770386069c32b8531239e43c447d81c90295071e00089070142069c038875503d60b0462585731d72169496a8e810d66182a0e1c001120e028c46e817311d202840d384bb038607ac160883f24fa312c2b992070b4a074c1e08029056e19ba0e1c0a311ba05cc4748071118217ac30e8ff111f6189c1fe81a98bd649742ef89c911e505ce2f5890700e223043198ff111f605cc47990f125aa07ac0d484bb0a3210748198dfa8353241c03888c10bd618cc7f888fb0eb605cc87892d503d6)) (q (ReplayFast.packedGroup 6 0x9430f810929220dec1c08e0302ee176c128826d17562e745df8bf908e60ed2136c0e308ee13c45c18387170909460128bd309e22e1a0d9c31b0211050602180a9021606cc0a0804302160094318862f017e034c143828b096e157c2e68bb317b22f145e5859f289106ce08580250c5e18cc170940f04420c6c17785130abe2f645cf8bc50e2a2e3a0a0c0250c6218bc0a081b317662f645cf85cd042e167c5e293ff20b619dc9788b7e836718bc31981970abe524c1c04141804a4e3c5f48197070102a65a386e90abe2d74096817f0c6218bc2e6859f02162d240128b4d169607541da8b4108e6501c5ab4043808602a40858b4916a200945a681ed0b3e2d1c0be812d169607541da8b4108ce03bca0384b716ae157c2398b5c825b085c5a740a984a2010c0f6859f04da1ba42a6855f015204b408440a9804a19341cc86190c3e085c1858335028206cc07193d90cee19f482d86bd27fe2f145ca8bbb031602a20d9c025179e2e5c5db81b3170d09b631780430c66143c02f8251007a010c0f6810b004a04ac192833b04da2f842048bed17a22fdc5cd817d078109b6318861b0c6619441ef844b0bbd094602181ed02160094318863317462e9c136805f04a22eac2048ba907be112c22b8bad16c611c4335817d172509460128ba301c616cc1928ba1048a12545c142458c5e18cc095850e808709440f6859f02160094318863300be09f40218b5b01bb2f5c5fe840917ea0f7c22b8b6d17ce075410b8bc28087017c01286310c660a745a68b5116aa09b402d840716a60f7c225845708722d5c5a0847100860374122891d02fa2d1a14ec05f004a18c43198415081e2fc45e983df08ae10e45b582450e2109f65a48bab081e2ec2128c10b08fe017c1288b4904a72ec420a913d175109460f6863100be16cc2d6847f0b3e18cc128825309660f7c077827d050700945a6841517a1094e32882531f6509f61348415169607545a0427396ea07540014269977a07545b44253a80e194430d85de84a300940f685ad0b66167c5ad8bd717de301c5e1805501c609b495981d50d921b2c5b6870101de501c9f5924b17fe2fd421c83a108ea107c1a183270a2a30140bb90d4846f3ae40f541ed8c6250f20a0c02502562d0c5bb8b7516f21cfc5b8410b843a042c5ef8b4f0c6218cc31a82ed18fa10e40a0804102af08f4388410b969e00fc0858beb004a2f343178633042200140ab805f082a2f9c800850b17c6157c23a8be9173205fc1d941578c62186c30c862f0e6d042e04f8b4f17c20366204805e813f18c431783aa804b055c10f805f04a61054012865101b23ecc9f59001046e0a9c0f6845d08fe521c30f8251112218bc085842d06f6027a11bc0250ca2400406c8fb327d611747f686310c6a010411b4253804a194406c8fb327d6087c5ef40d98c6218cc1ef821f17be017c0128c0f043e104c5f24025843e2f8410f805f081a2f9402f8409043e03640f69415004a4eec21c871102832f7c22b8b66821718bc9b640d9843608f406c810b02823fb480091471a4e00842cf823716822d245a98b5723f210e410a827116962d7c959938d0d9108de0a09147046e3fb4010803301e2194410f8215181e52847d9809902be15345cc80f10c32187c3178b910e960e141908c7b230e0c0c95e8129171108de01f803d1751050607881ed0c9a18bc319821f282a0a0c12991208217042c10f8be48217017c318862f043e08540a085cc81b308dc11e807d01b209a413e81ed0ca23ecc9dd871681b3036410f810b169e017c30d8651263e400413885de821701f431886330ca20f7c7d98be081b301f402f86310c6619441f5815701b21024206826917e62ebc10a83df08c242f433b905b0bb6042a134c27d03da1934317863301e2087c157941504a7120c1df94bb072e143c8bd812c846f08dc121821f179108de10f8ba483db194403c861b00f61792085cbc102164acc6014157843e2d3a0a0c59f169e00145d280e5081a42f45f086770b5a416c9598bea823310e43ef410b9782300c2d08bfa815f2f942068be0813f4af45ee405f815e017c04f8d5c815f0284057810b0282270a085c0af0282046402f810b150a055c86787f502d3028416e410b821609a408c80af03da050452c82c302d241bc84d897b06a646e20f6cc5d02d302bc0a08ad282af017c057945102320b84057814101e62b1208cc141015e284c0b48a85014210a44e1406b87e2119403540af82ae05a408c85f7015e02844d893290cb2268c1a9932d1931055e0ab81190bee02bc11e883f1d72196432b81cf031607b4305805904ee072c1ed8001208a07ea0b4c05f013e1fca057c10b04d2094c3c0823702d2095c08c80af0bee182c625907705320f841af90450645095e2b9802923b213b4963425384d23a0411bc1690142255c0f0811882d3017c0b48661065e33fc08c41cb8bee19643048657031607b43058277072905a64b5810b04d20284a2940af8ae617dc2d1847725a9027e08c80a1013e193c02f862f2231027e057809f136205a414b85ed12ad05a62f680af12ae027c4d88253214e02bc4ab89b902d2072c161805f0c7218bc1a5834d044608dc2e98137100a12ec1f3890d1d86146c4de4253813e02bc4d882530caa3a1a129c0af013e490c4d841cb813e02bc4d885ed12ae) (q (ReplayFast.packedGroup 6 0x26cc4ee85c92652276a085c257085104260848177021629ac0548a9f2332250a085c0a90212042c0bb8a4900222492085c177021202a40bd891f128a042c1bd8359087e15047b7833310a9042e084817702f6247c1ac80a9087e15040858f6f00be39a489f849f259105ee0cf838b00be127c21e4177814208ec054810903ae2a648cd893c825717a49e941098256042458f80a915320284000823a825704ac0848177015205ec54f85c91ce62a72084c12b021228a405089a701522814517819f203638c41a9895f23720e341588291035905ee0cf904c82ef04ac08480a9154228c41ad901b164104ae08489430142243c48b80a900022492084c1090256251431c810b05863a5a095c353021202a4492817b0256490c484412b804a0ddc1ba835301521dac16191d519ae3f8c00e80331ff2312c4a04109804a05ec05482c3021204ac55087d712da07dc1a9837506ee475466b8fe3003a00cc7fc8c4b153904ae161812b164218e40fe802502f604ac084898f103602a4161835306ea0ddc8ea8cd71fc600740198ff918962c72095c17b02120b0c0bb812b1b1a113a0fbc2c3069a325431c81f6825726542c5812a82ef067c0bb8995132218e41c58353063a356c3a4899303ea33f20fec34d192a07de18e8304821302a40508109047638c44d941b3a3fa017a084c0a9036641bc0848e3103c23af458d41b3954238c4590417b81522a7c58f8943033e1b9476b805e82ef067c88b932c8257172c4c8410b863a2512084c5cb153503ae0128fe88153042405480a10d2a042c0958177219e017c00784f9036603ac2c5817a81d702a434a810b02ee06cc0758a6b2016043c4a141b3821605dc867805f0152003c27c8695036603ac0f6893d193a075a0f6c05f093e003c0efc4f91cfd03ae86780eb002d06ce648822915fa40c20bdc9431606482c59241778152042c34a88f111d60eb400888548257243c4d6823b00222772085c1c901510426085810929b223ca085c945021629b459080111655042e0849405015104264ca80a113be02a408481dd164d04260e8883f211607ac5608a6c8153028405489df146204ac5938e590152042408589451eb62c849918e730022195c0f5902b14d9050605089df025b41bc4ca4109815202844ef894502122c12095c0a911e6017c05485c703d604ac57680a113be25140968b2125c204f6582810f13f104b6971810a825702a409580af164104ae0548945021604ac4ca80710b0a2c14a78805e825702a4038832d1389042e0548b2a8213315c51840e39846017a057d3dd00bd02a600780a90a12140c46f80a9097a003c27c8509015e315442a40af8142069a054c05f014202a486780af139e359c2e589d8815f02a405780e301d6003c27c85cb28aa24fa075d0cf15fe17145818e731601038e05780a9219e017c06e83cd1605037602f81df001d02be05490cf014208ec49e8a2918ae005a054c8eb0a6e017c00784f9206223c204fc589006208e41648453071e34da032c41100bd010e205805e804b017c032809f008618c4317863301522d645a5802516a60f7c21c80af169217340d7859f27fa07543648b410e024fac8fd8b5516ae11ac09e40af81524fe2012c0a927f2010c0548b59080a2d54318862f0b9a16b45af846f0b3e10445ad806501d6027c5a5802504422d2412280af070d02a602180a901ba08745f240dd8c6218bc02185cd0b3e027c5e08025281a019406e8bae8153019404f86310c66104c20680a9177a2efc1ef93eb122a080421c8b6517422f1c13786070d8d02a62068413015208745ef8633122a2f82054c06504d6105c209809f00860094318862f0442173407180a917522ec49f58201229609145b18bb517662e0c23781890cd5038e2cf8025281a037615593fe80cb027c02180250c6218bc3198bd5169a2edca0680650cee416c02f8413081a2f445e98915040217345d194012759019601280dd00ca00ec5bb40dd804a4dd45e886310c66194420683df17a64fac7d940af968a05ec5a3409f83da04b402185b3042e027a054d411175d027e057805e8087010c08580250c6218bc02f809f0b9a167c0548b4d16b62d240718b53080e2d5423f85ad0b662d7c5a593ff03aa1b245a0870101de501c25980dd16ad038e5a48b5b004a2d3431886330ca20f7c22b8439242a09945a093ed183212ac256868727e21b2c06a93ff05162d2a054c6310c5e042c04f85cd0b3e017c054847f04a618c4317810b013e17342cf80a908fe44f402f809f0c6218bc08585cd0b3e02a42d685b301c6105430d8651050609a4a0385de81c711fc0128bd7180e2f0c0fe81d50d922db438080ef280e4fac2598bff17ea037621c8cea8153017c01286310c6609f414e80dc813f18c431785cd013e050429880a9021600942cf80e3174a2e645e6832517d600f4070817f04de050c1d840e3804a085c12280e317462e5c5ed8bb7170e11eca0082c081c70154071810917262ed45d0817f08f6083c888836a8213042423d8473178e30040ea940716dd04260718109172a2e040c483868213038c0bf8387178e2e1413782c0813f050402180a90216009424191330676120c8998651051e342c2cf80250c5e18cc31a809f0b5e142c0d98109025645ec0fb80ef243a2ddc1398b728213120c899859f051e) (ReplayFast.packedGroup 6 0xc1497f865b060a0c64037835306b628f459e812d1cde07aa18cc30500de0e14695431795ee0bbc0578b3085df0c14557820713da0bbc6c2801514790c364fc805e860b0c1448080a113da0bbc1868b1302f630ea186cd8906090bbe0ef82ee860b0e140ef8b311242358c27c91f11ae5077e18c814b155e0d64050944313d9052e0508305029601c41868a3d062e077c7f389ed20a629e441d842f23b6133419491730382088c983924f22810c3618281df20a61e5c53c43058cc602a40ef830d00e1077e0a58b3103be0c620a5d1e1014227b457b807106420c1408c8b31167a0a9c19683931eba0d4c849814b026e01f46e8852c864304645988af7167a12742628d731cfd0c161828a7886334b1453c430d870a53340fec1c9155d077e0ef81fd1201077e0ef90351479077e41d81df02d107f64cd81df155e28f405089ed1c3a422a0efc99b066e0c444f682b52116077c5578a0903fa0e220efcaf7167a12740ef8f568617402c53c43059076053411984e9069e4a6c7a7916685df253c08789011b122c4a173c0a113d9021e32f80870ad9071e7bd8f750a2e3972043c087038d0b76354805e85b7017c0109149038d0b662848503073e4a4214dc17d0535015e2e08858804b009402b42c1804a3482155c02528bd0aa6012925e8543009433f429f804a3fe214ec02525d10a4e0128b60851f009462f428b804a16da143c02525ed0a0e0128df084fb00949324273804a456a136c0251c91071601281c484d30094913425b804a096a132c025200509860128ff284af00943294253804a18b2128d09303ad091688a823a846f5434a8f4225804a3fc20fec23f198907be282936502ea38fc937928b25b6189c368804d221605bc2f294bd0ad208e435141db804a387c7d541c3804a022c7f8419d865a1ad20a7d169032a14140974119804a49c204bc6850231021629f814f03b501be04285cb00de025c54f806f012e2a6c04281730b922a720b9d19500bd01be0378085033a05cc8678c8925d6005a0b9c173010a017c2e488ef1846070a0cec1731ea6017a037c08500de003c28182d902e6017c7a988de82e70214037817305b2234c01280850cc244620bbd08900bd05ce01280850cc244645758173001e06742864173804a021433090cf2232234a04bc1730142025c0fe89d8812f028404b414b82e20cfc130409782e602144ee80970bee052a04bc173010a052c0f78173012e269c04289dd063a312c042863902e60d4c1ac87491359025e050817313ba025c8bc8958812f02840b98097135a277411e932905cd025e1708385012e05dc314869d0bea4c9a0bbc2330bda0d2c701825d051e19a204bc09705920b2c170838502ee0d8421b409780de025c170838520720a8487a417783c643fa0b9c173021605da0b9c085044a08dc9bb8245063e05dc02f8085163e150437284ff1f2e141c0b98b02848b089411b817704a2091414b906d039a02149bb805f04a6095c80791830109095e03783b9078a0f1c5718ca51309094e2fb927d078e0a4a128c085063e4ddc2838e9d0a820ee42e4805f24fa2c7437782da848b02141128177046e4ddc18f838d0712183c30580e906ba0d7c32a85fb20da074c1d88541196908de1128a2f010a45ac11b8e73145108de042882b0b9214c451792d5145905de0fe817700022c920bbc0850b9605dc5154225810a070c112906f10d908963a3806f047a08944698097061a0eb43be81cd0dae0aa444b4225844a21b2114d27f00bd0896042893111d623c424e81a99d9e017a0bbc1fd00de05dc4c881a914d208761ac9442835301bc40f82a882ef05dc0d4829703fa2c6c10e8b230bee3a248568656843b172404241fd8b9602120d4c1a9010905de04285cb010a4ddc476412d841618ec1618d1e810b017c0bb8b271656021457683af0142277c0bb812d164d07de1e2805e82ef2cac0428aed0283017c24d85c7046d02165958141164e15ec03785ef104e07f42ce8083039a07dc53680a9043a1994042822514621b5c0bb42258586528c1a594d7069908760a08b270d8a2c8410bc5c70403017c97181ea83ef050459385ef0af607f42ce81cd03ed07f60a08b2707ae2c141dc900f00bd050603791e1028107de050908b13bd05de05089de827b17d42fb82248153009488c406f83ee05dc0378a3116560004054406f83ee25140bb813d15da01bc5828d7902130f0c02f406f83ee02a44a28177233629b45958109164e01bc22389948397126c02f410983ee02a44a28177233629b45958827039604240ff8995058637dc93581e3297904f60fb8b2b104e25140bb80a90396042409e85051a02527c9708031058a081459381ff132a1b84835413d80be07dc4a2813d02ed07de10080a9039604249bb81f7145e245c32f81770b9628ac0ff805f253e07f44af42018152072c084937703ee28bc32f829712be172c51585c900be28b461181fd81d6286a0fbc109039605dc15981f71286379c5818f370666188c46641f7815200040bbc0a1039604244ef937702ed05ee27e805e815302a405089b303960424550850902f5072e03881c311e2028405481a7116e072c0008896839704240388d9f11be215405081a71af206b61e3805e82f717240548a9d0fa6042432f85cb25122a7c54d8a051b9e072a0bbc9a70152))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c40582230cb217d49c38029055b06b49684249814200240c7921d29220a440ce836d06de0d4c17981c10cc6196c32c85310bea17dc04981eb021e4a9ca728329126d0706004818f01424874a6c86e7102e24ec1668291055a0bcc0e0819d22ce0c642fa928d15d2072c1f3921b04464e1c0f341c18012063c050921d29b21b9c4eb893b059a0a443318a6705b60594126824903a207041928ff685b7063c0508009212a072409f42498dce0924126822303a24e1c01442cd814200240c7949124390a96284800e831f0724091c1750cc6048c2b680ef0232089422c809d0042007400f80a122be05bc0049221299a1d041a9818f059a0b6c3fc82bb054a17241c1814d0b9618fc1d082530ae2104447f8c4b11f91046052858e85b7457c197850e829f49bc0b4413593e6072c4e641238cc601a411280710cc604640ba832f001e40bc043855f013a499c16d400982c6198c09a856d082605748b493bb0576048c0158008826b10449f09365029e04d2209c32d08230574038440f9f26145c731440d88ae05b2205cfd9166d10261968070880f2cb46f98aaa880b48b412e84b687f30bbc270433781420cdc1f7c9cd20de260a1f4c3870ff50e7e29b83ad18f1024e035839f0126273409c89b712b624441f4921b088a10741f78d0907e70bbc0f743ef939a04244eb43e98cc632821cfc139136e058e2f58224827301ac4ad89f3248601ac4ad89f3052e04e4049824904460d4c1ac835b135e48444d4413993e601ac4ad829707d204dc488839f027226bc1f785eb027a088c12481630e4d0fbe99389a90586474492143e980d6256c4f983e91d0e0fb64f985f50bee07ac1c7800a87d327cc035895b052e0fa485189ae87d30fa40d387a307d6275c04f823e87d714e492243e981ea08ec488806b1c62256a1cfc38f073d0f8693e81ea80bf106402f43db8836017a1eac3ed00bd0f3e1f7805e879b101402f43c7892e017a1e2c40d00bd0f0e207805e8783104c02f43bf882a017a1dec3bd00bd0eee24f805e876b101c02f43b3882e017a1d7c3f300bd0eb627f805e8757140402f43a18a2a133a1bec51506f901be294806e873f14ac03743998a5a01ba1cac52f00dd0e3e217806e870f10cc0374147828e01ba0a8c15100dd0dde292806e86cf10d403743018a7e01ba0a6c14d00dd08ae265806e83830344115415b8382056a095d41f025503eea1880fa85d317ac21842a387aa0f3a13bc63907d1093e2f683f0834308f40d0422b818e0c020adc20502b507f622a915283174a0c80340a58b161b8a042d41f054501ae4f9806b031600a42f6822b010a160402f824f139a0294772842f085618244d7849127ce12e423081fd13520134174408580d600a411e879f03d615cc2fb8eb90b4a4b5432c80850c1508ae0c58277014a08aa13bc5ed00d600a44e6824f00bd062e13b806f0bda062c2fb81eb234a107468c42778bea062e75a806e814b17d42fb925d03d5021613b818b06ce0e52035c5c7010a17c40354085935e0214447837713e502160528085139a27cc4eb8e910475029604289cd070e08ec4f9849d071e14dc052438f870e08ec4f989af002224421c3c085139a27cc3d1805f093615ec6278071297a4dac98e4377936e4a840534085a3c224443d189f3054626bc0428011047502168f087a3054626bc2bd8c53111e02144db8db100dd02162f5842f0e3a10ac879808486eb08ec29b89f304764b540f5858106ea01bc262930686eb412c02f42018bd60804037853518663f1a100c42504010dc611d832113e50dae24e89cc86cf0d4c1ac9327135e4cb44d440fd841603f21abc3b9106a017a1a8c1e103d50ae69b280708483074474385f505724f8a11fc505293d04c612081311a7a08fc69f413182623c92047d1a503d502160478085006d02b60568922869b242c0cf8970868f017c68389f7077627ea19fcea10c923b02120ced31a66090476a433b9b0a258a128c25104750ce66d48f9e8463027c04a8451046105ae1a982c306a20e2409b892b10c205aa19bd28700bd0cd614b8329a53e017a192c5c700510c8e8378028863319641a9831886430f3402f4319833a01c218bcc9100bd0c2e1a38cd4860b311c03742ef898a01ba173c2c304a50a0e129934b0b564c942d5823305050a56806893884d309a414f4281a3d601ba118d35f26e507f62f98461210a1172047c2310ffd021600e85f3085e4d8c04288d5011e47b20f7c52700dd077e345806e83870a541ab41538b1607ba043c00f00be49bc0e186b50ff2160c04382812289052e3318dbd28e21ad2014c153060a00a453c81fd147a483c18281df155e052c97f41df929e0b9c0ef8b13021e00a418541df80e2253c0148a7903be45b403741df9b12054e0148a7902a601bc0ef916d129d077e5988153226e01ba0a9c02914f22cc40ef894f00222cf2014c305155e00a425e84c1162601bc0a9831680530c145578015147a0c6403782ef166214dc32b85f5014227b418b944b00510c66190894f0a720c644cd8305155e146432b865b083a17d41a9901d026e0d3c1a682230c52177c2f5890115ee0cb436f83e686430c14557814b25fe01bc051c0a302dd0c6605089ed060a2abc00a8a3d05660c6419094d912010c860378b311bf617d434e85711aa90c667728316860b) (ReplayFast.packedGroup 6 0x4ec16b410795d2281c1f5902880bf0ebc02f410596324d04084900c81ff236c30440fb86ce08dc15140df98da31ac0218c66819b0ca4055c7ef078a01267c28e5f0a2e3dfa012c59b009217240124049809e028432785f31b3a1b3a012c21104ee013c15f831f0b36084413b8049009e028431c873d004a44c477594131b3501260508049042209dc0ec86e1272a06dc1468460811312bc21c8f9901e2034c0ab82ae80df0c04037406d8b2e39fa025c06d21ea1df410c82bb00da1df402582c323aa05c407f81e3015501b60258233265a17b40b8807d00da4094066809501120ce4a58829102d503360b8804b00da0b0c8ea80ab01fe0aea055c2c323aa08cc7128d410bda0fc4880810500ce037c134406d8bda0fc402580ab00660b0c8ea8107003a01b42f683f1053e1732055c23302e202ac04f8f3d0bb102ae0b882c304664cb417885ed05064404044821f2961012e09180fb245a05c403682330bda0fc40148151019a52c40e6804b1e7a3bcc30180aa82a3048c07d825d06a608cc63286291b2606aa091c0fb0efa43d48d6819304320aea07dc171225208cc1a582c9059646f47168489069e17b41f8812301f605441e4809506c10f2604d80210f2903ee119834b059646f47168489069e17b407d93cb1fee0e3ca58412384660d2c165834f1c5a02f404493cb06ce3bca042c93b079224da036c36d059e01ac042806d0c4a048a1abc2d5039a0d5c13f440b871e1172204c32d03810fae574810f126d0f9e7b280d91ecd0f764d083bb13310e0e05089a9258e26da1bac031059206f40dd889127950dae4db83fd21b604e21b2c3b319590c460e28220853b3ddc65880d91f01051605081448487024c0a48a7d156a05bc09b81b12272290c61e831113e502064d08afb0102057c4248c490dae2c644838a4326ca38fc18d84c9098e0ee46a98d31037252fc014422b845600a483789a08457268414e8955029208ac53e807d2116090c7aa909c853b0a7455a8b3715f626840af80812852236c2578c1d24360efc617429d95f6268414e895501020d94a14840911b612bc6a64365934200a41b28a7d002a0f9a1b2c9a1056335c4014429d829229f44d0829d005207741158a432116090c405429d829229f46b889a08457052453e8b3715f6165c84593f30891089653e890703624d9468482ee840327cc4ad820129be26da100c9f302c608ec158820113ad053640593e7044604f20a4c08d0bd2028a09dc923021e299a091c57b05063efc67840a786ca08ea051c14d0146029c0b7813707d5028e0b7808d0146073409d926f0af616741ee942b029a05241c140a38142028c112816f026e053429c8615045608ea051c0a32376023433292e100e1028e0a6808d24de4d0c051816f029215ec1c140a3803a0f745be94c70b390236046829d0a72028a046c123011a2b920a2d11513e502360b7814524de1734609808d02e90d961b589f28563081c1ba4123829a048c872836482470284091814d05b600a415882c31a12374c1fec9a906b626da091c01502450d261a4856a87cf373c52143a19d0e09042fb81ea870700dc11c8eeb0bca12243ca436f86a227ca1b2d10702990d5605089b686933b848c442db82e20b6c4b889a1029a342475a835306b617dc4b1812d03d50b6e00a812305b50c1685b802885b70b6c00a94cd00e10b6e332817113320ff40b880a9130626642cb80a9060a05348dd80a7097e05c44c18971069210743fd82da869345844cc430582e2260c4b885e90e460b6e0b8802905b6258c08582e78142256a16dc17113320b0c16d912f05390b6e0b88029134226341e48eb903d618ec2c082e709764c0426a40a782e2263405089d716320b6c0f58305044a0f4c14b80a70052074436b8a27058634740b892431319029e05382db82e2263458c85f705b6089474383d2860b16040a680170a6a16f40a68fd9002d0b6e00b8e7d02990af62fa85f7083a023a0a6c14d02dd09564b18a43146e283c12a8a1c853b49bc0a682ef0732114c9b08367269908ae09b90a9029907c603a94e882e308ac1a981f102e108ae8dc829d057a01ac1588171023235d42f6802306921df20b8c17104660d3a0b8c3531a1205c414e81190046024416d830500de08ac1b242db853a04644b2429d85b605341198613053a0d3c03d8387090a199216dc36f05b608cc8ea834f0c520d4c34e8b370bea0d5216dc46500520dbc2f6823323aa0fc41a7813d0c520af41618353091601ac1aa82da86df0dbc59b85ed046604f475a436f826e3f44716841d23950db6050806a8653103c7c442db9552042c51b42cd829a4542147c581166e102c20e83fd0bbd092606880c1018e471a0f8cd09029907060018070814b3df406c8f86810f029446840038b9605742e4832f0126000c93787f90d6a0a3c0b4808702de0f7c84c81a5031f07046dc4003801e13e42e4832f0126000c6dc818f03e2349c0e0cdbb01b230aa0c7c3c11855000e19780930b92003c27c92291b76000c0f8813f878a30aa001c32f0126003c1c2854d0abe43646e18d951856000c06d817f2a0a4f02049c18f0012198c049832f0b920a94050839711ae411a049c0a1049207044d7818f014200240e4813f06c6436c04941c1838209240c7810f1246063c0508009243a536437381c9027e)) (q (ReplayFast.packedGroup 6 0x18940508385021200a484d8dfb075a358c0d4835302fa0f741dd834b1086467411180b7048d0176030811100160524896811907b2160404f845500b9046600584e3050212ec08c4123801608ec4cc81d125a216441dc861109c60a0408cc62b0a72324a088c109002a044446d81a8822302840148def047501767f08ef304a5005600a805d0bda01842e38029014204444f9919d211629f2088c0a100c2171c0148111064208ea088c32103ae35c44cc40ff875a155a02ec05d11b6018400580ff05de044405ac3f3267e02d2088c00b00c2017418a80ff021218ec03d8169041652d416381111e22077a088c2ef02aa138c889817481ff017418a84af01fd04262e38060820f0bbc143807726a2077a07fc539046a3e4a02ec0610b8e3c6402e800b00c23c64105831501fe52d431d82c7001a0dcc1a286e081ff00a407f899907ba06a207fc0a120de0dc2079caf1143a40d453140d783522bc2051c0a3001502b611589f2814f0bbc1c780b50121028e8f285cc80c30184005812b0b9902461c783f280c3002c03083ff01224ee446d84af00c20ffc048832d03d60ebc7c0409183d6070428894fd095e236c1d78fc280c3002c030809105461732048d51f0b99023e1dc83e080c3002c26383a700c2023c28892ac811f0e9c00584c7065a01841b382350a723ee404781ea80c301840e0408f875e3e1203fc5371331011e06790208017011c03f80a10016275c056800b13ae08ec79c81490a6e3a344888657014e11341f6407f801602844eb84bd011e26bc03f8029040227340bd8d6480ff028400589af00fe011c0ee85e9029a26a2047c00b06d902162fa85f7011d002e042800b01ae028c0eb813b2412299a005c0470016501406b80850122005c4a58c57146d0246005807f046617b409e8dfa8017002c06b80911331002e00581d10052073407980d7010a09fc1dc81aa81e7035c03f8217002d002e07f80d7010a01fc02380f3002e24ec7398dfb03d617d45608581144e0acc16a8107001610747ec838e820f021406b82cf00fe068408391b3252a092a079c0851892035c4a586d701e503fe05180d703ae299c042813b2411035e0238119008e035c90180470126028c1868a6681af011c049833b008e198c04980a301ae205c5338a27056601c416a81d1033a34bc18c802906a6459c2fa8d0907d1035e02380ad81260c32051c2b501460b4c042804701264fba051c085032601fc008893a81230214167898d0dce4822042c08502e20244023811903ae0a9c038832d25d60e4a048c08523c2021403f80470232024401482a7047a0e14764815703ce0f7c46d84af0c1e0cb40e78eb701ce1b4c63183928123011c08c807f23c20794621809104fe03fc8fa8cd2810b011c0428d2501460ad403f808502be011c1c285e903ba035c1dd810906ae0eac08880ad0aae15740e6817f215e09fc1dc83da821301fc0a68a2681af053451b40ada116028e03f814914ce075c1d583bb2626155a042c157011a011c04284090392052a042c08d005207444b4898d0326266203fc07f015a028c0428b371632011c90482f319c601c2056cb1914fa02140c98b36810b01fc0b1804680ff01fc0238119166e02140ee80d7148640d453e4085808e2c6457d807f02320c1459b407f96322bec05089f3021201fc53e82b5010a00a48ce82d0810b2c6457d80a113e6042403f8a7d008e07745218363067901fe0a48d7912a9017e050919c808f011c02f8b1901ea3134186405f80be01fc4b8819b008e24ac1e98d791bd631241dc93e5005101fe0cd82cf008e017c430900b0096294a02fc047033602b402f804b0245017e056805f008e066c0b5802900fe31240dc85eb010905ae2f4807f808e02b40cd805f18921dcc48587271fa605ac14b924302fa088c126835d088204f403f83cb09263a220abd06d005102b602f804703360b3c0e680ad02ae00a40e886e70619055e023819b039a02b4167827f0772111c0c640ad8336011c02585ed015a066c02f810f186a0ee413f815680bf017c0cd80471276012c4c681ff036d017e0cd82cf00be299a0cdc3550142011c09c853100d6256c96a92c703d626a492194df06a626bc71380708243028409c41058532066c1c6405f87a6011c49d919b13ad011e050812105b6011c4b4895b022e510a023c04702420b6c08281c314ce07640f581cb021205ec02f41d9864a05ec6b641c380d608740e140478386048416d8047139a087453141c382420b6c082897114a602844db908b039a17b40b78137213a088c12f813d0f8d04860a48121008e2a3408283550283294c84581d1028200a20dbc447005104860a48105008e0a5c1c48359066a298a023c105036e02848f08047136e537c4ad4047836e0764090908b039a09fc1dc900b008e162c15a91e1020a070ca6f93472019070e4b881c30d863312090c1b723c217ac01481e303a226344b88121035a163a0f1d08b036d07668f081b7020a0f4ca6f898c836f028408291e1014625a40518a53135e0d442f581b6814717ac051410581ea2ad40a48a7d0362076457d900b00e2090c08241d994fa0ad48f08cc521164d144d041b784820c920d5cd79061e40320c9d03501e505ae6f980f282af06b40144151871e1fec2bd85e50512167420584632492028c1724123a116) (q (ReplayFast.packedGroup 6 0x82c25788db233a3c7c22481d50c1d01760048015001a00a400582ef00ba012c05083ef015e024411d405d8142017400582ef0052017c4d7911512d1017e02e800b05de138c1dc800d002a0044014859506b2196c46d805f1fbe01fa02ec015001a00a400588db01ae07dc071844303d610742f680b480b740041f940158016002400a804b011a028402d850500ba21da02dc00d0052002c02e89a11306256c485805b039607dc19b844907f218440b290d680bb003400880290102017202dc00d0052260c0fb91ee802b028400a8011005201c402d835900d6017403e890a80e30044006806d92b604d47ef89f280d700a405b800a80b70034014896914c607dc9684015801601ac036801101ea004400680292336298c53e81f70396182422185ed0579004600480150096294c02d892b001a0044546405b8016005402d806da51601c202dc009001a2a340578aa8802b00a4004810912e100360068009002a021402d8fd509e5016e036805b012a023c485409580da0054047839f1331023e0508323011d0216050800900160214025808f05de00540148091012a028e1d68d62812b00a4005805b002a0bbc00480850096023c04891150699024600591151331023e00a805b001208ec488839f136d02160058015014e01b600480150cca1c3c005401580da002400a804b0be6023c03cc4c10a72146420e80851d6901b600580910a624b9400480150096002c03c92a9014201b4177838f073101b602d80150012012c03580f301ea016c0048015009600a4298806b011e03cc03c806d0be641b408281cd017212441e38869018a088c13190fb012a0a4405140f3801224ac8b68a52814700240258389257a4bec0388dd50145031600480150096016c014806b001a0314260901d0216196c1ae84f6818b00244958c9f14a502e600480150096023c03691490be608f42a6800d0c1e098475f829b1f49023e0048225001501e600a800b0ac21c3a036d12d00150056050800b001a002403885051a02023c00a802d00f2006c03a80b9018a031c0f982af07f604c200ac00b00e208fc018801f011e141402d800901fa26dc09c801501fe14c4079865700da17d431381fc81fb0c8c047c00b00e214144ad878f047e00c400f800b001225c402d890b0052042c4b1919b12d201b431382ef1d6a17d40fe406d801600a426f826d011d016e046805b01fa028403640fd80b60db2053c091014e123c17440f781ee1a6202dc05b01fa47841588359134219642f580851a120e3a07ed1e1011a25a4046805b005229f42f583a080b702340048a53005247846b88970801b016c006808d022203f4090411180124af432d40fd80b6044c32b85f50221016e089800d001614c407e805b0a720fcc0ef807b028e422c0e68387290e060c88f822d03e103f608c80fd02430ebc0f54119801a023400492bd1162046484d81d682330034089928b001503f6006808d0226046453185ed01fa29f42fa8228823300348f081138052016c8378112822f196c298853903bd044e004800d011a016c005811712d2196c29885392702077a02dc05b014201ac4ad405b81420034005802900b602de0a9807080db08044d7405b801a02344d78009136e0d6400580b700510056004836a80230024005916d05de138402d84f900da2aa2006c009001a012c0148011014201ac07a919b14fa042c4ff80150cb2312c2fa81eb022317b407e4015805204141ae835f002a01c4105859f063600140da83cf062503d6004804b0226248a008c0090096002c4958ab50022294a02dc2b9001500360068029001203d402d80810213028483789b681030284014808120de2442040c02900e204240e881ff010208aa084c35900120d4c1fe89af1c4e0dba02dc00901ea0d4c0148971022e2684485835d06be0d6c4b180a112b604b400ac05b03d60fdc1fa801481ff00a40058d090cb60bbc2989115024103d6014800b00ba342484d82ef0572266202ec00b01ea342402e40f58012002c9218d0905de44541aa405d85de0512006c05d001902de684909b05de091202ec0b7079a11ac02e805b0bd600a4004858f0aea03d44b889a112160d741af80fe81eb00a493e81eb0b2a0024837805f01420ff44db8d2d01f903ce00480a1136e0d644d740b780ba00a405b89a120de03d205bc02900ba002405b83bd00b603cc4b8890b06ba0d7c1e780ff802a0b9a079c00900523ae4304906f03d617d432a85eb01fa0e0a05bc0290b1e165402f86110bd6182432a8085083a14641c7405d80ba003203ec3d10715017602e800b00120d6449581b100230044554916d00c30bbc15c405d8012012c050806b00b600a4529892306ba0f3c1ea835f14fa005683681cf03a60414a0d83a8801b342400590db012100260058009002a01740068061194628da030c53901fe0eec9c28a4280bb003429c805d14fa075c1dd80fe801b0184005800d00fa044205ac2ef016901f6030832500ba005405b80f311b607dc224859500fa073462d40b780c2002c006c00d014d0176030800b0292017405b85f31e3217cc2c08233269616ac0c58f3d244a3bcc118828b1c8102de02e80610b0216ac9c185f5049e002c0a48f9f0016195c32c853906a60bbc1b391b91c3e3bca04fc1a9166d017603080a100ba048c192405d80ba) (ReplayFast.packedGroup 6 0xf600184671e8a00f412e8f6a807b462c01b800504d6016406b832b0cee32c46df92f11d4900de10880198012000c01b81f50442172400c8401018e034c0608072803300242e580c51dba32c401e801900fa141c0bb83df00ea3a92039c0d1055e17b40394075887232c47c48f81074611c407084a700c5006676e8037035e07d401482210012000c03e80c520023e0428385cb196205dc36883df1a9a10e43889171047a19dc0c2905b00323e5201bc00500123b7403e80c50a0e32c402a863f042a17242e58f45233e4f6433b86790dfe1a1406e8f8102ee1b6c1ef9437087230646a68075009a1b4401b8f89073a11c421040dda49a400406582931f2a3e24104828505ea09bc8d58e15030e3daa062c0090b923e4406e80c51961037606e8f9081af05f4752407d80fa3e4406b80dd9f020f0c65840d7996200a403e8f91018b0efc9148f76816f116c12b407d801202dc06280d70cbe15b403e815f0a9a3a9405085cb0db650dc1ef90b123c238549e48edd291a32c203ec009018a00a432f807d0ad9035e01480d71eee02dc6df80a102f248a47c040d7818a02dc6df80a10006002498481a71906172c2e4808711ae3a1c16c40978012038401d85cb00c60f7c04b8678818b143405bc009000600a405b8f810a063a94062815f075e4202062ccb11d4a03846df803b09a2031473180f90d31031675284d1196203846df803b266603dc70a40b981d6021a05bc0092002140c8aa872d1f25028e00484f90c920cfc63680d91d3d016e8a5805a813f48a4a554093867e0022036c0090a06450a010ca030011000600480210b9617240008a25144605cc51040018012008405085cb0b9201b40008b110006042c1e940018006002401080a10b920004036c00307a626944ea932913a5000600083d28043002405080210cbe172c2e4806d13aa2c4458a8e8101c6262c0758ae680db002401093770b92172c471817311c9008600183d3002e067c0518016801f0c74004400380120cbc001800f00da06b405b8021013e025462c894c80db000c049800900da198440880290172027a007c0090cc220440368029013e003c05b80b9962a262c04a8e81162102de0498002801f000c004809f001e13e461f800900da008400784f9052a024e0f680088007000c036801701260c3205ad2291a4e36e41e08dbe80f33b641dc8c7300f20f046938edc8127024c010809f00da0e1400b810f124d02be6df8dc322aa020204ec7391a2a036496e40799db63b6406c8c7280e313e418b4069835a49f2022c1ad10d5008600486610736086c004866107360a9c00485cb0012198403c8069015e000c25785c9073600840af806d070a0f7c0bb8fb9290202740388d471d3e3dec022941680e30f04038409d996a31cc63087f1182a05fc8ae407199623e4c05a8ea480430024076809d24ce00842e48003095e01c205ac17f279d02be9cf800880f301e400440ad875e4aea04fc009013e003c27c80a1000608ec04a89eb014f0eec73f40038006002203cc06d00f2003a001c2a50005027e00480a1034e0a9411d83210012028403680dd13a9024627c900c80f30704286406d80120cbc004809100f201b404f8d5308b61fca04fc00900da19843f98259073501b6004866110220024048806d02ba109c3f9406d8012003c283806d10ea002403685c9001e141c0ae88731ce621ba040c13f1b7501b6004809100da0f5c0078507040e069c2e483b9013e0024007815d0a0e02441dc8207034e0f5c968808111e9027e96888fe80db0024007850700f202442e4922902ba13e42df809f014e0ebc036890311ee49cc46c40a79bae35840b38ebe813f216c42e8e7310ad02562e5800881230254004815d0121025600485c9001e19240cc817681234e7c257408f9dda12ba046c40102ed01e6004866102ba01e4042c0a9095d012602481c680f30024042800f00f219242e4863f0cc2081c0bb83ff05260b0491a8396810b00240078507029d01fe7fd807da2aa05da03cc0090fe600242e4800f0c7e192493784dd0a0e05a403e807f00f1020673988fc80ff05d4045948480fb002400785990c7e137460481da80f30024330831119f501c61ff817680d748a4693806b1ec901b629b88f680d70f047b5406180c201ac65d83bf1f4d01ae1da80d9198101867d08cb907863e7202fd43702ed0176756822e80931fbc06c8048809728e44f48b3900022aaa014c5c9001100567e28fcf07863362008c00925120b7c6888056801b24c4004400b8012197c8a193bb0691002600580110012199400a8dad001900560508009002a00a45468ab5001a002c1eb85ef00f20542014c015001225c4014892b156a26dc0048149028100a60048ab50fc6003400593430396486c1dc8029099252fc13f402989c6002a00ac015001600460088060802b005446d80150016004417780290012003402581eb0af203eca1a810706d6027c00082548097005475c80ac805300540a4804b005201b2025c96914c60cd453e4029802230f400581370206077a00ac011001a002c17791dc802314e426085191d6a1074669800d80be00a400a805d001a17b493e81eb00f20a3a006c05f0012012c02e800d002200a40fb8db114c5017e050800d002a017429c8235002200a41f781f701c616540f592c7022a)))) (q (q (ReplayFast.packedGroup 6 0x3a843a5810f0001024e0458043003e01cc09a80a102f2384a045c01f008a36dc0a9840101150116050801f00e6010c09a8045185602d4050801f026a01cc0218045011735ec6dd80810032157c2788dc2808b21341ad8151034d010e00f8073008602541ef808b0279010e0148043025a030a021c095003e01cc09a812d02ee157c02280eb010e010a022c01f026a02540bb8491008a23fc07d8fdf10e1011600f81350142069c039804510c60ab444a4045803e05dc2af801f026a02840d380730086373c02240679bfa32b2021ce111ee613c47bd403d9eca0f347b3402587ce32a200fc03d00860064012815f1d5a16ec268801f07561fb200fc067008600640148d27004a057c59983af003e3e0a033c043003200940af8ead0b760254014803d09a2019c00f8f970a6e023e18b8b2c80cf010c75c403d80860064012815f1d5a16ec01e801f0fda005a01ec02502be04ec0218019095e193c78c8ead0232527c0038205058a12dc18180d30906023c0844025808600640128ead00cd00960128043003204b406b86230c42019c06793bb0042065c0ca92c3007a010c00c80950052038c63785eb03d23f6c0b487cd09be05ec0894067807a009402180290e363ae4079403d807a04fc021801902a6061409680d70966008401491330c4225f491b403d8086006401e813301260084756403d807a4b0403394db276600844704067a582010c00c80291a4e0d041e184eb1c0e30e201ec2910086183c012c043003200940c28067013a00f400f835b1ed9027601e8095005228ec51f8069144900f60218019004a3ab40c280670052027c791809d147e00f451a409d8086006475685bb06b6080a01ec3ad075e3e0a012c12d01ae188c2708029004a02844f780951672010c00c8b1502f606b47bc8c3f07be115c0ba8950804b0ebc02180190052349c04e80b1025a035c31280671f0605ec01e88e702720d6c7b38197004902c651283af02f63e0a04ec12d044e035a033c043003200a40768067025a035c6938623075e3e0c0bd84e10225019e070802901da010c00c81851d5a0314033809f0b760ebca7b4067818a010c00c84af005203b404a8105014203d40898e81075606b461f80c71eda1354088806702e5021600b808500d2040a042c35b00d228ca033c4bf0599019607683bb022901860238fca808700a4030804324520d947c1406180c201941d98caa80c33de41e08cb28087010c1e28cb2806b08ec1dd89ee802b14e400a402d806a00b41d98043197500d665f8fa507863eb2016ccc1078a3e9a00fc17b075a005a003c0c1006a007c0148403000e00b432785e90bd60fe41f1800b010a0b72016c0610472007c0168031220200a405f8066811f00c4016801f220208e42f04007800e018406080350052100c0188095286e0b7404e813f02b60464007813b02be088432784af01be0dd413281bd06ee023a04ec061006a007c81b400781e2030401a8029080602f4016821f290e00640ae80070766010c656406180c2007c01a802d25f60464007820502820c0a030c0c1006a00a4201801f012a018404e83e307f20b7400584ae813b02f404a8061012600c409480bf01fe030401a8029080602741fc918d0292080a04ec4ad0289024e01b871a8107052c93e814c80c3030401a8029080600c4a1b82dd00c2020c06f84ae80c3030401a802908060b7407780bd017e03fc030803102aa02740a7400980120ecc1e28092802b00540588cd100863372058c3b3078a3f22041c095286e00d4018801f005203f416e8083027a02c40ba40fd825a44240a340df812a020ca1b80a9096e3ab4014864f02620484047901514be037c0c381c502b60da206fc1bf03761782041c47f005203440698035005a007ca1b8083095e04b409d80fd00c2386c06f4083a86e007c2f582bf0105061e7cc8220828f455c2b3404b828e06b40a640038006012a008c0030021061600184048307000c20340898006022206fc003068d002606f800882fb000c16f410d800604320b9c00314a105c60018e6882d7000c1854169872200220adc00302b5059e00186d482cb1d0c00441638006226a0afc30700110576001818482af000c63d415380060972064c003019105460018c82829f000c489414d800627ea0a5c00313f9052600181f8828f000c4fb4145a2860022011c00300450506001913e827f000c916413d9aba002209dd289001104e64158008826b142400441318c8a0022096c65f001104ae3208008824718fc00441218c7a002208cc639001104560018aa48227000c1e94111800624a2084c00306fd041e001837a820b000c556410380062a8a07fc00306f103f6001838081f7000c45d40f9800622fa07bc003117103d600189b481e7000c45e40ed80062ac2071c003141503860018a0c81bb192400440d78c960022063c00312dd03160018aa680fb190c00440758a0e0022039c503001100fe0019216807b000449c403786660022012c00306f609742a240198012028403e80c50a0e006401e8037053a190c2e582ed286e4e9412d8024806f32c400480731e8a462c01b800504d6006403e80c50a0e172448a840122aa3ddc2338f93007e0ec40bf8ea4807b0024039803d003201f406285070142190c2e485cb080205dc176943701d64e92039c21b0031) (ReplayFast.packedGroup 6 0x41c8a3800529b640f4101400b820e007c039802109c21a8c1fc83b9003a00040028029012a002c22b816d0021007e03984e4803b01cc8a392ad2291006603680bb020e0b3c86d800f022e01b409b8eaf04a1005e00281a6800304c4000401382560002007c0dd000100261508014800b00dc0004003801e00060028001003e000c04a8165001204d40438091003d0026001812d01510016002800d00050016000800302ca044c014801f026a239447381e110d5000e014800105c2007c0018075002e0254002800900320f14072801d24520f7c7098439004a3e1c0308f85004e11b40c48063076219dc13386a10dfe181408d8489002610847bf40258006005c0028009003a48a40128531005600ec057402b8006005c000801f012a0014004801d2452009411a801908de01d41ef8439078a384c07282e100c6417433b8e5f0dfe0b8c2118f7e804b00642378001078a384c07282e11f0a0624012802720ba0ec472f827502d63c9a013c01900760202012c01908de03941e2800126fe3d9c108827b05d63b6a00ec01901ca0f04000811902ee38442008271052645542338f7d05863dec0b8818926fe3d94108827b05d601e2004c005003e005c03e8d27095e00e475685bb05fa0024052802500620072012c14300aa007c04491710cf6028c0128e131f0a3d040c4820e804b03647bd84f11c2100766a380d91a91002600f807d0035001600f807d000a002400dc42704ad00260028001003e000c01c82fd095e10e408f85bb1a4e005c03e80a3031e4bc433b86790dfe1a143ef800900363dcc6a4940728f23dfa00dc0d90062351a004c467028612dc0778d50800b005c000811900320f04072800902ee36e474f840105264554978846705f20bdc7bd867b000a0d0c7b24009802e007c0018019078a000408e811f012a01d408c922907be0024040843925e2025c33b8d490dfe013422883e5016609cc7bf839d058611a420f82350035005e00f800300ea005c11a90f722aa018400e8487195a01fc657807d012a0f7c21c917f0e061a246158c610fbe02dc60a401d800243dc7fd801926a2011c06a85b9023e064400082e1196e31846548c4118a211bc074827b0301005e000801f000601d40128a5f249a32d404a80271856007400b84b70c0a361c7fb817704120884a1b8213009e0bfa00bccb518c205fc6568477003e01d40508483091200640bb87f1195e03a41ef823b002e0e8c21c810f08420edc0d1401d803e493403a8001023244cc17b848302ee0f7c1398439009a0072013d24d00cd00960158003196a084410d8c9b004e3104012802f01a600e4046402780020014135805902320b1c65b8cb508f60b8408f8c6101ce05fc19883090e02009c800922907fe0a4c6938caf19560e7416180190876107c1be87988057000400f82e1005631cc65a8cb700fa085423d800500b206bc13c81fb0d9631840bf832701d2036c00c8c15095e00c622c8256805732dc0008cb50442082401282fb0caa32a2012c001023231040158401052641fc0d2824901a20b0c2f68024805f48a4015c4f119590096000811902ce09f200ec019001200741e28cb50fe24fec60a401d9f0a35242a993fa803700f41be81ee800700c400c80250b16000408c80a1231e000c028801d00ee006c015802f00f64aac0554031804a162c00080a1095e00c42138f1900a100c62578001004a162c050845f00a1009604a874d074a000200ec01f0a1a000405081df00ee0142001c00101424d440284001803e000400e8029008604d403a9221012a00cc0018ead0072017408086db23aa03fc012804b0105000e00f801d012a01f4014813500ea028400c8031006a01940018071012500c60008095003e007403a8029008600640bb86db025203440678c2728fe18140048031000a04d47b892cb0aa60212019c095007e0254000801f003a00a40218031026a01d40508033044204a40208ead18fa05da01fc01f000200740148043026a01d40ab803f02523e6436d8176806300a4000801f003a032c09a8075012a00c409480cf1d5a017c1064031812a007c00e80cb026a01d401886db041a00e40bb4033814202543668220803b0004910816f00020494019812701a2007c7e6807d276648841fd801d1d5a4eec154807300de30dc36d8048803b00040928101003e3f3409182530032160400e403d819a0e5200ec001024a00cc09380d107f6011400e8031019e007c086912b00fa48840be8095007a1b6c95f91ba808b007c03e8001024a049c00e80bd0132026c2f991bb027a1432021c3ff080200cc06881288003025400080430052007c27c808b00d6023c18b804526522cba035c08b003e13e429b80ad00d637cc51c408b803e13e404580a7062e0412045c06b0205010e02180010226005c00f84f90a6e029c9638a24808700a4000801f014201d40d3804300fa02c404e818320de022a04ec0b1013a37cc99488f88163227c44e8e731131027607980f91ce603da049c4f91472227403a83171445022e075887280e3022c0d68017162a06cc038408b803e13e46e7900d00e3005c58a89890776006407584ae80d701c400f4045862e28ca021c01f00ea12bc2df8018800300a402280010802054c0358ca88003007c09a80730142010c045854d0126069c0bc8cad0076)) (q (ReplayFast.packedGroup 3 0x1394005800d00a6004c00784e5077200a404f8095000a0042009c00f00024f12005c00f09c213241fc8029013e002c3f393cb1d5a0052005c005001e13941dc8029013e0254000800b01d6014c008c05725ba34541e186aa80170ee42df84af2352251c02b40098006003c008800b0a9a00240838013046a3abc213800104ad004e005854d020e000402d801b005900261fc800b075a14cc2a6823500223b2c6f280130142052409792211e4639e405e80d102c200240a7840d09610046009800b0a9a137c31582ef046a0eb42998cdd1f7a0f0406c8fcf05563f22005c0110192002c03640118032003c272800f0016) (q (ReplayFast.packedGroup 2 0x1400b815911c6074493e80b910d5002e04a8003000a01a40b18c4a801302540018005002e227c47f810b01f1001e00380230011001e00783f909ca138400580bd0182001c15b800d23120082006c00f07f2030405e918d095e003c014809f0029002e00784e1098e139404a8001001602a4a3e400b801e) (ReplayFast.packedGroup 1 0x14202540148003000a000447e800500022274003810b002d001e0008029000a03ca000c0090016001c00080950006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34594 : (runProg 6 (evenMask 217) (s34594,get4 s34594 0) p34594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h63 h64 h68 h74 h80 h84 h94 h100 h107 h110 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s34594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4527,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5431 u100 100),Z943,Z943⟩,⟨(R (R Z1816 u100 100) u107 107),Z6670,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u117 Z2863 117),Z7220,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z267,(R Z4789 u12 12),Z267,Z267⟩,⟨(R u71 Z1163 71),(R Z5588 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R Z6809 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3359,(R Z7400 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4892 u12 12) u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5763,Z1388,Z1388⟩,⟨Z2253,(R Z6907 u28 28),Z2253,Z2253⟩,⟨Z3663,(R Z7593 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),Z5263,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),(R Z6174 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7048 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z4205 u100 100),(R Z7749 u28 28),(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4631,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5467,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R Z1894 u53 53),(R (R Z6731 u68 68) u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2955 121),Z7267,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R (R Z4811 u12 12) u60 60),Z298,Z298⟩,⟨(R u84 Z1209 84),(R Z5630 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2049,(R Z6832 u68 68),Z2049,Z2049⟩,⟨Z3422,(R (R Z7446 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z540,Z4973,Z540,Z540⟩,⟨(R u84 Z1431 84),(R Z5821 u60 60),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2334,(R Z6935 u80 80),Z2334,Z2334⟩,⟨Z3935,Z7627,Z3935,Z3935⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5310 u60 60) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),Z6350,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z7087 u74 74),Z2632,Z2632⟩,⟨(R Z4307 u60 60),Z7772,(R Z4307 u60 60),(R Z4307 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4704 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z5501 u60 60),Z1079,Z1079⟩,⟨Z1937,(R (R Z6754 u28 28) u68 68),Z1937,Z1937⟩,⟨(R u116 Z3106 116),(R Z7300 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4836 u12 12) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),(R Z5665 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6852 u68 68),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3489,(R Z7470 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z623,Z5031,Z623,Z623⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5954 u68 68),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6987,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨(R Z4012 u12 12),(R Z7690 u28 28),(R Z4012 u12 12),(R Z4012 u12 12)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5357 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,Z6430,Z1720,Z1720⟩,⟨Z2659,(R (R Z7133 u28 28) u74 74),Z2659,Z2659⟩,⟨Z4396,Z7820,Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4768 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),Z5536,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1974 u110 110),(R (R (R Z6783 u28 28) u68 68) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3303 126),(R Z7356 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4861 u12 12),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R (R (R Z5705 u60 60) u100 100) u120 120),Z1341,Z1341⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6885 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3548,Z7531,Z3548,Z3548⟩⟩,⟨⟨Z653,(R Z5219 u120 120),Z653,Z653⟩,⟨Z1564,(R Z6030 u74 74),Z1564,Z1564⟩,⟨Z2486,Z7017,Z2486,Z2486⟩,⟨Z4060,Z7727,Z4060,Z4060⟩⟩,⟨⟨(R u84 Z901 84),Z5397,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u100 100),(R Z6542 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7164 u74 74),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z4463 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4547 u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z948 84),Z5437,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1822,(R (R Z6713 u68 68) u74 74),Z1822,Z1822⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7241,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z285,(R Z4794 u12 12),Z285,Z285⟩,⟨(R u71 Z1171 71),(R (R Z5596 u60 60) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z6813 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3380,(R Z7404 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z446,Z4929,Z446,Z446⟩,⟨Z1392,Z5769,Z1392,Z1392⟩,⟨Z2287,Z6913,Z2287,Z2287⟩,⟨Z3691,Z7598,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z723 7),Z5272,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6198,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7059 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z4243 u120 120),(R Z7754 u28 28),(R Z4243 u120 120),(R Z4243 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1047 u53 53),Z5481,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1900 117),(R (R Z6737 u68 68) u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4816 u12 12),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1220 84),(R Z5636 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2055,(R (R Z6839 u28 28) u68 68),Z2055,Z2055⟩,⟨Z3428,(R (R Z7450 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z545 u107 107),(R Z4988 u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1435 84),(R Z5830 u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6939 u80 80),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R Z3967 u60 60),(R Z7646 u28 28),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩,⟨⟨(R Z783 u12 12),(R Z5325 u60 60),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z6370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),(R Z7100 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R Z4322 u100 100),Z7779,(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4724 u60 60) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5513,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6760 u68 68),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z3117 116),Z7325,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4843 u12 12) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R (R Z5670 u60 60) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z6859 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,(R Z7480 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z631,(R Z5039 u120 120),Z631,Z631⟩,⟨Z1490,(R Z5974 u68 68),Z1490,Z1490⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6994 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z4022 u12 12),Z7697,(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩,⟨⟨(R u65 Z856 65),Z5363,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R Z6454 u28 28),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7141 u74 74),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z4415 u60 60),Z7827,(R Z4415 u60 60),(R Z4415 u60 60)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4773 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1132 7),Z5560,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R (R Z6787 u68 68) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,Z7366,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4866 u12 12) u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z5715 u60 60),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u43 Z2196 43),(R Z6889 u74 74),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3611,Z7548,Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5233 u60 60),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1574,Z6070,Z1574,Z1574⟩,⟨(R (R Z2502 u80 80) u110 110),Z7027,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z4091,(R Z7735 u28 28),Z4091,Z4091⟩⟩,⟨⟨(R u84 Z905 84),Z5403,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1764 u100 100),(R Z6558 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7176,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4483 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4571,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5448 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1829,(R Z6718 u68 68),Z1829,Z1829⟩,⟨(R u57 Z2945 57),(R Z7249 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,(R Z4800 u12 12),Z290,Z290⟩,⟨Z1182,Z5611,Z1182,Z1182⟩,⟨Z2030,(R Z6821 u68 68),Z2030,Z2030⟩,⟨Z3386,(R Z7415 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z460,(R Z4950 u60 60),Z460,Z460⟩,⟨Z1423,(R Z5776 u120 120),Z1423,Z1423⟩,⟨(R (R Z2293 u100 100) u107 107),Z6923,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3824,Z7608,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z746 71),Z5286,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,Z6266,Z1641,Z1641⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7064 u74 74),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4259,(R Z7759 u28 28),Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4666 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R Z5486 u60 60),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),(R (R Z6742 u68 68) u74 74),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7283,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4824 u12 12) u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R Z5644 u120 120),Z1235,Z1235⟩,⟨(R Z2078 u100 100),(R (R Z6843 u28 28) u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3445,(R Z7457 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z4995 u100 100),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1439,(R Z5841 u60 60),Z1439,Z1439⟩,⟨Z2401,(R Z6949 u28 28),Z2401,Z2401⟩,⟨(R Z3986 u12 12),Z7654,(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5340 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z6386,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),(R Z7120 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R Z4363 u60 60),Z7791,(R Z4363 u60 60),(R Z4363 u60 60)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4739 u12 12) u100 100),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1105,(R Z5518 u120 120),Z1105,Z1105⟩,⟨Z1957,(R (R Z6769 u28 28) u68 68),Z1957,Z1957⟩,⟨(R u126 Z3204 126),Z7338,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4849 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5687 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,(R Z6866 u68 68),Z2136,Z2136⟩,⟨Z3506,(R Z7502 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z641,(R Z5048 u120 120),Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5994 u68 68),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2461,(R Z7000 u28 28),Z2461,Z2461⟩,⟨(R Z4031 u12 12),Z7705,(R Z4031 u12 12),(R Z4031 u12 12)⟩⟩,⟨⟨Z882,Z5375,Z882,Z882⟩,⟨Z1743,Z6502,Z1743,Z1743⟩,⟨(R u117 Z2748 117),(R Z7148 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4778 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5567,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z6795 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,Z7378,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4880 u12 12) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1374,(R Z5736 u60 60),Z1374,Z1374⟩,⟨(R u43 Z2207 43),(R Z6893 u74 74),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3635,(R Z7578 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5245 u60 60),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1584,(R Z6102 u74 74),Z1584,Z1584⟩,⟨Z2507,(R Z7037 u74 74),Z2507,Z2507⟩,⟨(R Z4111 u120 120),(R Z7740 u28 28),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩,⟨⟨Z909,(R Z5410 u60 60),Z909,Z909⟩,⟨Z1771,Z6602,Z1771,Z1771⟩,⟨(R u126 Z2816 126),(R Z7194 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4623,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),Z5454,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6724 u68 68),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u121 Z2949 121),Z7258,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,(R Z4806 u12 12),Z294,Z294⟩,⟨Z1202,Z5625,Z1202,Z1202⟩,⟨Z2041,(R Z6825 u68 68),Z2041,Z2041⟩,⟨Z3413,(R Z7427 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z493,Z4961,Z493,Z493⟩,⟨Z1427,(R (R Z5786 u60 60) u120 120),Z1427,Z1427⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6928,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R Z3895 u12 12),Z7614,(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩,⟨⟨Z761,(R Z5296 u60 60),Z761,Z761⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z6310 u28 28) u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2598 116),(R (R Z7074 u74 74) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4271,(R Z7765 u28 28),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4687 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1067 117),Z5494,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R (R Z6749 u68 68) u80 80),Z1924,Z1924⟩,⟨(R u121 Z3048 121),(R Z7295 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4831 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5657 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6848 u68 68),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3470,(R Z7464 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z609,(R Z5018 u120 120),Z609,Z609⟩,⟨Z1461,(R Z5854 u120 120),Z1461,Z1461⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6968,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨(R (R Z4002 u12 12) u100 100),Z7668,(R (R Z4002 u12 12) u100 100),(R (R Z4002 u12 12) u100 100)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5352 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1712,(R Z6410 u28 28),Z1712,Z1712⟩,⟨Z2655,(R (R Z7129 u28 28) u74 74),Z2655,Z2655⟩,⟨(R Z4376 u100 100),Z7804,(R Z4376 u100 100),(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4745 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R Z5527 u100 100),Z1118,Z1118⟩,⟨Z1966,(R (R Z6779 u68 68) u80 80),Z1966,Z1966⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7346,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4854 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1336 u94 94),(R Z5693 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6875 u68 68),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3524,(R Z7523 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z649,Z5200,Z649,Z649⟩,⟨(R u63 Z1557 63),(R Z6010 u68 68),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7006,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R (R Z4043 u12 12) u60 60),Z7713,(R (R Z4043 u12 12) u60 60),(R (R Z4043 u12 12) u60 60)⟩⟩,⟨⟨(R u84 Z891 84),Z5391,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,Z6522,Z1756,Z1756⟩,⟨(R u117 Z2758 117),(R Z7154 u74 74),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4784 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5575 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z6800 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z7392,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4886 u12 12) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,(R Z5745 u60 60),Z1381,Z1381⟩,⟨Z2242,(R Z6897 u74 74),Z2242,Z2242⟩,⟨Z3647,(R Z7589 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z707 7),(R Z5252 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1600,(R Z6134 u74 74),Z1600,Z1600⟩,⟨(R u121 Z2535 121),(R Z7042 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4195,(R Z7744 u28 28),Z4195,Z4195⟩⟩,⟨⟨Z935,Z5424,Z935,Z935⟩,⟨Z1788,Z6630,Z1788,Z1788⟩,⟨Z2832,Z7208,Z2832,Z2832⟩,(R (R Z4506 u60 60) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z944 84),Z5433,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1817 u107 107),Z6686,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2864 117),Z7222,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z268,(R Z4791 u12 12),Z268,Z268⟩,⟨(R u71 Z1165 71),(R Z5592 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R Z6810 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3372,(R (R Z7401 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4895 u12 12) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5765 u120 120),Z1389,Z1389⟩,⟨Z2280,Z6909,Z2280,Z2280⟩,⟨Z3670,(R Z7594 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z719 7),(R Z5266 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u127 127),Z6178,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),(R Z7055 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4206 u100 100),(R Z7750 u28 28),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4639 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5468,Z1023,Z1023⟩,⟨(R Z1895 u53 53),(R (R Z6732 u68 68) u74 74),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2956 121),Z7268,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4813 u12 12),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1210,Z5632,Z1210,Z1210⟩,⟨Z2052,(R Z6833 u68 68),Z2052,Z2052⟩,⟨Z3424,(R (R Z7447 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z541 u107 107),(R Z4977 u60 60),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1432,Z5823,Z1432,Z1432⟩,⟨Z2336,(R (R Z6936 u28 28) u80 80),Z2336,Z2336⟩,⟨Z3947,(R Z7633 u28 28),Z3947,Z3947⟩⟩,⟨⟨(R Z780 u12 12),(R Z5315 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),Z6358,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),(R Z7088 u74 74),(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,⟨(R Z4308 u60 60),Z7776,(R Z4308 u60 60),(R Z4308 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4721 u60 60) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R (R Z5506 u60 60) u120 120),Z1082,Z1082⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6756 u68 68),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z3114 116),(R Z7302 u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4838 u12 12) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R Z5666 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6856 u68 68),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3491,(R Z7471 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z625,(R Z5033 u120 120),Z625,Z625⟩,⟨Z1484,(R (R Z5958 u68 68) u74 74),Z1484,Z1484⟩,⟨(R Z2449 u107 107),Z6989,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z4018 u12 12),(R Z7691 u28 28),(R Z4018 u12 12),(R Z4018 u12 12)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5358 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z6434,Z1723,Z1723⟩,⟨Z2665,(R (R Z7134 u28 28) u74 74),Z2665,Z2665⟩,⟨Z4399,Z7823,Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4769 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1127 u94 94),(R Z5540 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1975 u110 110),(R (R Z6784 u68 68) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3306 126),(R Z7357 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4862 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,Z5709,Z1355,Z1355⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6886 u74 74) u80 80),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3550,Z7535,Z3550,Z3550⟩⟩,⟨⟨Z654,(R Z5220 u60 60),Z654,Z654⟩,⟨(R u63 Z1566 63),Z6046,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2488,Z7018,Z2488,Z2488⟩,⟨Z4067,Z7729,Z4067,Z4067⟩⟩,⟨⟨(R u84 Z902 84),Z5398,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1761 u100 100),(R Z6546 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7166 u74 74),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4464 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4548 u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z952 84),Z5438,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1823,(R Z6714 u68 68),Z1823,Z1823⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7243,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z287,(R (R Z4796 u12 12) u120 120),Z287,Z287⟩,⟨(R u71 Z1172 71),Z5598,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z6814 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3382,(R Z7406 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z457,(R Z4935 u60 60),Z457,Z457⟩,⟨Z1393,(R Z5771 u120 120),Z1393,Z1393⟩,⟨(R (R Z2289 u100 100) u107 107),Z6919,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3696,Z7601,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R Z5274 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6202,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,(R Z7060 u74 74),Z2560,Z2560⟩,⟨(R Z4246 u60 60),(R Z7755 u28 28),(R Z4246 u60 60),(R Z4246 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4655,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1049 u53 53),Z5482,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1902,(R (R (R Z6738 u28 28) u68 68) u74 74),Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z7274,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4820 u12 12),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1222,Z5638,Z1222,Z1222⟩,⟨Z2058,(R (R Z6840 u28 28) u68 68),Z2058,Z2058⟩,⟨Z3430,(R (R Z7452 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z582,(R Z4989 u60 60),Z582,Z582⟩,⟨Z1436,(R (R Z5835 u60 60) u120 120),Z1436,Z1436⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6941 u80 80),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R Z3974 u12 12),(R Z7647 u28 28),(R Z3974 u12 12),(R Z3974 u12 12)⟩⟩,⟨⟨(R Z784 u12 12),(R Z5328 u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1695 65),Z6374,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),(R Z7102 u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4339,Z7783,Z4339,Z4339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4734 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5514,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1951,(R Z6761 u68 68),Z1951,Z1951⟩,⟨Z3120,(R Z7333 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4844 u12 12) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z5680 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z6860 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3501,(R Z7483 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z632,(R Z5040 u60 60),Z632,Z632⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5978 u68 68),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6995 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4026 u12 12),Z7698,(R Z4026 u12 12),(R Z4026 u12 12)⟩⟩,⟨⟨Z859,(R Z5370 u120 120),Z859,Z859⟩,⟨Z1734,Z6482,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7142 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨(R Z4416 u60 60),Z7833,(R Z4416 u60 60),(R Z4416 u60 60)⟩⟩⟩,⟨⟨⟨Z194,(R Z4774 u12 12),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5563 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R (R Z6788 u68 68) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),(R Z4876 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1368,Z5725,Z1368,Z1368⟩,⟨(R u43 Z2198 43),(R Z6890 u74 74),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3613,Z7557,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5235 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1580,Z6074,Z1580,Z1580⟩,⟨(R (R Z2503 u80 80) u110 110),Z7028,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z4092,(R Z7736 u28 28),Z4092,Z4092⟩⟩,⟨⟨(R u84 Z906 84),(R Z5405 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,(R Z6566 u28 28),Z1765,Z1765⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7181,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4579 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),(R Z5449 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1831,(R Z6720 u68 68),Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R Z7250 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,(R (R Z4801 u12 12) u100 100),Z291,Z291⟩,⟨Z1184,Z5612,Z1184,Z1184⟩,⟨Z2033,(R Z6822 u68 68),Z2033,Z2033⟩,⟨Z3388,(R Z7416 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z461 u12 12),Z4952,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1424,(R Z5777 u60 60),Z1424,Z1424⟩,⟨(R Z2294 u100 100),Z6924,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3854,Z7609,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z748 71),Z5287,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6294 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7070 u74 74) u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4263,(R Z7760 u28 28),Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4667 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z5488,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R (R Z6743 u68 68) u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7284,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4826 u12 12) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R Z5645 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z6844 u28 28) u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3446,(R Z7458 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R (R Z597 u68 68) u80 80),(R Z4996 u100 100),(R (R Z597 u68 68) u80 80),(R (R Z597 u68 68) u80 80)⟩,⟨(R u84 Z1440 84),(R Z5844 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u43 Z2402 43),Z6952,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨(R Z3988 u12 12),Z7657,(R Z3988 u12 12),(R Z3988 u12 12)⟩⟩,⟨⟨(R u1 Z823 1),Z5344,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z6390,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),(R Z7121 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4364 u60 60),Z7798,(R Z4364 u60 60),(R Z4364 u60 60)⟩⟩⟩,⟨⟨⟨Z88,(R Z4741 u12 12),Z88,Z88⟩,⟨Z1108,(R Z5519 u60 60),Z1108,Z1108⟩,⟨Z1960,(R Z6771 u68 68),Z1960,Z1960⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7339,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4851 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5688 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,(R Z6869 u68 68),Z2151,Z2151⟩,⟨Z3517,Z7505,Z3517,Z3517⟩⟩,⟨⟨Z644,(R Z5049 u60 60),Z644,Z644⟩,⟨Z1553,(R Z5998 u68 68),Z1553,Z1553⟩,⟨Z2463,Z7001,Z2463,Z2463⟩,⟨(R (R Z4038 u12 12) u120 120),Z7707,(R (R Z4038 u12 12) u120 120),(R (R Z4038 u12 12) u120 120)⟩⟩,⟨⟨Z884,Z5377,Z884,Z884⟩,⟨Z1744,Z6506,Z1744,Z1744⟩,⟨(R u117 Z2752 117),(R Z7149 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4437⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4779 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5569 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R (R Z6796 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3327,Z7379,Z3327,Z3327⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4881 u12 12) u60 60),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1375,Z5738,Z1375,Z1375⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z6894 u74 74),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3641,Z7581,Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5247 u100 100),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1585,(R Z6114 u74 74),Z1585,Z1585⟩,⟨(R u57 Z2509 57),(R (R Z7038 u74 74) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4113 u60 60),(R Z7741 u28 28),(R Z4113 u60 60),(R Z4113 u60 60)⟩⟩,⟨⟨Z915,(R (R Z5415 u60 60) u120 120),Z915,Z915⟩,⟨(R u43 Z1773 43),Z6610,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2818 126),(R Z7195 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4624,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5456,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z6725 u68 68),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u121 Z2951 121),Z7261,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z295,(R Z4807 u12 12),Z295,Z295⟩,⟨(R Z1203 u20 20),Z5626,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2042,(R (R Z6829 u28 28) u68 68),Z2042,Z2042⟩,⟨Z3415,(R Z7437 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R Z514 u12 12),(R Z4964 u60 60),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1428 84),Z5817,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6929,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3923,Z7618,Z3923,Z3923⟩⟩,⟨⟨Z772,(R Z5301 u60 60),Z772,Z772⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6318 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 Z2602 116),(R (R Z7075 u74 74) u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z4274,(R Z7767 u28 28),Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4688 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z5496 u120 120),Z1070,Z1070⟩,⟨Z1925,(R Z6750 u68 68),Z1925,Z1925⟩,⟨(R u121 Z3059 121),(R (R Z7297 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4832 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1265 121),(R Z5658 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R Z6849 u68 68),Z2083,Z2083⟩,⟨Z3471,(R Z7465 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z615,(R Z5019 u60 60),Z615,Z615⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5855 u60 60),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2415 63),(R Z6972 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R (R Z4004 u12 12) u100 100),Z7669,(R (R Z4004 u12 12) u100 100),(R (R Z4004 u12 12) u100 100)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5353 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1714,Z6414,Z1714,Z1714⟩,⟨Z2656,(R (R Z7130 u28 28) u74 74),Z2656,Z2656⟩,⟨Z4379,Z7808,Z4379,Z4379⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4746 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R Z5529 u100 100) u120 120),Z1121,Z1121⟩,⟨Z1969,(R (R Z6780 u68 68) u80 80),Z1969,Z1969⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z7350,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4856 u12 12) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5695 u100 100) u120 120),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6877 u68 68),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3545,(R Z7524 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z650,(R Z5206 u60 60),Z650,Z650⟩,⟨(R u63 Z1560 63),(R Z6014 u68 68),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7009,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R (R Z4044 u12 12) u60 60),Z7714,(R (R Z4044 u12 12) u60 60),(R (R Z4044 u12 12) u60 60)⟩⟩,⟨⟨(R u84 Z892 84),Z5392,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,Z6530,Z1757,Z1757⟩,⟨(R u117 Z2761 117),(R Z7155 u74 74),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4786 u12 12),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5579 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z6802 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,Z7396,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4887 u12 12) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R (R Z5750 u60 60) u120 120),Z1384,Z1384⟩,⟨(R u43 Z2243 43),(R Z6898 u74 74),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3649,(R Z7590 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z710 7),(R Z5253 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u127 127),(R Z6138 u74 74),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7043 u28 28) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z4199,(R Z7745 u28 28),Z4199,Z4199⟩⟩,⟨⟨(R Z938 u20 20),Z5425,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6634,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u63 Z2833 63),Z7210,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4507 u60 60) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4535,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z5435,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,Z6690,Z1819,Z1819⟩,⟨(R (R Z2876 u120 120) u127 127),Z7223,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z269,(R Z4792 u12 12),Z269,Z269⟩,⟨(R u71 Z1167 71),(R Z5593 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z6811 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,(R Z7402 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4896 u12 12) u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z5766 u60 60),Z1390,Z1390⟩,⟨Z2281,Z6910,Z2281,Z2281⟩,⟨Z3689,(R Z7596 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z720 7),Z5269,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z6182,Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z7056 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4211,(R Z7751 u28 28),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4643 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R Z5470 u120 120),Z1044,Z1044⟩,⟨(R Z1897 u53 53),(R (R (R Z6733 u68 68) u74 74) u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2957 121),Z7269,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4814 u12 12) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1213 84),Z5633,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2053,(R Z6834 u68 68),Z2053,Z2053⟩,⟨Z3425,(R (R Z7448 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z543 u107 107),Z4983,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1433,(R Z5825 u120 120),Z1433,Z1433⟩,⟨Z2339,(R Z6937 u80 80),Z2339,Z2339⟩,⟨Z3955,Z7636,Z3955,Z3955⟩⟩,⟨⟨(R Z781 u12 12),Z5317,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u65 Z1689 65),(R Z6362 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),(R Z7090 u74 74),(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,⟨Z4315,Z7777,Z4315,Z4315⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4722 u60 60) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R Z5509 u100 100),Z1088,Z1088⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6757 u68 68),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z3115 116),(R Z7303 u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4839 u12 12) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5667 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R Z6857 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3495,(R Z7474 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z628,(R Z5034 u60 60),Z628,Z628⟩,⟨Z1485,(R Z5962 u68 68),Z1485,Z1485⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6992 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R Z4019 u12 12),(R Z7692 u28 28),(R Z4019 u12 12),(R Z4019 u12 12)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5360 u100 100) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z6438,Z1724,Z1724⟩,⟨(R u116 Z2694 116),(R (R Z7136 u28 28) u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4411 u120 120),Z7824,(R Z4411 u120 120),(R Z4411 u120 120)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4770 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1128 u94 94),Z5544,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1976 u110 110),(R (R Z6785 u68 68) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7358 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4863 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5712,Z1358,Z1358⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6887 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3551,Z7541,Z3551,Z3551⟩⟩,⟨⟨Z657,Z5229,Z657,Z657⟩,⟨(R u63 Z1569 63),Z6050,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2497,Z7019,Z2497,Z2497⟩,⟨Z4071,(R Z7733 u28 28),Z4071,Z4071⟩⟩,⟨⟨(R u84 Z903 84),(R Z5400 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1762 u100 100),(R Z6550 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7167 u74 74),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4471 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4559,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R Z5440 u120 120),Z969,Z969⟩,⟨Z1825,(R Z6715 u68 68),Z1825,Z1825⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7244,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z288,(R (R Z4797 u12 12) u60 60),Z288,Z288⟩,⟨(R u71 Z1174 71),(R Z5606 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z6815 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3384,(R Z7412 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z458,(R Z4940 u100 100),Z458,Z458⟩,⟨Z1421,(R Z5772 u60 60),Z1421,Z1421⟩,⟨(R (R Z2290 u100 100) u107 107),Z6920,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3756,Z7605,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z742 71),(R Z5275 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6206,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2570,(R Z7061 u74 74),Z2570,Z2570⟩,⟨(R Z4247 u60 60),(R Z7756 u28 28),(R Z4247 u60 60),(R Z4247 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4662 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),Z5483,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),(R (R Z6740 u68 68) u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7275,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4821 u12 12),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1225 84),(R Z5640 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2071,(R (R Z6841 u28 28) u68 68),Z2071,Z2071⟩,⟨Z3441,(R Z7454 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z593 u68 68) u74 74) u80 80),(R Z4992 u100 100),(R (R (R Z593 u68 68) u74 74) u80 80),(R (R (R Z593 u68 68) u74 74) u80 80)⟩,⟨(R u84 Z1437 84),Z5838,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6942 u80 80),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3976 u12 12),(R Z7648 u28 28),(R Z3976 u12 12),(R Z3976 u12 12)⟩⟩,⟨⟨Z811,Z5332,Z811,Z811⟩,⟨(R u65 Z1698 65),Z6378,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),(R Z7110 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4343,Z7787,Z4343,Z4343⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4736 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5515,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1953,(R Z6763 u68 68),Z1953,Z1953⟩,⟨(R u126 Z3200 126),Z7334,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4846 u12 12) u100 100) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1282,(R Z5682 u100 100),Z1282,Z1282⟩,⟨(R u121 Z2128 121),(R Z6864 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z635,(R Z5044 u120 120),Z635,Z635⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5986 u68 68),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2454,(R Z6996 u28 28),Z2454,Z2454⟩,⟨(R Z4028 u12 12),Z7699,(R Z4028 u12 12),(R Z4028 u12 12)⟩⟩,⟨⟨Z864,(R Z5371 u60 60),Z864,Z864⟩,⟨Z1735,(R Z6494 u28 28),Z1735,Z1735⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z7145 u74 74),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,⟨(R Z4422 u100 100),Z7837,(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4776 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5564 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R (R Z6789 u68 68) u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,Z7370,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R Z4877 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5730 u60 60),Z1372,Z1372⟩,⟨(R u43 Z2202 43),(R (R Z6891 u28 28) u74 74),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3632,Z7561,Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5239,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1581,Z6086,Z1581,Z1581⟩,⟨(R (R Z2504 u80 80) u110 110),Z7031,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z4100,(R Z7737 u28 28),Z4100,Z4100⟩⟩,⟨⟨Z907,(R Z5406 u60 60),Z907,Z907⟩,⟨(R u43 Z1767 43),Z6570,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7183,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4583 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5451 u100 100) u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1833,(R (R Z6721 u28 28) u68 68),Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R Z7252 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,(R Z4803 u12 12),Z292,Z292⟩,⟨Z1191,(R Z5614 u120 120),Z1191,Z1191⟩,⟨Z2035,(R Z6823 u68 68),Z2035,Z2035⟩,⟨Z3390,(R Z7418 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z462 u12 12),Z4953,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1425 84),(R Z5780 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,Z6925,Z2295,Z2295⟩,⟨Z3866,Z7612,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z749 71),(R Z5290 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u94 94),(R Z6298 u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R Z7072 u28 28) u74 74) u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4266 u100 100),(R Z7762 u28 28),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4675,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R Z5491 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),(R (R Z6744 u68 68) u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7293 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4828 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R (R Z5650 u60 60) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u120 120),(R (R Z6845 u28 28) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3449,(R Z7461 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z598 u68 68) u74 74) u80 80),(R (R Z5000 u60 60) u100 100),(R (R (R Z598 u68 68) u74 74) u80 80),(R (R (R Z598 u68 68) u74 74) u80 80)⟩,⟨Z1443,(R Z5845 u60 60),Z1443,Z1443⟩,⟨(R u63 Z2404 63),(R Z6961 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R Z3995 u12 12),Z7663,(R Z3995 u12 12),(R Z3995 u12 12)⟩⟩,⟨⟨(R u1 Z825 1),(R Z5349 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),Z6398,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R Z7123 u74 74),Z2651,Z2651⟩,⟨Z4371,Z7799,Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4743 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z5525 u100 100),Z1112,Z1112⟩,⟨Z1962,(R Z6773 u68 68),Z1962,Z1962⟩,⟨(R u63 Z3231 63),Z7340,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4852 u12 12),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5690 u100 100) u120 120),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6871 u68 68),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3519,Z7515,Z3519,Z3519⟩⟩,⟨⟨Z646,(R (R Z5054 u60 60) u120 120),Z646,Z646⟩,⟨Z1554,(R Z6002 u68 68),Z1554,Z1554⟩,⟨Z2472,Z7002,Z2472,Z2472⟩,⟨(R (R Z4041 u12 12) u60 60),Z7708,(R (R Z4041 u12 12) u60 60),(R (R Z4041 u12 12) u60 60)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5379 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,Z6514,Z1746,Z1746⟩,⟨(R u117 Z2755 117),(R Z7152 u74 74),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4781 u12 12) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5570 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z6797 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,Z7383,Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4883 u12 12),Z387,Z387⟩,⟨Z1378,(R Z5740 u120 120),Z1378,Z1378⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z6895 u74 74),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3642,Z7583,Z3642,Z3642⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R Z5248 u100 100),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1590,(R Z6118 u74 74),Z1590,Z1590⟩,⟨(R u57 Z2515 57),(R Z7039 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4115 u60 60),(R Z7742 u28 28),(R Z4115 u60 60),(R Z4115 u60 60)⟩⟩,⟨⟨Z917,(R Z5419 u100 100),Z917,Z917⟩,⟨(R u43 Z1779 43),Z6614,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2825,(R Z7197 u80 80),Z2825,Z2825⟩,(R Z4496 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4627,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5462 u60 60),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1871,(R Z6726 u68 68),Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z7262,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z296,(R Z4808 u12 12),Z296,Z296⟩,⟨(R Z1205 u20 20),Z5627,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2044,(R Z6830 u68 68),Z2044,Z2044⟩,⟨Z3418,(R Z7439 u80 80),Z3418,Z3418⟩⟩,⟨⟨Z522,Z4966,Z522,Z522⟩,⟨(R u84 Z1429 84),Z5818,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6933 u80 80),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨(R Z3927 u100 100),Z7623,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨Z773,(R Z5304 u120 120),Z773,Z773⟩,⟨Z1659,(R Z6322 u80 80),Z1659,Z1659⟩,⟨Z2611,(R (R Z7077 u74 74) u80 80),Z2611,Z2611⟩,⟨(R Z4303 u120 120),Z7769,(R Z4303 u120 120),(R Z4303 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4699 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5497 u60 60),Z1076,Z1076⟩,⟨Z1928,(R Z6751 u68 68),Z1928,Z1928⟩,⟨(R u116 Z3102 116),(R Z7298 u80 80),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4833 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1268 121),(R (R Z5660 u100 100) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6850 u68 68),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3472,(R Z7468 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z620,Z5029,Z620,Z620⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5860 u60 60) u120 120),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2429,Z6975,Z2429,Z2429⟩,⟨(R Z4006 u12 12),Z7678,(R Z4006 u12 12),(R Z4006 u12 12)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5355 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,Z6418,Z1715,Z1715⟩,⟨Z2657,(R (R Z7131 u28 28) u74 74),Z2657,Z2657⟩,⟨Z4383,Z7812,Z4383,Z4383⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4748 u12 12) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5530 u60 60) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1971 u110 110),(R (R Z6781 u68 68) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7354 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4857 u12 12) u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5696 u60 60) u100 100),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2164,(R Z6878 u68 68),Z2164,Z2164⟩,⟨Z3546,(R Z7526 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z651,(R Z5210 u100 100),Z651,Z651⟩,⟨(R u63 Z1562 63),(R Z6018 u68 68),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7012,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z4055,Z7718,Z4055,Z4055⟩⟩,⟨⟨(R u84 Z894 84),(R Z5394 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,(R Z6534 u28 28),Z1758,Z1758⟩,⟨(R u117 Z2764 117),(R Z7158 u74 74),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4459 u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z4787 u12 12) u100 100),Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5584 u60 60) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z6807 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3355,(R Z7398 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z401 1),(R Z4889 u12 12),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1385,Z5761,Z1385,Z1385⟩,⟨(R u43 Z2244 43),(R Z6900 u74 74),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3651,(R Z7591 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5255 u100 100) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u127 127),(R Z6142 u74 74),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2541 121),(R Z7045 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4200,(R Z7747 u28 28),Z4200,Z4200⟩⟩,⟨⟨(R Z940 u20 20),Z5426,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1814 u100 100),Z6638,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2834 63),Z7211,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R Z4508 u60 60) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4543 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z947 84),Z5436,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,Z6698,Z1820,Z1820⟩,⟨Z2888,(R Z7238 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z270,(R Z4793 u12 12),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5595 u100 100) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z6812 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,(R Z7403 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4901 u12 12) u60 60) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5768,Z1391,Z1391⟩,⟨Z2284,Z6912,Z2284,Z2284⟩,⟨Z3690,Z7597,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z722 7),Z5270,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z6190,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7058 u28 28) u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z4227,(R Z7753 u28 28),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4644 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1046 u53 53),(R Z5471 u60 60),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,(R (R Z6735 u68 68) u74 74),Z1899,Z1899⟩,⟨(R u121 Z2961 121),Z7272,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4815 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1219 84),(R Z5635 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2054,(R Z6835 u68 68),Z2054,Z2054⟩,⟨Z3427,(R (R Z7449 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z544 u107 107),Z4984,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1434 84),(R Z5826 u60 60),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6938 u80 80),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R Z3963 u120 120),(R Z7645 u28 28),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩,⟨⟨Z782,Z5319,Z782,Z782⟩,⟨(R u65 Z1692 65),Z6366,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2640 116),(R (R Z7097 u28 28) u74 74),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4319,Z7778,Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4723 u60 60) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5511,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6759 u68 68),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3116,(R Z7322 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4842 u12 12) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R (R Z5669 u100 100) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z6858 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R Z7479 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z629,Z5037,Z629,Z629⟩,⟨Z1487,(R (R Z5970 u68 68) u80 80),Z1487,Z1487⟩,⟨(R Z2451 u127 127),(R Z6993 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4020 u12 12),(R Z7693 u28 28),(R Z4020 u12 12),(R Z4020 u12 12)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5361 u60 60) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z6446,Z1726,Z1726⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7140 u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨(R Z4412 u120 120),Z7826,(R Z4412 u120 120),(R Z4412 u120 120)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4772 u12 12) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1129,(R Z5549 u60 60),Z1129,Z1129⟩,⟨Z1977,(R (R Z6786 u68 68) u80 80),Z1977,Z1977⟩,⟨Z3317,Z7365,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4865 u12 12) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z5714 u120 120),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u43 Z2194 43),(R Z6888 u74 74),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3610,Z7547,Z3610,Z3610⟩⟩,⟨⟨Z663,Z5230,Z663,Z663⟩,⟨(R u63 Z1571 63),(R Z6062 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2501 u110 110),Z7023,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z4079,(R Z7734 u28 28),Z4079,Z4079⟩⟩,⟨⟨(R u84 Z904 84),(R Z5401 u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,(R Z6554 u28 28),Z1763,Z1763⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7173 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4475 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4567,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),(R Z5441 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1827,(R (R Z6716 u68 68) u80 80),Z1827,Z1827⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7248 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z289,(R Z4799 u12 12),Z289,Z289⟩,⟨(R u71 Z1175 71),Z5610,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R (R Z6819 u28 28) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3385,(R (R Z7413 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z459,Z4944,Z459,Z459⟩,⟨(R u84 Z1422 84),Z5774,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6922 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3823,Z7607,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z745 71),Z5285,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z6222,Z1637,Z1637⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7063 u74 74),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4248 u60 60),(R Z7758 u28 28),(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4663 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R Z5485 u120 120),Z1054,Z1054⟩,⟨(R u117 Z1905 117),(R (R Z6741 u68 68) u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7278,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4823 u12 12) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1232 u120 120),(R Z5641 u60 60),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z6842 u28 28) u68 68),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3443,(R Z7456 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z594 u68 68) u74 74) u80 80),(R Z4994 u100 100),(R (R (R Z594 u68 68) u74 74) u80 80),(R (R (R Z594 u68 68) u74 74) u80 80)⟩,⟨(R u84 Z1438 84),(R Z5840 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2347 u125 125),(R Z6943 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R Z3983 u12 12),(R Z7649 u28 28),(R Z3983 u12 12),(R Z3983 u12 12)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5338 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6382,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),(R (R Z7118 u28 28) u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z4359 u120 120),Z7788,(R Z4359 u120 120),(R Z4359 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4738 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,Z5516,Z1103,Z1103⟩,⟨Z1954,(R (R Z6764 u68 68) u80 80),Z1954,Z1954⟩,⟨(R u126 Z3201 126),Z7335,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4847 u12 12) u60 60) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,(R (R Z5685 u60 60) u100 100),Z1288,Z1288⟩,⟨(R Z2131 u107 107),(R Z6865 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨Z638,(R Z5045 u60 60),Z638,Z638⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5990 u28 28) u68 68),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2459,(R Z6998 u28 28),Z2459,Z2459⟩,⟨(R Z4030 u12 12),Z7701,(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩,⟨⟨Z873,Z5374,Z873,Z873⟩,⟨Z1738,Z6498,Z1738,Z1738⟩,⟨(R u117 Z2746 117),(R Z7147 u74 74),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨(R Z4423 u100 100),Z7843,(R Z4423 u100 100),(R Z4423 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4777 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5566,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R (R Z6790 u68 68) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3325,Z7377,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z364 71),(R Z4878 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,Z5732,Z1373,Z1373⟩,⟨(R u43 Z2204 43),(R Z6892 u74 74),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3633,(R Z7568 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R Z5244 u120 120),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1582,Z6098,Z1582,Z1582⟩,⟨(R (R Z2506 u80 80) u110 110),Z7035,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z4104,(R Z7738 u28 28),Z4104,Z4104⟩⟩,⟨⟨Z908,(R Z5409 u120 120),Z908,Z908⟩,⟨(R u43 Z1770 43),Z6586,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u126 Z2815 126),(R (R Z7192 u28 28) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4491 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4584 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5452 u60 60) u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1836,(R Z6723 u68 68),Z1836,Z1836⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7253 u28 28),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z293,(R Z4805 u12 12),Z293,Z293⟩,⟨Z1197,(R Z5615 u60 60),Z1197,Z1197⟩,⟨Z2036,(R Z6824 u68 68),Z2036,Z2036⟩,⟨Z3412,(R (R Z7424 u28 28) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z464 u12 12),Z4958,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1426,(R Z5781 u60 60),Z1426,Z1426⟩,⟨Z2310,Z6927,Z2310,Z2310⟩,⟨Z3868,Z7613,Z3868,Z3868⟩⟩,⟨⟨(R u71 Z751 71),Z5293,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6306 u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2589 116),(R (R Z7073 u74 74) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨(R Z4267 u100 100),(R Z7763 u28 28),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4683 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R Z5492 u60 60),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,(R (R Z6745 u68 68) u74 74),Z1919,Z1919⟩,⟨(R u121 Z3046 121),(R Z7294 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4830 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R Z5653 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6847 u28 28) u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3469,(R Z7463 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z599,(R Z5010 u60 60),Z599,Z599⟩,⟨Z1447,(R (R Z5850 u60 60) u120 120),Z1447,Z1447⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6964,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨(R Z3996 u12 12),Z7667,(R Z3996 u12 12),(R Z3996 u12 12)⟩⟩,⟨⟨(R u1 Z827 1),(R Z5350 u60 60),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,Z6406,Z1706,Z1706⟩,⟨Z2652,(R (R Z7128 u28 28) u74 74),Z2652,Z2652⟩,⟨(R Z4374 u100 100),Z7800,(R Z4374 u100 100),(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4744 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5526 u100 100),Z1114,Z1114⟩,⟨Z1963,(R Z6774 u68 68),Z1963,Z1963⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7343 u28 28),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z334,(R Z4853 u12 12),Z334,Z334⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5691 u60 60) u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6874 u68 68),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3521,Z7517,Z3521,Z3521⟩⟩,⟨⟨Z647,(R Z5196 u100 100),Z647,Z647⟩,⟨Z1555,(R Z6006 u68 68),Z1555,Z1555⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7003,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨(R (R Z4042 u12 12) u60 60),Z7709,(R (R Z4042 u12 12) u60 60),(R (R Z4042 u12 12) u60 60)⟩⟩,⟨⟨(R Z887 u20 20),(R Z5380 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,Z6518,Z1755,Z1755⟩,⟨(R u117 Z2757 117),(R Z7153 u74 74),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4782 u12 12) u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5572,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z6798 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,Z7389,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),(R Z4884 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R Z5741 u60 60),Z1379,Z1379⟩,⟨(R (R (R u43 Z2215 43) u59 59) u171 171),(R Z6896 u74 74),(R (R (R u43 Z2215 43) u59 59) u171 171),(R (R (R u43 Z2215 43) u59 59) u171 171)⟩,⟨Z3645,(R Z7588 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z705,(R Z5251 u100 100),Z705,Z705⟩,⟨Z1591,(R Z6126 u74 74),Z1591,Z1591⟩,⟨(R u57 Z2516 57),(R Z7040 u74 74),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R Z4116 u60 60),(R Z7743 u28 28),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨Z928,Z5421,Z928,Z928⟩,⟨(R u43 Z1782 43),Z6626,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u63 Z2830 63),(R Z7198 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4502 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4628,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5466,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1893,(R Z6728 u68 68),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z7265,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z297,(R (R Z4810 u12 12) u120 120),Z297,Z297⟩,⟨(R Z1207 u20 20),(R Z5629 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2047,(R Z6831 u68 68),Z2047,Z2047⟩,⟨Z3420,(R (R Z7445 u28 28) u80 80),Z3420,Z3420⟩⟩,⟨⟨Z525,Z4971,Z525,Z525⟩,⟨Z1430,(R Z5820 u120 120),Z1430,Z1430⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6934 u80 80),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3931,Z7624,Z3931,Z3931⟩⟩,⟨⟨Z774,(R Z5305 u60 60),Z774,Z774⟩,⟨(R u1 Z1663 1),(R Z6338 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R Z7078 u74 74) u80 80),Z2613,Z2613⟩,⟨(R Z4305 u60 60),Z7771,(R Z4305 u60 60),(R Z4305 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4703 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5500 u120 120),Z1077,Z1077⟩,⟨Z1931,(R Z6753 u68 68),Z1931,Z1931⟩,⟨(R u116 Z3105 116),(R Z7299 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4835 u12 12) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),(R (R Z5661 u60 60) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z6851 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3475,(R Z7469 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z621,Z5030,Z621,Z621⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5866 u60 60) u120 120),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2431,Z6985,Z2431,Z2431⟩,⟨(R Z4010 u12 12),Z7682,(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5356 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1718,Z6422,Z1718,Z1718⟩,⟨Z2658,(R (R Z7132 u28 28) u74 74),Z2658,Z2658⟩,⟨Z4391,Z7819,Z4391,Z4391⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4749 u12 12) u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),Z5532,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1972 u110 110),(R (R Z6782 u68 68) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3302 126),(R Z7355 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4860 u12 12),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5700 u60 60) u100 100),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R Z2183 u110 110),(R Z6884 u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3547,(R Z7527 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z652,Z5214,Z652,Z652⟩,⟨(R u63 Z1563 63),(R Z6026 u68 68),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2485,Z7016,Z2485,Z2485⟩,⟨Z4056,Z7723,Z4056,Z4056⟩⟩,⟨⟨Z897,(R Z5395 u60 60),Z897,Z897⟩,⟨(R Z1759 u100 100),(R Z6538 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7163 u74 74),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4462 u60 60)⟩⟩,⟨⟨⟨Z263,(R Z4788 u12 12),Z263,Z263⟩,⟨(R u71 Z1161 71),(R Z5587 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R (R Z6808 u28 28) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3357,(R Z7399 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4891 u12 12) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5762,Z1386,Z1386⟩,⟨(R u43 Z2247 43),Z6901,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3661,(R Z7592 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5256 u60 60) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1603 u127 127),(R Z6158 u74 74),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2542 121),(R Z7046 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4203,(R Z7748 u28 28),Z4203,Z4203⟩⟩,⟨⟨(R Z942 u20 20),(R Z5429 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6658,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2848 u53 53),(R Z7217 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4526⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34594 ok34594)
