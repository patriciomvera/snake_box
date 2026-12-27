import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s25350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822284277342989189172) (lf 57349) (lf 57349)) (node (lf 12148056227) (lf 1130488178931875862) (lf 12148056227) (lf 12148056227)) (node (lf 43985633099844) (lf 972878684917268506) (lf 43985633099844) (lf 43985633099844)) (lf 3309873)) (node (node (lf 221195) (lf 8043735279319965663286) (lf 221195) (lf 221195)) (node (lf 1450159) (lf 138002265931850) (lf 1450159) (lf 1450159)) (node (lf 53332287332425) (lf 972885284000301124) (lf 53332287332425) (lf 53332287332425)) (lf 864793387331960843)) (node (node (lf 29139004497941) (lf 8265123235300205346880) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 855758701360300040) (lf 12416639157) (lf 12416639157)) (lf 7382851682) (lf 819738702581776408)) (node (node (lf 1269787) (lf 1053958868554301524) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 828744804740546580) (lf 15235375299) (lf 15235375299)) (lf 2105595) (lf 10469818396))) (node (node (node (lf 1204359) (lf 918833287546896436) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 1130511268944838682) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 7969849213937586257956) (lf 5302214727) (lf 5302214727)) (lf 3178833)) (node (node (lf 918820095555379332) (lf 100062404050998) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953460909) (lf 666607517010395144) (lf 12953460909) (lf 12953460909)) (node (lf 50033282596890) (lf 1071978769453793374) (lf 50033282596890) (lf 50033282596890)) (lf 981896874993221643)) (node (node (lf 99516071190661) (lf 116555749425224) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515673) (lf 1071931485487497224) (lf 1515673) (lf 1515673)) (lf 62129856929895) (lf 7822338305145354944536)) (node (node (lf 119859250946194) (lf 1008926170815397978) (lf 119859250946194) (lf 119859250946194)) (node (lf 116561454579844) (lf 999900282278887444) (lf 116561454579844) (lf 116561454579844)) (lf 3252619) (lf 819749696892747820))) (node (node (node (lf 4630683653) (lf 1008905279423381556) (lf 4630683653) (lf 4630683653)) (node (lf 1515657) (lf 1130512369261789222) (lf 1515657) (lf 1515657)) (node (lf 62127843418185) (lf 1071957877524906022) (lf 62127843418185) (lf 62127843418185)) (lf 774702707851493400)) (node (node (lf 1187857) (lf 8633995063081749282874) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 7969687068957837836296) (lf 12282388627) (lf 12282388627)) (node (lf 15034212558) (lf 7969885260326791331908) (lf 15034212558) (lf 15034212558)) (lf 123152819290123)) (node (node (lf 10256632912558071889926) (lf 8043735291414593568844) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691405495) (lf 8781316788803793485836) (lf 106115691405495) (lf 106115691405495)) (lf 974947) (lf 10201464856)) (node (node (lf 6375858207) (lf 1130484879457419272) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 7305649325995941199894) (lf 44535120453641) (lf 44535120453641)) (lf 3211535) (lf 8043735273822407524396))) (node (node (node (lf 581639) (lf 8043645207327418089526) (lf 581639) (lf 581639)) (node (lf 3020193804) (lf 16845832272) (lf 3020193804) (lf 3020193804)) (node (lf 1744981) (lf 882802289357127728) (lf 1744981) (lf 1744981)) (lf 1053936877918584843)) (node (node (lf 1812127763) (lf 954868679756546112) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 7305703361494888349704) (lf 34638307581975) (lf 34638307581975)) (lf 15772442819) (lf 94568200896536)) (node (node (lf 119307280507029) (lf 123159530176596) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526449) (lf 891813890684928012) (lf 12953526449) (lf 12953526449)) (lf 1126035161941164210) (lf 810733701679185948)) (node (node (lf 1335331) (lf 1130493675819008012) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 7305793441184017317910) (lf 129206375243971) (lf 129206375243971)) (lf 3195163) (lf 1053936877919060012)))) (node (node (node (node (lf 548869) (lf 864790092018352180) (lf 548869) (lf 548869)) (node (lf 810742502000967812) (lf 138001058545686) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130305886871693) (lf 8191210137324945391642) (lf 130305886871693) (lf 130305886871693)) (lf 3260741)) (node (node (lf 80999653353768227677749252) (lf 8634031089679745056822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564847) (lf 138004682096720) (lf 1564847) (lf 1564847)) (node (lf 12691792317210304249880) (lf 108863999836230) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1053944576446644282)) (node (node (lf 46732801187861) (lf 105560633278528) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639129) (lf 882780299124572168) (lf 12416639129) (lf 12416639129)) (lf 16040960235) (lf 7822284261949826400280)) (node (node (lf 50031738740763) (lf 14630649946) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505150531) (lf 828752501322055700) (lf 55530505150531) (lf 55530505150531)) (lf 7449862207) (lf 981870488190664732))) (node (node (node (lf 1597587) (lf 954862083894837300) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 1130525562596212762) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 891802891542118436) (lf 7449731143) (lf 7449731143)) (lf 3178841)) (node (node (lf 253963) (lf 1053942375879884854) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 6493929528659879837704) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868874) (lf 8191237178713918963774) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 14228185172)) (node (node (lf 117108525670533) (lf 835656) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959832602) (lf 5682263784414951669772) (lf 3959832602) (lf 3959832602)) (lf 7449960551) (lf 918817894384107544)) (node (node (lf 1946370060) (lf 1053962166686498906) (lf 1946370060) (lf 1946370060)) (node (lf 12027628456416746422278) (lf 882786896194338836) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3211529) (lf 8043618180232095678508))) (node (node (node (lf 13221568645) (lf 1053941276368257076) (lf 13221568645) (lf 13221568645)) (node (lf 12550774947) (lf 1130525563401519142) (lf 12550774947) (lf 12550774947)) (node (lf 101553310987325458780586000) (lf 7969876236634862157862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 774704900767711243)) (node (node (lf 3288473609) (lf 119859250413626) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 738665111048454152) (lf 1482805) (lf 1482805)) (node (lf 6510329944) (lf 909835981749305414) (lf 6510329944) (lf 6510329944)) (lf 6346382606463792283672)) (node (node (lf 819738705199775878) (lf 119860458373196) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105565935583414) (lf 7010456379322219577356) (lf 105565935583414) (lf 105565935583414)) (lf 679987) (lf 83569729634328)) (node (node (lf 12953297041) (lf 1130494775062216712) (lf 12953297041) (lf 12953297041)) (node (lf 48933166948361) (lf 855785094336987158) (lf 48933166948361) (lf 48933166948361)) (lf 3326223) (lf 954857686519414828))) (node (node (node (lf 1630343) (lf 864791191529979958) (lf 1630343) (lf 1630343)) (node (lf 15906250925) (lf 1130511271360757822) (lf 15906250925) (lf 15906250925)) (node (lf 396363501956268052) (lf 972874282441506864) (lf 396363501956268052) (lf 396363501956268052)) (lf 918833285130780683)) (node (node (lf 10403094675) (lf 112163071557696) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 8781442887394336833544) (lf 105015642841255) (lf 105015642841255)) (lf 6778798116) (lf 7822230218754297856024)) (node (node (lf 101715094462601) (lf 14227996756) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 999900281742016524) (lf 1597507) (lf 1597507)) (lf 7986798647) (lf 819740900799725596)) (node (node (lf 15235063971) (lf 1130512367516958732) (lf 15235063971) (lf 15235063971)) (node (lf 129207314800843) (lf 7969903249436533407766) (lf 129207314800843) (lf 129207314800843)) (lf 3326235) (lf 819754093060210740)))) (node (node (node (node (lf 286739) (lf 981883680853655604) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 137998776270870) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129756131049612) (lf 828753601907441700) (lf 129756131049612) (lf 129756131049612)) (lf 3227975)) (node (node (lf 95118293082253) (lf 12214632502) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 7305541231908302716936) (lf 1450033) (lf 1450033)) (node (lf 15101272217) (lf 111063023091786) (lf 15101272217) (lf 15101272217)) (lf 12886007872)) (node (node (lf 99516071190675) (lf 13690830920) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 7453376393276635529224) (lf 106115288703129) (lf 106115288703129)) (lf 16040943819) (lf 864774698855563288)) (node (node (lf 102814874558611) (lf 15033303136) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 828759098391920660) (lf 55531042086981) (lf 55531042086981)) (lf 7382745150) (lf 85769423994908))) (node (node (node (lf 872488965) (lf 123157382692916) (lf 872488965) (lf 872488965)) (node (lf 1368201) (lf 1130512369127571492) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 8191147093527231856678) (lf 16040714443) (lf 16040714443)) (lf 3285391)) (node (node (lf 81605370723245044590002182) (lf 864793389747929146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 7453160220494521352200) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 8191246185913173721150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 15033171979)) (node (node (lf 7822122132367603810436) (lf 119853479051336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004372998078618) (lf 828743704692031500) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407344681134) (lf 954846690732048408)) (node (node (lf 86322065875085) (lf 1053965465221365856) (lf 86322065875085) (lf 86322065875085)) (node (lf 113263053914246) (lf 8191246162823429537812) (lf 113263053914246) (lf 113263053914246)) (lf 3326217) (lf 864785693971841068))) (node (node (node (lf 11074183301) (lf 8043618185729653817398) (lf 11074183301) (lf 11074183301)) (node (lf 102266259734690) (lf 1130512369932877872) (lf 102266259734690) (lf 102266259734690)) (node (lf 1728595) (lf 972868784883367974) (lf 1728595) (lf 1728595)) (lf 918820090991050763)) (node (node (lf 1187981) (lf 981886980193992762) (lf 1187981) (lf 1187981)) (node (lf 3557064724) (lf 7305658325498614562824) (lf 3557064724) (lf 3557064724)) (node (lf 17248821471) (lf 8191327255104513048646) (lf 17248821471) (lf 17248821471)) (lf 85772107743256)) (node (node (lf 100065692762246) (lf 128656551526476) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 828753600296828940) (lf 1581121) (lf 1581121)) (lf 2023635) (lf 7822194192156302082076)) (node (node (lf 15100747921) (lf 1130512367248523272) (lf 15100747921) (lf 15100747921)) (node (lf 58829979623499) (lf 101165136740374) (lf 58829979623499) (lf 58829979623499)) (lf 3277077) (lf 128654404042796))) (node (node (node (lf 9739988966106397196292) (lf 100062269603894) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693858444) (lf 1130525565012131902) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530389) (lf 909831590682116158) (lf 119311307530389) (lf 119311307530389)) (lf 98963563118603)) (node (node (lf 12013723795) (lf 8043735284817523802176) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 909828288926007304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 56631493189671) (lf 810731503327019032)) (node (node (lf 12416393365) (lf 1008922871475208276) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 8781505939988143390732) (lf 13356277955) (lf 13356277955)) (lf 2023609) (lf 1008892084880998428)) (node (node (lf 1466531) (lf 1130534357749841932) (lf 1466531) (lf 1466531)) (node (lf 1053962173398221003) (lf 828753601236353050) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3211559) (lf 819754094939258932)))) (node (node (node (node (lf 1106053) (lf 7822338320538517733428) (lf 1106053) (lf 1106053)) (node (lf 12282290339) (lf 1130494776270176282) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 101166076264484) (lf 5436465227) (lf 5436465227)) (lf 3162443)) (node (node (lf 112710479093893) (lf 981884781036519478) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494649641645491191824) (lf 6493920521460625080328) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 50033349713947) (lf 122058139484240) (lf 50033349713947) (lf 50033349713947)) (lf 1053947873035026443)) (node (node (lf 117110136283283) (lf 112157702848584) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622745) (lf 909801896888844296) (lf 12416622745) (lf 12416622745)) (lf 15906726061) (lf 1008889885857742872)) (node (node (lf 102265051635858) (lf 15704342630) (lf 102265051635858) (lf 102265051635858)) (node (lf 117111747289221) (lf 882806691967041556) (lf 117111747289221) (lf 117111747289221)) (lf 3162371) (lf 810742497772208172))) (node (node (node (lf 1409392645) (lf 12080513076) (lf 1409392645) (lf 1409392645)) (node (lf 1351817) (lf 1130500274633703462) (lf 1351817) (lf 1351817)) (node (lf 1071978770998051014) (lf 909828290939273254) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 83571943604235)) (node (node (lf 1433735) (lf 12482838586) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 828747002958528520) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195727) (lf 8191327250706466537534) (lf 123710025195727) (lf 123710025195727)) (lf 917515)) (node (node (lf 7822230220957885309060) (lf 7517012040) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362592311) (lf 7453151215494289850380) (lf 4362592311) (lf 4362592311)) (lf 62129856716849) (lf 123155503644696)) (node (node (lf 4228112411) (lf 7517028452) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 999880487445594132) (lf 44535120453701) (lf 44535120453701)) (lf 3260685) (lf 94565516771372))) (node (node (node (lf 1105927) (lf 837769593765707830) (lf 1105927) (lf 1105927)) (node (lf 128655344124066) (lf 1130534360165761072) (lf 128655344124066) (lf 128655344124066)) (node (lf 14295916691) (lf 972878686393663536) (lf 14295916691) (lf 14295916691)) (lf 85769423388683)) (node (node (lf 1450129) (lf 1053944574500454458) (lf 1450129) (lf 1450129)) (node (lf 99517749035156) (lf 8191102041038283653128) (lf 99517749035156) (lf 99517749035156)) (lf 6913040483) (lf 702645112269930520)) (node (node (lf 48929945346057) (lf 112157031956556) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691389105) (lf 792710505600253964) (lf 106115691389105) (lf 106115691389105)) (lf 2056371) (lf 810733699665920028)) (node (node (lf 123155772539024) (lf 1130525561388253192) (lf 123155772539024) (lf 123155772539024)) (node (lf 99740291233317385788735498) (lf 7231979443291280621590) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3277079) (lf 8634058105779951190060))) (node (node (node (lf 10268778629) (lf 8043699250522946633782) (lf 10268778629) (lf 10268778629)) (node (lf 7449485359) (lf 1130514570432561222) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708308) (lf 1071961177267748926) (lf 118761551708308) (lf 118761551708308)) (lf 1008906378532012043)) (node (node (lf 7748434236364146507923) (lf 12885721152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1071957875511640072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 531485236082262086) (lf 100065759117336)) (node (node (lf 12416393353) (lf 116555078467668) (lf 12416393353) (lf 12416393353)) (node (lf 13624729795) (lf 8191264172823892541452) (lf 13624729795) (lf 13624729795)) (lf 140753998905528) (lf 954848890426392604)) (node (node (lf 55528894341157) (lf 1130507970007253012) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 882806692369694746) (lf 44535388921925) (lf 44535388921925)) (lf 3326247) (lf 8043618184630142189620))))) (node (node (node (node (node (lf 90117) (lf 105565196386356) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 1130493676490096662) (lf 12148121765) (lf 12148121765)) (node (lf 43985633099788) (lf 999900282681540634) (lf 43985633099788) (lf 43985633099788)) (lf 3350935)) (node (node (lf 614411) (lf 8265096208204882935862) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1130525565817438282) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332377) (lf 999906881764573252) (lf 53332287332377) (lf 53332287332377)) (lf 918836583665713163)) (node (node (lf 46731190542357) (lf 8634058116775067467840) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526455) (lf 7969849198544423469064) (lf 12953526455) (lf 12953526455)) (lf 7382851658) (lf 7084387477402337886232)) (node (node (lf 50029725442067) (lf 123159932829786) (lf 50029725442067) (lf 50029725442067)) (node (lf 8338874188302428700867) (lf 7010438369321756573716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2056429) (lf 128653330300956))) (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 1130512368456482842) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 8191210142822503530532) (lf 6375989323) (lf 6375989323)) (lf 3211601)) (node (node (lf 918828891648401540) (lf 1053942375477182518) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 7969660047360073564168) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066907) (lf 7305793463174249873470) (lf 122610245066907) (lf 122610245066907)) (lf 112156897542155)) (node (node (lf 117108257235077) (lf 14630469704) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 8191327221019652587528) (lf 1531963) (lf 1531963)) (lf 7584211051) (lf 8265060162915189489688)) (node (node (lf 1286173) (lf 119853613351002) (lf 1286173) (lf 1286173)) (node (lf 116561924366468) (lf 1071957876316946452) (lf 116561924366468) (lf 116561924366468)) (lf 3293443) (lf 8633895976193365557292))) (node (node (node (lf 9463472261) (lf 98962892423220) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 1130514568285077542) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62128917192781) (lf 7969849215037097885734) (lf 62128917192781) (lf 62128917192781)) (lf 954846689523597323)) (node (node (lf 1140957193) (lf 918836586081779770) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 828752500516749320) (lf 12550824099) (lf 12550824099)) (node (lf 14967062734) (lf 8191246189211708604484) (lf 14967062734) (lf 14967062734)) (lf 128649974808587)) (node (node (lf 10256632915856673923078) (lf 954875277900152908) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691405487) (lf 828744804203675660) (lf 106115691405487) (lf 106115691405487)) (lf 974931) (lf 981868288362102808)) (node (node (lf 10537345169) (lf 1130485978969063432) (lf 10537345169) (lf 10537345169)) (node (lf 48933166964745) (lf 828753600967917590) (lf 48933166964745) (lf 48933166964745)) (lf 3244303) (lf 8265096202707324796972))) (node (node (node (lf 1122439) (lf 864791190724673590) (lf 1122439) (lf 1122439)) (node (lf 26391299260428) (lf 138003206307928) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933972254741) (lf 7969876242132420296752) (lf 48933972254741) (lf 48933972254741)) (lf 94565516541963)) (node (node (lf 3422740499) (lf 12885491776) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 7453277314084833198088) (lf 105015777091751) (lf 105015777091751)) (lf 15772442787) (lf 774702705636900888)) (node (node (lf 10268893321) (lf 14227898452) (lf 10268893321) (lf 10268893321)) (node (lf 17248559289) (lf 909828289194442764) (lf 17248559289) (lf 17248559289)) (lf 2023543) (lf 810733702350274588)) (node (node (lf 2617548835) (lf 1130494775330652172) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 882787995705966614) (lf 129207314784459) (lf 129207314784459)) (lf 3244315) (lf 94565517017132)))) (node (node (node (node (lf 155659) (lf 918833285130944564) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1130507970141470742) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 891797393983979546) (lf 130305886822541) (lf 130305886822541)) (lf 3342661)) (node (node (lf 81000833945388945089052676) (lf 954863184077553718) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1958063) (lf 1130534363252768862) (lf 1958063) (lf 1958063)) (node (lf 15101272277) (lf 972886383511928902) (lf 15101272277) (lf 15101272277)) (lf 1053944574500093963)) (node (node (lf 83417800140907063963435012) (lf 1053947873035337792) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515703) (lf 7969876220142187741192) (lf 1515703) (lf 1515703)) (lf 130307900334283) (lf 105563317338136)) (node (node (lf 85231410240267290920763402) (lf 15033204832) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 828753600833699860) (lf 46734412161093) (lf 46734412161093)) (lf 7919747166) (lf 1008892085283848220))) (node (node (node (lf 1597603) (lf 8634031088580233429044) (lf 1597603) (lf 1597603)) (node (lf 1450151) (lf 1130534358689366042) (lf 1450151) (lf 1450151)) (node (lf 7449862223) (lf 7969885242734605287460) (lf 7449862223) (lf 7449862223)) (lf 3277145)) (node (node (lf 385035) (lf 864793387868880954) (lf 385035) (lf 385035)) (node (lf 3691421747) (lf 828744803935240200) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331868826) (lf 8781532989073698357310) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 14630838362)) (node (node (lf 117110136348821) (lf 15704342600) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325107) (lf 6051198665889813790732) (lf 12819325107) (lf 12819325107)) (lf 110620845065368920025317422) (lf 116558433779736)) (node (node (lf 15944663597068) (lf 119854284456026) (lf 15944663597068) (lf 15944663597068)) (node (lf 98531217785703672605851654) (lf 7969876226739257507860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3227913) (lf 8633913990591875072044))) (node (node (node (lf 10000375941) (lf 837769591081353270) (lf 10000375941) (lf 10000375941)) (node (lf 15772115117) (lf 1130534359494672422) (lf 15772115117) (lf 15772115117)) (node (lf 101553901283135817486237712) (lf 891803991053746214) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 810733698323546123)) (node (node (lf 5435957257) (lf 123157785346106) (lf 5435957257) (lf 5435957257)) (node (lf 3557179428) (lf 7969732104954111623176) (lf 3557179428) (lf 3557179428)) (node (lf 6510329936) (lf 7969903275824812474438) (lf 6510329936) (lf 6510329936)) (lf 6715317487938654404632)) (node (node (lf 83573018345606) (lf 123158993305676) (lf 83573018345606) (lf 83573018345606)) (node (lf 105565935583406) (lf 7453178237092054122508) (lf 105565935583406) (lf 105565935583406)) (lf 64877763379250) (lf 1053925882802765848)) (node (node (lf 15100780689) (lf 1130500272620437512) (lf 15100780689) (lf 15100780689)) (node (lf 48933703852041) (lf 882806692101259286) (lf 48933703852041) (lf 48933703852041)) (lf 3178773) (lf 119858310889516))) (node (node (node (lf 1122313) (lf 954863182198407222) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 1130512370872401982) (lf 11611185293) (lf 11611185293)) (node (lf 46734747664404) (lf 8781650074967428808752) (lf 46734747664404) (lf 46734747664404)) (lf 954862082686615563)) (node (node (lf 12013707411) (lf 918839883811356736) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 855785093397463048) (lf 100617327796375) (lf 100617327796375)) (lf 55531914428452) (lf 98966247473176)) (node (node (lf 119307280507017) (lf 981901273845153876) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 1071957875780075532) (lf 4765294659) (lf 4765294659)) (lf 2023607) (lf 819740901605031964)) (node (node (lf 1368227) (lf 1130514566540247052) (lf 1368227) (lf 1368227)) (node (lf 129207314768067) (lf 972859988790345750) (lf 129207314768067) (lf 129207314768067)) (lf 3178789) (lf 7822239241346715402292)))) (node (node (node (node (lf 548883) (lf 98962892193844) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 1130525562327777302) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062962225558880396) (lf 855785095276511268) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3260743)) (node (node (lf 112710479126669) (lf 12214648886) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446957) (lf 7453115184498247565320) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159866671256) (lf 972888582535184458) (lf 123159866671256) (lf 123159866671256)) (lf 12885426187)) (node (node (lf 117108257235091) (lf 981896874993221704) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526453) (lf 891787498379329544) (lf 12953526453) (lf 12953526453)) (lf 15772442827) (lf 918817891968155672)) (node (node (lf 120407060603027) (lf 835684) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 7231916391796985692180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2105569) (lf 6715425585324827770924))) (node (node (node (lf 1409359877) (lf 12080414772) (lf 1409359877) (lf 1409359877)) (node (lf 1450149) (lf 1130514568150859812) (lf 1450149) (lf 1450149)) (node (lf 14966972615) (lf 855785095410728998) (lf 14966972615) (lf 14966972615)) (lf 3252619)) (node (node (lf 1187975) (lf 864793389882146874) (lf 1187975) (lf 1187975)) (node (lf 3959840803) (lf 675614716265152520) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 8781541996272953114686) (lf 1826911) (lf 1826911)) (lf 819211)) (node (node (lf 7822230220957885309074) (lf 123152013983816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564735) (lf 7010429357724455305228) (lf 1564735) (lf 1564735)) (lf 131407344681134) (lf 8634031073187070640152)) (node (node (lf 10537312397) (lf 123152819322976) (lf 10537312397) (lf 10537312397)) (node (lf 113263053914246) (lf 909808493958610964) (lf 113263053914246) (lf 113263053914246)) (lf 3178765) (lf 11543314476))) (node (node (node (lf 13221666949) (lf 837769592960401462) (lf 13221666949) (lf 13221666949)) (node (lf 128654538801314) (lf 1130514568956166192) (lf 128654538801314) (lf 128654538801314)) (node (lf 6107603027) (lf 8781650069469870669862) (lf 6107603027) (lf 6107603027)) (lf 954848888546885643)) (node (node (lf 11879456909) (lf 8634058113476532584506) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 7453232278088559411208) (lf 99517816152213) (lf 99517816152213)) (node (lf 17248821465) (lf 8781623065464292442182) (lf 17248821465) (lf 17248821465)) (lf 8043483061248158040088)) (node (node (lf 1253401) (lf 13691125836) (lf 1253401) (lf 1253401)) (node (lf 4362584112) (lf 7969741114352389636108) (lf 4362584112) (lf 4362584112)) (lf 2023603) (lf 94568469331996)) (node (node (lf 15101075609) (lf 1130514566271811592) (lf 15101075609) (lf 15101075609)) (node (lf 99739700883462732043010058) (lf 972878684648833046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3162391) (lf 11543642156))) (node (node (node (lf 79791760533807327459983364) (lf 1053942375476953142) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 1130534361105285182) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 104465953325118) (lf 117112149942421) (lf 117112149942421)) (lf 12214919222)) (node (node (lf 14161207443) (lf 8265096213702441074752) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 101164197216264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 65428391780391) (lf 6863008534118911098904)) (node (node (lf 14563877013) (lf 1008922871609426004) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 7969876222341210996748) (lf 13624713411) (lf 13624713411)) (lf 2105561) (lf 8043735265026314502172)) (node (node (lf 1859747) (lf 1130488178797658132) (lf 1859747) (lf 1859747)) (node (lf 1053962173263995074) (lf 8191102050933888303130) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3227943) (lf 8633895980591412068404)))) (node (node (node (node (lf 1204357) (lf 112162266251316) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 1130500273828397082) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 972878685588357156) (lf 5436465223) (lf 5436465223)) (lf 3195211)) (node (node (lf 112711552835717) (lf 981884781170737206) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678096) (lf 828743704423596040) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51683154083914) (lf 130854232637520) (lf 51683154083914) (lf 51683154083914)) (lf 105560632983563)) (node (node (lf 86321931657349) (lf 14227767368) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 7969903241739952013320) (lf 12953526425) (lf 12953526425)) (lf 15906480301) (lf 83569595187224)) (node (node (lf 119857237680274) (lf 917606) (lf 119857237680274) (lf 119857237680274)) (node (lf 116561924366530) (lf 891813891221798932) (lf 116561924366530) (lf 116561924366530)) (lf 3187075) (lf 7084369473998944649260))) (node (node (node (lf 2483134469) (lf 981883681524891700) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 138001058676774) (lf 12416589961) (lf 12416589961)) (node (lf 53331750412361) (lf 101166210482214) (lf 53331750412361) (lf 53331750412361)) (lf 100064618266635)) (node (node (lf 1695879) (lf 7822338323837052616762) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 7231817306008113594376) (lf 12148170899) (lf 12148170899)) (node (lf 123160269373646) (lf 8781623061066245931070) (lf 123160269373646) (lf 123160269373646)) (lf 119854284357643)) (node (node (lf 30238650343447) (lf 128649974825032) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576148527) (lf 666609716033650700) (lf 34638576148527) (lf 34638576148527)) (lf 7584202832) (lf 10201366552)) (node (node (lf 6375596059) (lf 128650377511012) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 7010456384819777716246) (lf 48933166964805) (lf 48933166964805)) (lf 3293453) (lf 112161729380396))) (node (node (node (lf 73735) (lf 864791188845625398) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 138001461477438) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 999900284157935664) (lf 14698569923) (lf 14698569923)) (lf 918828887084204043)) (node (node (lf 1204243) (lf 102262098411578) (lf 1204243) (lf 1204243)) (node (lf 101167217803412) (lf 828759097586614280) (lf 101167217803412) (lf 101167217803412)) (lf 7181475939) (lf 6641602569237720039448)) (node (node (lf 48929945329673) (lf 112157703045196) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575609) (lf 7969786150348663422988) (lf 12953575609) (lf 12953575609)) (lf 1859795) (lf 7822230220953321111580)) (node (node (lf 123158188490904) (lf 1130534357481406472) (lf 123158188490904) (lf 123158188490904)) (node (lf 120410416455883) (lf 7969849206241004863510) (lf 120410416455883) (lf 120410416455883)) (lf 3293463) (lf 981879284283686956))) (node (node (node (lf 10268844169) (lf 918834386253217846) (lf 10268844169) (lf 10268844169)) (node (lf 4228243495) (lf 138001997496390) (lf 4228243495) (lf 4228243495)) (node (lf 117112082825364) (lf 891820490707484740) (lf 117112082825364) (lf 117112082825364)) (lf 1053942375476805643)) (node (node (lf 1220629) (lf 12885737536) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 7231979435594699227144) (lf 106115288719541) (lf 106115288719541)) (lf 531485236082262054) (lf 8043600154838469885976)) (node (node (lf 14563877001) (lf 116555749556308) (lf 14563877001) (lf 14563877001)) (node (lf 14161600707) (lf 8781559983183671934988) (lf 14161600707) (lf 14161600707)) (lf 2056427) (lf 119857237147676)) (node (node (lf 10773132750418740527108) (lf 1130512368053829652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921869) (lf 891813891624452122) (lf 44535388921869) (lf 44535388921869)) (lf 3178801) (lf 837768493448773684))))) (node (node (node (node (node (lf 155653) (lf 864790091213045812) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 1130494776001740822) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871749) (lf 1071957876719599642) (lf 130305886871749) (lf 130305886871749)) (lf 3195205)) (node (node (lf 1155085) (lf 954863183272247350) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1130534361910591562) (lf 16040468655) (lf 16040468655)) (node (lf 48933972287513) (lf 1071964475802632260) (lf 48933972287513) (lf 48933972287513)) (lf 12482723851)) (node (node (lf 29138736029701) (lf 981890279399964736) (lf 29138736029701) (lf 29138736029701)) (node (lf 106115288719513) (lf 8781505937789120135176) (lf 106115288719513) (lf 106115288719513)) (lf 7181451338) (lf 102264782405656)) (node (node (lf 50031738724379) (lf 14630551642) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 7453160227091591118868) (lf 1613893) (lf 1613893)) (lf 2105581) (lf 10469900316))) (node (node (node (lf 1597575) (lf 8265096207105371308084) (lf 1597575) (lf 1597575)) (node (lf 1368229) (lf 1130514567479771162) (lf 1368229) (lf 1368229)) (node (lf 7449731147) (lf 882795692287361060) (lf 7449731147) (lf 7449731147)) (lf 3244369)) (node (node (lf 918828892453707908) (lf 100063075139638) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953460881) (lf 8191020976244990836744) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 882809985938522174) (lf 122610245001371) (lf 122610245001371)) (lf 1053954470104891403)) (node (node (lf 117110136316053) (lf 15033172040) (lf 117110136316053) (lf 117110136316053)) (node (lf 4161232946) (lf 8781623031379431981064) (lf 4161232946) (lf 4161232946)) (lf 7584211047) (lf 918817893578801176)) (node (node (lf 15944730714125) (lf 1053962166686482522) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 855765298430066708) (lf 1630279) (lf 1630279)) (lf 3318163) (lf 819749697698054188))) (node (node (node (lf 10000343173) (lf 98963563511860) (lf 10000343173) (lf 10000343173)) (node (lf 12550791341) (lf 137999850012710) (lf 12550791341) (lf 12550791341)) (node (lf 62128917192777) (lf 8191210143922015158310) (lf 62128917192777) (lf 62128917192777)) (lf 10201653272)) (node (node (lf 3288473613) (lf 116560715481146) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 7305649318299359805448) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 972885277557784644) (lf 1843297) (lf 1843297)) (lf 7517011979)) (node (node (lf 10256632915856606773254) (lf 954875278034370636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911309487) (lf 7010438364923710062604) (lf 105015911309487) (lf 105015911309487)) (lf 811091) (lf 981868288496320536)) (node (node (lf 12953297049) (lf 1130488177992351752) (lf 12953297049) (lf 12953297049)) (node (lf 48933703852101) (lf 747680006884605974) (lf 48933703852101) (lf 48933703852101)) (lf 3260687) (lf 954857685848326188))) (node (node (node (lf 1237127) (lf 864791190858891318) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 138003608961118) (lf 11879686309) (lf 11879686309)) (node (lf 48384216547396) (lf 891809488611885104) (lf 48384216547396) (lf 48384216547396)) (lf 864790088797028363)) (node (node (lf 5570224147) (lf 105559827742784) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 792708306576998408) (lf 105015777091735) (lf 105015777091735)) (lf 128658095751330) (lf 6715425574329711493144)) (node (node (lf 12416393367) (lf 14227914836) (lf 12416393367) (lf 12416393367)) (node (lf 17248559281) (lf 101164465651724) (lf 17248559281) (lf 17248559281)) (lf 974951) (lf 7822239228152575868956)) (node (node (lf 1351843) (lf 1130500272888872972) (lf 1351843) (lf 1351843)) (node (lf 120410416439491) (lf 891795194960723990) (lf 120410416439491) (lf 120410416439491)) (lf 3277083) (lf 6863008549512073887796)))) (node (node (node (node (lf 286731) (lf 954862082686779444) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 1130512368188047382) (lf 56628540137507) (lf 56628540137507)) (node (lf 129756131049668) (lf 909811792493494298) (lf 129756131049668) (lf 129756131049668)) (lf 3162439)) (node (node (lf 81000834017446539126980612) (lf 119858981978166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 5460866824533992112136) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493337) (lf 999907981276201030) (lf 123709622493337) (lf 123709622493337)) (lf 102262098051083)) (node (node (lf 83418980732527781374738436) (lf 1053947873438023744) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639129) (lf 8191237149027105013768) (lf 12416639129) (lf 12416639129)) (lf 15906726091) (lf 8043645190834743672856)) (node (node (lf 85232590831888008332066826) (lf 15033221216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 7231871355800711905300) (lf 55530505183301) (lf 55530505183301)) (lf 7919747134) (lf 1008892085954936860))) (node (node (node (lf 873787397950718084) (lf 954862084565925940) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416508041) (lf 1130494776941264932) (lf 12416508041) (lf 12416508041)) (node (lf 13893198023) (lf 972867685371740196) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 385031) (lf 105565599039546) (lf 385031) (lf 385031)) (node (lf 3959857203) (lf 7010438362724686807048) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331803290) (lf 891817185193279550) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 14630469643)) (node (node (lf 117110136283269) (lf 917576) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 6124985642184786214924) (lf 105015911276699) (lf 105015911276699)) (lf 16040935630) (lf 8043735262827291246616)) (node (node (lf 10537361557) (lf 1053962167089184858) (lf 10537361557) (lf 10537361557)) (node (lf 12027736546106405347334) (lf 891794095449096212) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3260681) (lf 105564659515436))) (node (node (node (lf 11074117765) (lf 7527109351664846848054) (lf 11074117765) (lf 11074117765)) (node (lf 12550791331) (lf 138001058758704) (lf 12550791331) (lf 12550791331)) (node (lf 101553901350691461298487312) (lf 7969885243834116915238) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 837755296490422283)) (node (node (lf 5436219409) (lf 12483067962) (lf 5436219409) (lf 5436219409)) (node (lf 3557179412) (lf 828753600028393480) (lf 3557179412) (lf 3557179412)) (node (lf 6510280784) (lf 972886377069412422) (lf 6510280784) (lf 6510280784)) (lf 7084252369413516525592)) (node (node (lf 819738705199775878) (lf 13691027532) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105565935550638) (lf 8191048000041778364428) (lf 105565935550638) (lf 105565935550638)) (lf 2056439) (lf 83570400722968)) (node (node (lf 15101075613) (lf 138001058430984) (lf 15101075613) (lf 15101075613)) (node (lf 1663051) (lf 891813891356016662) (lf 1663051) (lf 1663051)) (lf 3195157) (lf 11543543852))) (node (node (node (lf 40133852209157) (lf 12214403126) (lf 40133852209157) (lf 40133852209157)) (node (lf 15906218125) (lf 1130514569895690302) (lf 15906218125) (lf 15906218125)) (node (lf 48384216432660) (lf 882809992917844030) (lf 48384216432660) (lf 48384216432660)) (lf 98962757812235)) (node (node (lf 14161191059) (lf 918839884616663104) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 882806691161735176) (lf 105015642742935) (lf 105015642742935)) (lf 6778552356) (lf 810731502521712664)) (node (node (lf 119309428007063) (lf 8634058127770183745620) (lf 119309428007063) (lf 119309428007063)) (node (lf 5033730115) (lf 7453340366678639755276) (lf 5033730115) (lf 5033730115)) (lf 2105591) (lf 7822284264148849655836)) (node (node (lf 12013854883) (lf 137998105182220) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300482) (lf 1071939182068891670) (lf 981897982156300482) (lf 981897982156300482)) (lf 3195173) (lf 100067638165556)))) (node (node (node (node (lf 548899) (lf 1053941275965325364) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 1130534358420930582) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129756131000460) (lf 882806693040783396) (lf 129756131000460) (lf 129756131000460)) (lf 3293511)) (node (node (lf 112711552868493) (lf 128655075131446) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 630578719991365640) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 999910180299456586) (lf 1794139) (lf 1794139)) (lf 981890277923356683)) (node (node (lf 99516339626131) (lf 112156897542216) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 7969885227341442498568) (lf 12416622745) (lf 12416622745)) (lf 9224444023324234498250) (lf 954846689523990552)) (node (node (lf 120409073885339) (lf 15704342628) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681079912863791333380) (lf 792714903646765076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2105537) (lf 7822230229749414133804))) (node (node (node (lf 2483101701) (lf 12080431156) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 1130525563267301412) (lf 12416491657) (lf 12416491657)) (node (lf 16040714439) (lf 882806693175001126) (lf 16040714439) (lf 16040714439)) (lf 3187075)) (node (node (lf 1433745) (lf 8633941019886220738618) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 7969669054559328321544) (lf 12282405043) (lf 12282405043)) (node (lf 6510338139) (lf 972881979022901310) (lf 6510338139) (lf 6510338139)) (lf 835595)) (node (node (lf 7822230218758660702340) (lf 6845923400) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738356244535) (lf 7231790286609372577804) (lf 35738356244535) (lf 35738356244535)) (lf 16040706222) (lf 954846691403137048)) (node (node (lf 86321998758028) (lf 123152819339360) (lf 86321998758028) (lf 86321998758028)) (node (lf 13356253318) (lf 7969903248337021779988) (lf 13356253318) (lf 13356253318)) (lf 3195149) (lf 94564845682732))) (node (node (node (lf 13221798021) (lf 837769593094619190) (lf 13221798021) (lf 13221798021)) (node (lf 128655344124076) (lf 138000521101360) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698586323) (lf 891813893100847152) (lf 14698586323) (lf 14698586323)) (lf 10470088732)) (node (node (lf 1187977) (lf 981886980865081402) (lf 1187977) (lf 1187977)) (node (lf 101167217918116) (lf 747672310303211528) (lf 101167217918116) (lf 101167217918116)) (node (lf 140752589668568) (lf 999917870841004112) (lf 140752589668568) (lf 140752589668568)) (lf 702645111464624152)) (node (node (lf 13745439023113) (lf 8634058123372137234508) (lf 13745439023113) (lf 13745439023113)) (node (lf 532542) (lf 8191102043237306908684) (lf 532542) (lf 532542)) (lf 2056419) (lf 6715425576528734748700)) (node (node (lf 15101075601) (lf 137997836746760) (lf 15101075601) (lf 15101075601)) (node (lf 99740291179273090748661770) (lf 999900282413105174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3211543) (lf 981879283478380588))) (node (node (node (lf 9740205138888510980100) (lf 7822338321638029361206) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 1130525565414785092) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 972881985465417790) (lf 119311307415701) (lf 119311307415701)) (lf 981884780365135883)) (node (node (lf 12013756563) (lf 119859653066816) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 972878683709308936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029808136231) (lf 7084369463003828371480)) (node (node (lf 119307280490633) (lf 8634085149367948017748) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161584323) (lf 891789697402585100) (lf 14161584323) (lf 14161584323)) (lf 2105529) (lf 954848889621086236)) (node (node (lf 1351717) (lf 1130494775867523092) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 828759098794573850) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3260711) (lf 819754095744565300)))) (node (node (node (node (lf 1335429) (lf 918833286741590068) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 138001058578458) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 1071957877390688292) (lf 6376005711) (lf 6376005711)) (lf 3244363)) (node (node (lf 112711552966797) (lf 8634058111277509328950) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 7010429355525432049672) (lf 11879702701) (lf 11879702701)) (node (lf 51683154083866) (lf 999917876880851032) (lf 51683154083866) (lf 51683154083866)) (lf 1105992)) (node (node (lf 99516339658901) (lf 1008922871206674504) (lf 99516339658901) (lf 99516339658901)) (node (lf 1581241) (lf 972852292208951304) (lf 1581241) (lf 1581241)) (lf 130307833036972) (lf 83569729404952)) (node (node (lf 119859250954395) (lf 15704391786) (lf 119859250954395) (lf 119859250954395)) (node (lf 954875284410613892) (lf 101165002522644) (lf 954875284410613892) (lf 954875284410613892)) (lf 3195139) (lf 100067101294636))) (node (node (node (lf 4630618117) (lf 981883681659109428) (lf 4630618117) (lf 4630618117)) (node (lf 1515697) (lf 1130507971215212582) (lf 1515697) (lf 1515697)) (node (lf 62127843434569) (lf 972878685722574886) (lf 62127843434569) (lf 62127843434569)) (lf 9060286475)) (node (node (lf 1695919) (lf 8043699252721969889338) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 7305604282303086018568) (lf 12550856883) (lf 12550856883)) (node (lf 15034212570) (lf 8781650082664010203198) (lf 15034212570) (lf 15034212570)) (lf 1053965465221333003)) (node (node (lf 84022336846697872777953286) (lf 128650377510984) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 7969660049559096819724) (lf 4228341815) (lf 4228341815)) (lf 7584202800) (lf 10201382936)) (node (node (lf 4228112407) (lf 128650377511014) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 8191048005539336503318) (lf 40136939708425) (lf 40136939708425)) (lf 3326221) (lf 8043699245025388494892))) (node (node (node (lf 188423) (lf 7527136373262611120182) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 138001998348358) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1071957878195994672) (lf 14698569875) (lf 14698569875)) (lf 11543830572)) (node (node (lf 1543675923) (lf 1053944574903140410) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 7010555456314998652936) (lf 1499191) (lf 1499191)) (lf 6778806339) (lf 774702703623634968)) (node (node (lf 10268893333) (lf 1053954470105104460) (lf 10268893333) (lf 10268893333)) (node (lf 12953575601) (lf 855785093665898508) (lf 12953575601) (lf 12953575601)) (lf 1859763) (lf 98966515908636)) (node (node (lf 123158188490896) (lf 1130485979237498892) (lf 123158188490896) (lf 123158188490896)) (node (lf 129206509478091) (lf 8191210135125922136086) (lf 129206509478091) (lf 129206509478091)) (lf 3326231) (lf 1008900881242652716))) (node (node (node (lf 684626317392527492) (lf 918834387058524214) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 1130525565549002822) (lf 7449468967) (lf 7449468967)) (node (lf 118761551593620) (lf 909834889216999492) (lf 118761551593620) (lf 118761551593620)) (lf 100064618741814)) (node (node (lf 29138736029715) (lf 128655746220096) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416639157) (lf 7305766411889671651336) (lf 12416639157) (lf 12416639157)) (lf 1925227) (lf 819738701776470040)) (node (node (lf 14564139161) (lf 1053958868151615572) (lf 14564139161) (lf 14564139161)) (node (lf 15235342531) (lf 972854491232206860) (lf 15235342531) (lf 15235342531)) (lf 2056411) (lf 123155772080156)) (node (node (lf 10773348923200854310916) (lf 1130514567077117972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 909828290133966874) (lf 42336231399437) (lf 42336231399437)) (lf 3211569) (lf 8633913994989921583156))))) (node (node (node (node (node (lf 286725) (lf 8633941016587685855284) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 1130500273559961622) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 855768596964950042) (lf 112713566560397) (lf 112713566560397)) (lf 3227973)) (node (node (lf 42334217805837) (lf 954863183406465078) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433767) (lf 138003608223824) (lf 1433767) (lf 1433767)) (node (lf 53332287234073) (lf 909835988728627270) (lf 53332287234073) (lf 53332287234073)) (lf 981886979388424203)) (node (node (lf 46732801155093) (lf 1008911876358930496) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526455) (lf 7305793433487435923464) (lf 12953526455) (lf 12953526455)) (lf 131407546245347) (lf 8633913979596758794264)) (node (node (lf 50029859659795) (lf 14630568026) (lf 50029859659795) (lf 50029859659795)) (node (lf 55530236715075) (lf 675621313334919188) (lf 55530236715075) (lf 55530236715075)) (lf 17181917420) (lf 8265123215508996046876))) (node (node (node (lf 1335443) (lf 954862083760619572) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 137999044706330) (lf 12416589991) (lf 12416589991)) (node (lf 6375989319) (lf 7969876235535350530084) (lf 6375989319) (lf 6375989319)) (lf 3342673)) (node (node (lf 253969) (lf 1053942375477198902) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 8781316786604770230280) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 7969876249829001691198) (lf 120410684874907) (lf 120410684874907)) (lf 112157702848523)) (node (node (lf 99516339626117) (lf 819272) (lf 99516339626117) (lf 99516339626117)) (node (lf 4161232922) (lf 5534689831825006821388) (lf 4161232922) (lf 4161232922)) (lf 62129856897071) (lf 918817893713018904)) (node (node (lf 15944663597068) (lf 119854284439642) (lf 15944663597068) (lf 15944663597068)) (node (lf 56629748359235) (lf 7969849205141493235732) (lf 56629748359235) (lf 56629748359235)) (lf 3178761) (lf 7822257251347178405932))) (node (node (node (lf 11074084997) (lf 98963563528244) (lf 11074084997) (lf 11074084997)) (node (lf 15772016813) (lf 1130522264866586662) (lf 15772016813) (lf 15772016813)) (node (lf 53331750363153) (lf 882796791798988838) (lf 53331750363153) (lf 53331750363153)) (lf 981868287690473483)) (node (node (lf 5435957261) (lf 8265096210403906191418) (lf 5435957261) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 7453223270889304653832) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332690018385) (lf 999906875724660804) (lf 53332690018385) (lf 53332690018385)) (lf 128650377510923)) (node (node (lf 100615582834835) (lf 954875278705459276) (lf 100615582834835) (lf 100615582834835)) (node (lf 864796144299327662) (lf 828747003226963980) (lf 864796144299327662) (lf 864796144299327662)) (lf 811059) (lf 1008889886931681304)) (node (node (lf 15100780697) (lf 1130493675550572552) (lf 15100780697) (lf 15100780697)) (node (lf 44535120437257) (lf 8191102048734865047574) (lf 44535120437257) (lf 44535120437257)) (lf 3293455) (lf 8634031084182186917932))) (node (node (node (lf 1368199) (lf 8633941017687197483062) (lf 1368199) (lf 1368199)) (node (lf 11879686285) (lf 138004682702958) (lf 11879686285) (lf 11879686285)) (node (lf 48384216547348) (lf 7969885249331675054128) (lf 48384216547348) (lf 48384216547348)) (lf 98960878764043)) (node (node (lf 10134659219) (lf 7822338327135587500096) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 7969786148149640167432) (lf 101717107859607) (lf 101717107859607)) (lf 6778798148) (lf 7527082313574408159256)) (node (node (lf 14563877015) (lf 128657088397396) (lf 14563877015) (lf 14563877015)) (node (lf 1153027620231119024) (lf 972878683977744396) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 974903) (lf 100066027552796)) (node (node (lf 12013838499) (lf 1130507969470382092) (lf 12013838499) (lf 12013838499)) (node (lf 129206509461699) (lf 7969885235038023893014) (lf 129206509461699) (lf 129206509461699)) (lf 3293467) (lf 7084369478396991160372)))) (node (node (node (node (lf 548875) (lf 12080185396) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1130514567211335702) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713499443340) (lf 972862187813601306) (lf 112713499443340) (lf 112713499443340)) (lf 3211591)) (node (node (lf 81000834017453136196747268) (lf 123157516910646) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040583343) (lf 828739306377019400) (lf 16040583343) (lf 16040583343)) (node (lf 14564368537) (lf 1071965575314260038) (lf 14564368537) (lf 14564368537)) (lf 918839882200645643)) (node (node (lf 83418980840614172431630340) (lf 954875276826345544) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526453) (lf 8781532959386884407304) (lf 12953526453) (lf 12953526453)) (lf 16040943843) (lf 864774698050256920)) (node (node (lf 85232590957989897410068490) (lf 128657893703776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 747678907372978196) (lf 55531042054213) (lf 55531042054213)) (lf 7919616062) (lf 1053928081826037788))) (node (node (node (lf 1089541) (lf 119858847760436) (lf 1089541) (lf 1089541)) (node (lf 1515687) (lf 1130500274499485732) (lf 1515687) (lf 1515687)) (node (lf 14966972619) (lf 828759099599880230) (lf 14966972619) (lf 14966972619)) (lf 3162479)) (node (node (lf 647215) (lf 8043645209526441345082) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 7305586267904576503816) (lf 3557187603) (lf 3557187603)) (node (lf 1126020317460381850) (lf 7969885257028256448574) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 15033491552)) (node (node (lf 6641530511650192507012) (lf 1008926169741606984) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819325083) (lf 6493920523659648335884) (lf 12819325083) (lf 12819325083)) (lf 16040935598) (lf 954846690597830680)) (node (node (lf 10537361549) (lf 123152148234336) (lf 10537361549) (lf 10537361549)) (node (lf 12027736546106338197510) (lf 7969885233938512265236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3293449) (lf 8633941012189639344172))) (node (node (node (lf 13221601413) (lf 102266795671606) (lf 13221601413) (lf 13221601413)) (node (lf 15772115107) (lf 1130507971886301232) (lf 15772115107) (lf 15772115107)) (node (lf 101553901350691461298454544) (lf 8191264187117543702566) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 864776894657298443)) (node (node (lf 9731940489) (lf 12483084346) (lf 9731940489) (lf 9731940489)) (node (lf 29140413874196) (lf 7231871349203642138632) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101321433) (lf 999907975236288582) (lf 15101321433) (lf 15101321433)) (lf 702645109585575960)) (node (node (lf 100065759912070) (lf 13691043916) (lf 100065759912070) (lf 100065759912070)) (node (lf 105015844192430) (lf 8781343810401557757964) (lf 105015844192430) (lf 105015844192430)) (lf 2023651) (lf 6641602571436743295004)) (node (node (lf 12953264273) (lf 1130507969201946632) (lf 12953264273) (lf 12953264273)) (node (lf 50032947060803) (lf 909828289865531414) (lf 50032947060803) (lf 50032947060803)) (lf 3227925) (lf 11543560236))) (node (node (node (lf 40133852274697) (lf 981884780365283382) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 138001460625470) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 891817192172601406) (lf 119311307530437) (lf 119311307530437)) (lf 1053941275965161483)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 891813890416492552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 61029808365607) (lf 810731502655930392)) (node (node (lf 10268876937) (lf 981901274516242516) (lf 10268876937) (lf 10268876937)) (node (lf 5033746499) (lf 8191210129628363997196) (lf 5033746499) (lf 5033746499)) (lf 2023641) (lf 8265006121918684200988)) (node (node (lf 15235080355) (lf 1130525561656688652) (lf 15235080355) (lf 15235080355)) (node (lf 1053955576194228418) (lf 7305649328194964455450) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3162407) (lf 8043600170231632674868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98963563282484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1130493676758532122) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 891813892295540772) (lf 1695823) (lf 1695823)) (lf 3342663)) (node (node (lf 95118293049477) (lf 12214730806) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 7969624018563054534664) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 118759604551760) (lf 52232909840411) (lf 52232909840411)) (lf 1008911876090232843)) (node (node (lf 117108525670547) (lf 112157031759944) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515701) (lf 8191246156226359771144) (lf 1515701) (lf 1515701)) (lf 15906726093) (lf 10201137176)) (node (node (lf 120409073868947) (lf 917604) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289283) (lf 855785094202769428) (lf 117111747289283) (lf 117111747289283)) (lf 17248821441) (lf 8043591158634331406380))) (node (node (node (lf 4630585349) (lf 128654940913716) (lf 4630585349) (lf 4630585349)) (node (lf 1515685) (lf 1130534359360454692) (lf 1515685) (lf 1515685)) (node (lf 16040845519) (lf 891813892429758502) (lf 16040845519) (lf 16040845519)) (lf 3219847)) (node (node (lf 1695889) (lf 864793390553235514) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 8781325793804024987656) (lf 12550840499) (lf 12550840499)) (node (lf 6510338079) (lf 1071961172301447230) (lf 6510338079) (lf 6510338079)) (lf 1106032)) (node (node (lf 7822230220957683957892) (lf 128649974808648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592315) (lf 7305577262904345001996) (lf 4362592315) (lf 4362592315)) (lf 131407344681134) (lf 119856968712216)) (node (node (lf 2080595991) (lf 128649974825060) (lf 2080595991) (lf 2080595991)) (node (lf 13826056326) (lf 972858889278717972) (lf 13826056326) (lf 13826056326)) (lf 3244301) (lf 1053936877918814252))) (node (node (node (lf 7231862348606289805445) (lf 8633913996089433210934) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128655344107682) (lf 1130525564072607792) (lf 128655344107682) (lf 128655344107682)) (node (lf 14295916739) (lf 101166881570864) (lf 14295916739) (lf 14295916739)) (lf 1053928081825431563)) (node (node (lf 11879456905) (lf 8634085135074296856634) (lf 11879456905) (lf 11879456905)) (node (lf 101167217918100) (lf 7969741112153366380552) (lf 101167217918100) (lf 101167217918100)) (node (lf 1859683) (lf 1071975465952673872) (lf 1859683) (lf 1859683)) (lf 702645111598841880)) (node (node (lf 48929945346069) (lf 981896876469731404) (lf 48929945346069) (lf 48929945346069)) (node (lf 532528) (lf 828759097855049740) (lf 532528) (lf 532528)) (lf 2056403) (lf 7084360458003596869660)) (node (node (lf 105563586494608) (lf 1130522262853320712) (lf 105563586494608) (lf 105563586494608)) (node (lf 99740291233317385855918090) (lf 1071957876451164182) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3227927) (lf 981879283612598316))) (node (node (node (lf 9740205143287027277830) (lf 112162400469046) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228259887) (lf 1130534361507938372) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708356) (lf 999903583229689918) (lf 118761551708356) (lf 118761551708356)) (lf 1008906381149601846)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 999900281473581064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 65427854647335) (lf 7822239225953552613400)) (node (node (lf 119309428007061) (lf 1008922872280514644) (lf 119309428007061) (lf 119309428007061)) (node (lf 15235326147) (lf 7969885229540465754124) (lf 15235326147) (lf 15235326147)) (lf 1777849) (lf 954848889755303964)) (node (node (lf 55528894275619) (lf 1130500273425743892) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 855785094605422618) (lf 1679437) (lf 1679437)) (lf 3309863) (lf 7084387492795500675124)))) (node (node (node (node (lf 1597573) (lf 918833286875807796) (lf 1597573) (lf 1597573)) (node (lf 11879637157) (lf 1130507970409906202) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 7305766427282834440228) (lf 7449747535) (lf 7449747535)) (lf 3342667)) (node (node (lf 774704907479523460) (lf 981884781841825846) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953460911) (lf 7305577260705321746440) (lf 12953460911) (lf 12953460911)) (node (lf 51683154018330) (lf 1071975470918910040) (lf 51683154018330) (lf 51683154018330)) (lf 589835)) (node (node (lf 117108525703317) (lf 116555078336584) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 999873890375827464) (lf 12953526425) (lf 12953526425)) (lf 1957999) (lf 83570400493592)) (node (node (lf 981886983818403986) (lf 1008926170144309338) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 112163408068740) (lf 972878684514615316) (lf 112163408068740) (lf 112163408068740)) (lf 3227907) (lf 8043600165833586163756))) (node (node (node (lf 2483200005) (lf 981883682330198068) (lf 2483200005) (lf 2483200005)) (node (lf 1450121) (lf 1130511269750145062) (lf 1450121) (lf 1450121)) (node (lf 53331750395977) (lf 999900283486847014) (lf 53331750395977) (lf 53331750395977)) (lf 1105931)) (node (node (lf 113261375783046) (lf 918836585410691130) (lf 113261375783046) (lf 113261375783046)) (node (lf 12282388643) (lf 693629114774667272) (lf 12282388643) (lf 12282388643)) (node (lf 123160269373646) (lf 891820483728162884) (lf 123160269373646) (lf 123160269373646)) (lf 123154362925152)) (node (node (lf 10256524826167014998022) (lf 116561923440716) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228341791) (lf 8191020978444014092300) (lf 4228341791) (lf 4228341791)) (lf 7583957040) (lf 128653061865496)) (node (node (lf 6375596055) (lf 1130480481410842632) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 828752501456273430) (lf 48933703852103) (lf 48933703852103)) (lf 3162383) (lf 116559775957036))) (node (node (node (lf 319495) (lf 105565330604086) (lf 319495) (lf 319495)) (node (lf 3221594124) (lf 138002266783818) (lf 3221594124) (lf 3221594124)) (node (lf 981901281160872082) (lf 7969849220534656024624) (lf 981901281160872082) (lf 981901281160872082)) (lf 1008900880973791243)) (node (node (lf 1812111379) (lf 918839882200711232) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 7231916385199915925512) (lf 34638307680295) (lf 34638307680295)) (lf 7181492323) (lf 7822194189957278826520)) (node (node (lf 84122774184073) (lf 119860995244116) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559295) (lf 882806691430170636) (lf 17248559295) (lf 17248559295)) (lf 1728691) (lf 810733701544968220)) (node (node (lf 123158188458128) (lf 1130488178260787212) (lf 123158188458128) (lf 123158188458128)) (node (lf 120410282221763) (lf 8781505945485701529622) (lf 120410282221763) (lf 120410282221763)) (lf 3162395) (lf 1008900881376870444))) (node (node (node (lf 106507) (lf 116560447045686) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1130534361642156102) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 107764488208452) (lf 1777753) (lf 1777753)) (lf 100063074762763)) (node (node (lf 29139004465171) (lf 12885819456) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107974297) (lf 7453340364479616499720) (lf 101717107974297) (lf 101717107974297)) (lf 60480320979018) (lf 819738701910687768)) (node (node (lf 7969822186296669536392) (lf 116555749572692) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14161633475) (lf 8781623033578455236620) (lf 14161633475) (lf 14161633475)) (lf 2056379) (lf 10469802012)) (node (node (lf 11611185315) (lf 1130534358286712852) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 101165405175834) (lf 44535388872717) (lf 44535388872717)) (lf 3244337) (lf 864790089333997620))))))
set_option maxRecDepth 524288 in
private def p25350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ec06080c903ae36b44e24dfb90ce0b7413b83371bf536ce02f857b0afe36ca6fdc05f0af615fc6fd4db39b6608426f6ca19143e15642a6857b0afe280417c82e110ce215a69dc2b31a7637b450d4dfb852a17fc12c863303c217cc1084d3b9bde15ec2bf88d79b5634ea159c29f1ade0acc2ac854d11ae287c6fe82a110ce08f46fd4dfd91ae287c15985590a9a15ec19b833d0f5e1e8c1818dfa9baf0cf43d14867867a15ec19b886691af08f46a882b30ab215342bd82f311ae0a846eb87a291af15642a682f3056615ec46b88671baf0cf452d48d785660cdc52d42b38ab215342bd857f0f560a8445a8d6f1bee354411e82f31c010a7e14f8d6f1bad0a7e6eb82b3053e37da152c33910ad087e10f82f0853f15642a6857b0afe354411e82f310ae0a7c6fe88b4853f15ec2bf86890afa234c2c1829f054a23740ce8d87017e073446b84b514ca10bc2088a61088623026ebcdd71c07096c6f84e0190ae37f619c8a5a9baf286c1598dd7143e15ec2bf825b0afa380405a80bd1bfa285c12e89df04ae0a2c00e8a2b013e162451484bf11ba0a4c0e688b49bfb15ec2bf825b1bf938062bf857b1bff096c12a4df18af615fc6f84dfd83ca095a6f8c257004e34ea159c5590a9a15ec193833306520acc15882ad1bfa354419b8dff1c0208846f882f910cd38066a8857d0ab215342bd857f05e61fcc16b80e9034137fe2ac854d0af637fc6f88d0f05e61fca6ffc5590af6201c43382fd05a937f612d857d0af615fc12b8255005607ac05e827305020a2c1fa8a19143628ac512805f0422020c21285f70c5a171c51380cd067e02c26fdc22b05e137e611b8a1c9bef08f450e4df584660d9a0cfc57d0afe067a6f9c57d0afe00c401989e713f2067e07481b1033d37c6181830f0fe537be1418dae9a8b03446a245cd8b9a18dc2d44ded852236ba6f5c57b0a6d37a60678dc49bcf03540eb4de5855a0b2a6c5c2890afe15ec12a825904b607846c54de386a20a6a6f0c6330be5377e0aa813c9bbb032406289be8b5718cc2d54ddb8afa15ec4e98d1113a1374602f8dd08b43017405885c30b42175c0a24dd9819a02c26ebc25b1ab9375605e83f49ba70a241a54d07808a341a6e8c03300e1373e52184f514f1373631b85b49a9b353414b4dcb8afa15ec50c8a2509ea34445114d959b2a17ca6e4c4331b45371e2df86350b653716021809e91b315fc2bd852311b11e462bf857d1356236c0c287909b5b01946d6860d808601140da459b8062169403a82130b4e00542cd860d0755370e29187e29b2710942148a788b4b17bc2fb859b0b4a169c30a8d929b83170c0584dbf816216fc2e1859b0b42169c3088d939b2601d26dec6330c2136ee13582549b730194172814e9b6f17dc31686149b6b017c0308a409b67078412c4db1819629526d7cd7f1b1e15fc2bd85590a9a0a2412a826b06960d3c12c8303003a008c06882f5048636b60b1807c9b57009c12c4da980be15fc2bd821103c2369e14482589b4b294c6888a509b4715f42614da19a2229f26bfcd7f1ab9367e038800502790a66066841f0531367604482951b3716d431b85fc8b8b17140584d998c66175a6cbc5d71b2b18cc2e145c58b8a341409e4299816214e42e382990c0316943004d9380120eaa6c8c0cd019227526c7c28d1b1935160d98d448ba718d42e94d4980e202c46a485a68bcb18c42f24d8d8afe15ec0f582589acf0a246b38a669b1709d402f857f0162353c2e183510b420d242f982dd042136260db813c9b07360c1358d5c9b0f06bc6b44d858c6a17ba6c1cd5d1ade35fa6c0c6370bc135fe2c1857f0af609c41448d7d83ca09626bbc57d0af634442038a7f14ee2a241b583b91aee2a2c6bdc42f098535e631a860c9aef106c03081bb1aeb02c42e185a10c220ea26b9c5e11ae318dc2e04d6f8afe35b61418d6b86ba0d2a6b4c57f0afa06726b3c57f06b60d2a6b2c0e7029117662ec86310be9358e09e80711ac3174c31a85a69abf18dc2e64d5d8afe15ec6a94d5b817a130a6acc5a50bed355e26d84fe9aab17dc05885a50b8d35462bf857d1aa1354e14482549aa303bc0d04d4f852a35360588d4b8bf6352631a85be9a8f15f42bd80cd052a17ec2cd85bf0162106420d8d429a8b012c04f44238afa15ec21384231a8729fc6888a849a8302d41a74d3f88ea04d269ec5650b1934ee2bf857d034134e621984c29a6f0a3c1a541ef83da07bc2b04d35856a0b5a699c34b1a6302f42604d2f8ad6165418385789a5b15942c74d2b823a34a615b831905ad349e2b3858e9a4b0adc09282d69a47165418e85789a4315fc19882c304a5347e013802909c9347614482509a370a1c1294d198a2e0f8c2064b7396e609746314d17866234560f28d138512094a676c37919d93446216837907e9343e18782d49a1b039c0974d0b886612ea684c0b703b10ec603483b09a0f018c06a816f00f9341631885d89a070adc16a41e9817600b20f3c1e703d21582680c069085a0ec267fc0d502c6075a67ec437017d33ee20c844c99f303540b181d899ef035467ac06302f601f2679c0e7026133c605981dc99df03641534ced885a0fb2675c5970b0d33a60348ce786e20eca672c1eb04a1338e2ab8ce18a36161a66fc0f70335337622b84590059336e1588335064933660f582870439) (q (ReplayFast.packedGroup 6 0x16c2bd857f0e0e0a246ae8a4904b20d3c1a5825b04fa078416e8351042217bc31a85fb052a38aa16fc707084629240c38a8b084a02040dc805b04fe02c424c879114ae0b7c29c8a8685bf09fc05885c30c6617cc2bd857f1a9a096c12b81e11aaa084427984ef05bd1e462e086370b3a16fc31a85b30846020402d857b0afe0a046d6825504b227bc12d81e100620f3e6f78089079e060e0c180168f1f03240658a6f1ade2952226ca6b06960d6452e44238e0e061c6bb8a7314ea108c0dd80810afa15ec22680bd04e60a2414083f51c3228f4527837309ea03247128a68889b061c6bb8a7314ea15fc71c844d1c1609e413e834b14720d6451d444d8afa15ec2bf825900560fcc1fb825504b6344421181bb0102016c05885bf0c6a16cc3108def1bd6027425a878f0f22113452284f514f51e3e2bd85230a4a23640c2878e94e7359c5394d779aee02f413982811c7603246d84e3b830e15ec2be8a751a220fd41b984230376020402d80b10b7e18d42d385891c23016c53f8e1114ed35de71c87071aed38e606480c3019629546d689ec9aef061c1998e0b14ea108c0dd808100b602c42df86350b6616246bb4def806202326f5c9ed13c627a41e08d8b89ea36fa6bbc0810afa15ec2bf825504b2096c01581e507e628dc1fb8d77006a02344f84a75892e29d46f78497030e362a53ac187092e2a1421181bb010238e453a8dea9c7303240618a531b5a27aa6f7cdef14d938de27984ef0a9537ae02d857b0afe1c1c12c8a43004600ac0f0827d1aaa0ecc6e74d8b8b122a1253ac0bb030e125c54284230376020402d857b0afe1c1c12c8a43004e07840f2827d146602c401a85bf0b8618d431985a70be601c4108815305ba05241a78e1d05c229b20c3c57d0af6362c0c38d1108620fd453e837314ea00dc1de8a870102016c065841b1bd609cc1478a710372385a0c3c28b030e37aa70ac41900b60dbc70a4e3580b638561e083aa830f362c5418a87086a29f41b783c11c2a061c5384e3386b22992715cd6f14ad061e2bf834b150e032c040805b0af61c1c12c8a4903c2079451a803500ea169c31a8599002e061c7154e159b1610d453e83c10832032c04081b900b615ec2bf870704b229240f2827b1c2a28d24f2c0c901862792718c621089538961de8dbe9b170a2c7128497037615ec29980810af615fc20b843114da2a041a580cb0e0e09545218d8b0542294a717c1530295389624b81bb0102389c540841d1c423892716cd73011138ae5438419010215ec2bf82551b160a8452b4e2981a202fa713c57f0af60a2c12c802b0afa10c41fa4e258af629e421a85369c470a2c05f4e2180b615ec2bf8a810e0e0a2c06582590782290c0f2827b1466385605880351c29387e5428589150517262e480b09c3b284c24b8a0e9c3718cc2cf4d438afa15ec6a14e198afa15ec5358a711a22125c5364e17816238562df86350b4e01d2709c155027d384601b83bd00e9383e2d586249b7f016c6df4d939b2629fc2108a849c1b16fc0584d4b9a960a6a705ce0b04fa09fc51e4e0b949609ec5394da19b422a0a16fc2df0a9535566aa82129c1308f4532484f8672213a6fdc3391bf522be2be857f10c20cf44574e0180b63802703c5ab0bfd01de02d80769c0b131425e4e01806a01c26fec9f3146d367e02d8d48833f00c401989e3033e27d26b1c05b1b3e18b42fb82110022001c6b14d9f80b616bc2ed8d9e884710ac2114d959b2a08526fdc57d0afe0cdc4284ded949e0b845034d7d9b32178a6b8c017016235c42ce4a2f8af615fc6be8a2e93e707944f94dd780ca052a303c6330c0d36ce30186169b5b15ec2bf826704a9363614285329ae7371c0584d3b8b8202c2505c0b11ae6062a4f9c57b0afe099412b48b580b6030c044807310cf16ac2db47fd85060d2a3d5c9a307a22562383c57b0afe19ea34cc6030b7919ee0f5828704b1168e31685a28bfb05c41b345c78b8e02c2159ca1f1aa2282a14fcd511439041615682cc81fb0a7c1598d3b020a03f2152ca5b0482273a082c105149e15f42bd857f034206746c3802701d2068c4f389f900fe031401c80890b6a18dc2fe825904e60a2c14b8a730a7229ba082cd510b02160c33d82a5020a1c1c1b38d87046e09c2152c5590a9a0a9233dc5590a9a0a64152c2f90436363214cc3510af615fc14c40fd9a7615ec2bf8a1f0d3203f41a8829990ce0a9207ec2b31a76287c34c80fd14360a7c143828b143228ac02f87ab04ee15ec19e833f0cf60a6451347078af615fc383469981fa0acc69d8a1f053e15642a6821b14320bc402f8303051628ac50d82770af61eac19b833f144e1a6414c47ab9456286c2bd857f144e14e446e4329855a0ca207ecd8d01fa2862383c867116904162bd857f1bae1eaa07ec2b31a76160410580fd06a20d9c181831b0566286c69d8a1f04ee0a7c0828db30bde18d42fd8295019a289a344ca2b0b1228a2082c1051a760cf450f41059a76287c2bd857f0d12215c1708a011b56052207eca1900be0acc50d8d3b143e09dc14f857d0b0615ec2bf8dad11a61eac34588b50672215c6d98a1d0bee0bf4184862d0ffa1c1c2d18259005607840f2827101a2075c0d9809d13e60fcc460810501fa28941e780169b5b34ec6f68a190566286c50f829f0ab2153443382f10612) (ReplayFast.packedGroup 6 0x368a1d9c3b3147a0b7c2be84c3030602042198437085e29ac5398a6d09ea0dbc46d8e14893318dc30d43b38766105c20d841f0832291c6a143b385be15f41d984c2875b016c1e083ac876706e416f808100b610cc21b842f1c1602c42df86350c420ecc5208a4313c612621d9c0810372016c05885c10c6e186c2df86350b6610bc21980bd030615ec2bf83b3078227a453c43b3810206e402d80b10b8218dc30d85bf0c6a169c21b8433085e060c1d98a791b2e28fc1e943b3810206e402d80b11b1636b216fc1830102016c2be857b05be36fc6d08a8314e229ac0dd80691a2229b45238e0b0162170431b861b07661e3a6d0c57d0af6107420c8da0950736fc16f8a471c1637ac2bd857d1a2202040dc805b01622a0c03483b386d20eca541c5c10c6e186c0c18081150636b2704c05b016216fc31a85a700ea001c6aa4e0581b207626dfc2df0306020402d857d0af602f420b8dbf14e229ac0dd8d11086a29b470580b10b7e170431a86370b66186c3c780090af615fc279825513ce096c1fd808c9b7f105c16f81830102016c2be857b037236fc70580b10b8218dc30d8deb1a2236b47028a838b122a0c1e984f307f627ba702c2df00b6060c6df8deb01760da41da4dfd949216245254deb94fa162453f4dbf8372105c05e80810af615fc218843514f2290413d80b10b7e170431a86370b66186c4f4cd9707a60024279825513d2096c0464d9787f613cc4f442df8102016c20d83c105be291c7058d9714e206ec05885c30c6618441d64d9785be291c705841b0102016c2be857b037202c406c8d9707ea00946ddc281017d365e2e186330c22170431b861b074a106c0c180811b2e38d46d68dcf09ea0f4c4f1c3fb09e6278a6cbc36f1c3d0eb61d283a9075a0da41b781891b9e2a1216fc3c10836020402d82df14e228f40dd8d8d14e6382c27a80b10b8618cc30883ac9b1b02f4518c57b0a5d236e30786370c361e3e1e983fb0d3313cc4f342df88360e94040805b03720b7c70584390162170c31986110b8218dc2f085bf0c6a18842d381b9016e0f0420d81830102016c2be857b07520da4004801307e601cc0c683f702a6068c2248617898a076216fc431037202f41e0841b0102016c2bd857f05be02c413d8e2106de13cc12a83a913c6096c30b83fb0d3237ba16fc05b0b8618cc30883a9037202041b78e2083070b7c3c78182889b02c46cb813e830f0a3c2994183830e15f40c184c2884702c42df85c30c6a18cc2d3861114620ea20c4c57d0af60fd20c1c2df030e10cc0c18a6b1b5e02f42bf82df030e10cc226818385be060c5378daf017a15fc16f818314de0d2c1ac8a6083071c1c0c3843703060b7c539842f082e02f42bd857f04aa096c1e78189118213d42118a38918315fc46043cf917e020402d83cf14a614e46a648bf84f209f451c41838e0e0b7c0c3843714e610bc219818311b622fc27982df1ade279a45fc583010a0fec20888be91b715fc6e788c191b2236a45fc57b0afe230429488be8307061c20b8081031206146dd8d8d09e60b7c0c3843714e610bc20b818313c536ee16f8187086e29cc21784171486060e13e81829b1b00c41fd808b0b6a18dc31184989ab710cc53d42df85be27b606180cb0192295427989ec9a7f0f1c2244a478af636322f7c1b9010217ba51fc05b1463002403a49e1886e2a2224cc57d0782381422442df830e0b7c2be8d7a85bf061c3c88dbf0e0e36ec0c3857d05be126469c8a788933061c0dc8081145a12644f04a2d8afa34e452049e184fe016c058857d1ab615f42bd857f04aa096412d81e103ca34e42e186330be616fc31a85eb04fe016c518803503f6084c10882ab1c6d0b7e13f80810372016c05885c30c6617cc2df86350b4e15ec2bf83a5079e290c6e78213042a078400382dd05c209640388a0f01720b7a1e7c08100b602c42be836f079e356c2e086370b3a16fc31a85eb0b4e020402d857b0afe095412c825b003a009c0f081e5145a00d400b807103f601d406f815305920f0c1de89f5148e34fc51f43cf80b615f42bd857f09ea130c05e825903c235520c1c08100b602c40c3857b0afe0a044f984f304aa096412d81e10306372453c85c10c6e16742df86350b66020402d8a3113d200d41e741838102016c05885c10c6e16742df86350b66278401a84ef1486278c1b7818289df016c27749e18b8218dc2ce85bf0c6a16cc040805b146627841b780310307060c0444dbb830e1e446dd8dbf9b92364a6ddc7070666382c0dc808100b615f405885bf0c6a169c6d88d3914fd36c66d883c1151136c602d857d0af615fc03a8031006a130c4f88a37017a36ea6d6c5c30c6617cc2df86350b4e1c1c52583331c16016c2bd857f1bfa0a040f18e0104b208440a98023004e0b741708149142935de1708d629abb357453c841914f53576210841b150129d613b827b147129a62bd88dd851614da3c8c57d086e130a2f7c0e105c21682277c4f51aa9108e2bd857f0a7214a446e42df82a6053a0c3c18708462a2c2bd857d05be344453e842901021c1c524827d09ea17bc2778a7103721e422f7c4230bdd1e463c8857b0afa34446df8a7c8f2315ec2be8d1114fa0f0454342df88460b7c2f7c0c91c12295a279c2811b590b7e2118a8305be29c42118daf0afe0a0c719834a89df))) (q (ReplayFast.packedGroup 6 0x27e40aa8d690346166c30d8df31ba216a431b85b514de361c4f383fb0115067e383819e867f14e4225419f8afa067c0c1833f1af60eb219fc59b14ea15ec2be819f1a220f340c1857f067e0f3c5118a41019235440d080e913d10cfe2cd819f0af615f42bf833f09df068401488d707e90cfe53a8e27079a060c02d8a2b143628646e5842901920cfc0c4837314420ef470485a5001a084a19fc42f0d11067e383833f09de166c0c1857d1c1617846a8819f037a0eb469c8a0c833f166c277833f1c1617842be857f034203a430d8d5113da13bc705859b067e17846a885590a9a0be40cf842508322a220cfcdf1010615f42bf81a101d2036c30d8d5100b602c42df85c30c6a18cc2d385d713fe23042f9819f140a22bc4fa45f38106016c05885c30c6617cc2df86350bf616cc12d818301fa0a5c6a785211bf6355410a83d1000e078c170808d140609ac4ee48c180b6281c4fb8a13147117860c18a2b143628945118a19010610942f08dc907591786064818301fa016c2bd857f016216fc2e186350c66169c2fd85f30bc2280417083b3042214840f089e28bc303240c1857b0afe1784013825704b60a5c29c8a268bc301a40c1805b0bc238040388a17005e00dc0f2802d06e228822f0c0691c5d0cfe38384ef0b36382c19f85e111ae27922f0c59b09de382c19f857d0afe068401388c1098613bc705859b067e354430d857d0afe068406d80e9074a364c02d88d90162170c31985d70bc213bc2cd8e0b067e354446c857d0afe068406d861b074a364c4fd8df104b6234a46cc3a501062a146e786b491a7016c4698d4f1a9a13d446c8335076527ee5298ded140e020c2d048c18af615fc05e8258867f0e946c981831456289450c84f513f60cfc46049fb89ea020c0c18a1b0192016c6aa81e31bf2285a4f4ca0d13d227ea4f6ca43141e27f44f4c2e102aa358a4f2c1830afa130c1d6461b9b0e27922f0ca051c2627d2277ca690b3615f42bd857f017a13bc0c18437075a27b421a841700b6286c5128a27144609dc04183c106de35d22cdc59b05021e3a2cdc59b0afa130c30d859b0d120a042f048d38afa15fc0d080db1aa2060c1d68a1514960b842d080c313d117862be857f11a5166e2cd80bd030615f42bd857f09de289a2cdc22b0306166c2f083ad0c36382c51445e1817a37242f04a29817a15f42bd857f09de28a24ffc05b142a27fc5098a4a9453032c20b80bd0306016c2be857b0afe288c6888a2513e613cc12a8083142e277c12d80b1006a0fec6e3808c8b37186c2cd88d78afe02f42bd88d694270b846ef49e99b0e27c22cdc22b030628ac13f83c10196105c50c84f50306016c279859b13bd1a260c1868891a7068401088bf81b202fa457c15500e11e466bc85a68f1f060c2be857b0afe13bc50f461b850a28c22f0c1830afa15ec2bf8a2309df36ac0d043ad837a07045098d511451060e4f6818285bf37ec457418385be060c1d6857d0af62a24214842514f6344454042df8306105c534418385be36bc38383ad14de1e3c3c88183149628b451f41838f1e0eb445f808100b61e4470580b10b7e18d42fd84ef0306186c4f480b9017a28bc2be857b0afe14a429285e111a528be1db8a7e93d302c42df86350bf615ec2bf83b31aaa0b740f08dfb04ae096c14a461b89de15ec2bf861a8f1f0eb43c881830f1d278e12b825b1a99186e12c861b04a91e3e2be857b148a1e3c54448bf837229ba3c8c4ef075a15ec2bf8a4514de09ec145825904aa06e430dc1e104b628ba277c2df14aa0eb61d6841b083e10646d087911a850f3e2be857b1b490eb616f8daf0e0e0f3c2be89e30a5e13bc0c183ad13d229ca1d6c52f1c16020402d80b10b7e18d42fd84ef030615f42bf83ad0a7223542f0c33705350eb62978e0b0102016c05885bf0c6a169c0c183ad09de22fc03483cf1a86292c2f08075078e339c53b45e18102016c05885c10c6e186c2f08183005e0024002800700620f4c0c68a2f13e20fdc0d1825b01490f3e38384ef0a5e0eb40c188bf0866236c2bd852f09de382c05e808100b615fc5248a730a720f3a524c183075a14bc45f8433017a15ec2bf825904aa078412d8a2f1bf928fe2c48a48945f020402d80b10b8618cc2f981831a9e084416e8dfa917f27a453f44ef85be14bc1d68a4f14a2296445f8da309dd22fe16f843309dd14be6c68a6887e702f429743cf9bfe35321d6c2df030615f42bd83f3075a363c6b389e9117e28e427a852313510eb638382df07e60f3c0c1808100b6382c1d680b1037229cc4f48a4e875b170c3198611075927a629c88be89df162452b43f394d20f3e38383c105be060c6c683f3079e06e453988bf0a7213bc52748bf8afa15ec4d68529135513be02d8a3913d213d42d243cf85be36341e783f39c1622fc6b343cf8b060b7c2bd80bd0afe363412a825903ca09c412d802b074a020402d80b10b7e18d42d3862109de0fcc21c83cf1b610fce1e083a50afa15ec1f983f7080e112c29c8e1089df28e45178a5903c613ba4f4c0bd0afe0d3c16e8da914710b7e38382de93c7130c46dc1b9037629c216fcd6f05bd0ece6ca80b085bf0b7c53783b305be368c0c1857d0af627846ad8a450f1f13d44d4852313550ece16f878f148e0eca3c7c2df1b1a0ece543858915110b7e16f83b3082e) (q (ReplayFast.packedGroup 6 0x28a45ec1bb0c5522de0388d610d3122d629c841f089522be147834c90d30aac165484d84ea031401d825d109921761c684018882100217bc0e71bad05162fa8d0502890bbe177855305ed216610a88579b6e0eaa426c07f1b390eb603f83ac8f1f017c6aa43b380be0eca2d2c0610b4918de0658d3e8bdf09ec2f7463580fe22d2319c57f1a2d18c620d8e348c5f01fc6f7407580b601d2038c05b00e101ce02d8072831702040c5421180be0842046c07f0119023e03f808e831b02040c6418f8102063a1d5c0610755022603f808887ab020c1ea43a980c20ea21d7c061075d085e02f8216842b017c10a414580ba051209fc05d027d050602e8140828701740a1413d80ba04f21e9c08307a50f5e04183d6811701fc04543d981060f6200bc633002d173e31985ce8c5718d470645998c6a1662313c6350c5d186631a86188c07180c313460b8c06182a302c6310c55167631b859c8bdb18dc302459f8c6e17b200bc59f002d16762ce80168b33166400b469981c201746c4421d80ce0872198c57f066112ae2be84aa895b15f425644af8afa12ba254c57d0951054603281508a2b15ec28a44b18afa12c21dac06907690ede03483b682970f340a546898306376a316c3791a01187e0248cf68c37019c66c46118306276a2fdc18313b117de0c189d68be7060c4ea45e18306274a2efc18313a1170e0c189ce8ad315a42a545c180ca05746b245bf89c200b22dac0e7029b01940a645a3819237420a7c065029d052603281630291166e28d840c8a5f134c2c344f3899e07621e7c4cf09810d6668484c0845b02dc260422998720b845e7419f837a358a0bcc6030c3d052e6b7807c81fb18d42ef407d8452297c03e822914b501f6383807d030215642a68d5104520bcc07e858102960d9c6c3858302f210440cf4229829601f46a881830452274c5368a53141e08b411a8a7500ba290c51982e103c608442fb862d0b76361c6b489eb03460ace03f80c504ba00ec0444229848208a2152c0170b4617da114c183139e020c6b481ad0346361c6a881831396270c6ee89bf138209dc02e81bd0072380c04485b50c6e17042cd89d48297060c0a58227045227320a5c07d1aa2060c2ac854d05f20acc6c3818101fa35440a5823f0531052e1b0823b0295067e0cf82de82f305e45044299830627320a5c2df0306160c4e489d313860b841e884110295067e1e8814a82f30b8451d414b879e217203ec70700fa28740c18241138901f603e80b183060a9203ec081033e060c0dc8a750a5e052c4e98a4314a62a14540805f083e033429c80b10b7e18d42fd81790bc20354031807c82f3378c529414b8a5e067c2be814b096629d40dc80810ab215341ac861b084a1a240bc82f109e6170c14c8a3b14c20f4402f80cd0a72166c2df86350c4233ec22584c5099212fc1df843314b9170e2e1857f116e0cf443445c38a7229820bcc19f0a5e052c1ac81830b86272403180d502f201f60eb860d00f9170e04081b9033e29d4297814b06b2186c21286890be6090402f8425030615642a6857f1b22275405885390b8618cc308869901a21e3c17c89c305c20cdc42c478f8306275402f84251b9205944e881df06de13d41d584cf077e275a34cc18313aa160c2bf89bf08220fec19b88c28d131a6452643cf866e0f3a30dc84d14cd0d662c08a75037202041a8836706b2109434c85f38482060c4e48d9113aa017c2f3c0b10a72352a1acc3510afa060c4ed8a5914962a2406a8235083203343c7868913e2096c6e281cd0c3612fa0a5c1830be60d64297819f0306052c2c489d9048229920a5ca75037202040c185590a9a276c5258a8b00c6017c24b84f305be05e411a82dd05f228dc67f81e3034608442fb862d0bce063406d814a86b316040cf835906cd21360c1824113b51e3e51b80c504ba1a2234cc1830482272a1acc52f04820d62344ca4b00be353a30dc05f0af615fc05e89e104aa096c6a3421380be084a2f9c9d30482297a2f0c17914bd175e06a85d180c601f22cdc4191bb113ce2ac854d0b020bc41b382de879f15f42bd857f10ae21441e8884c833f37dc0c182b30102067c2bf857b0502095412d84f313e606e411f818313a6060c4ed84251392017c1e743598306276c2c489d8833f15fc2bd828104b213cc0c185590a9a160c208819f143e28944e28a19144e277c2cd83fb05f228041708876833f291c21a84370b0613cc208857d033e29b4537869914e20fec24b8948833f02041ac857b050215fc12a825b04b213cc4f98db51aba17442cd819f1486283c54089eb04f60b8407080c70b41067e0cf854d0ab20be46da808109e615fc2bd828104b2078412a825b13e6175c07085e1092e0a8416f45e1950e29f451a89ef06de00ec1fd80c7011a005c70d85b68baf160c208857d0afe387450889dd07f622f419e88788ba3060c1e789d28b37009c01185590a9a08ec1788150879f060c4e489d5138e26fc13d803b07f6031c1d6cd7301190d661ac8a1f033e0eb21acc19f11b50ace11f89ce853f18c42e8419f886e291a0c1c19f1b1e060c6d7819e8307067c0c185590a9a15fc141834b069e0d6414f82f4833f060c2be857b0afe067c50f81a100520acc53683f5017a1e3a159c19f05661c1c51e42b38106060c0cf82b3143e15f42bf81a101d2) (ReplayFast.packedGroup 6 0xefc57946b78176368a348c6b70d220a4c32e4c4b80d2018c5918b17077e2c7a552caa500c62ee42bb8af69773133c55445e188ea38620a5c14b0bc12ec611e8ae0954b2aa455283bd078e01a42678cce954b039455484cf004a006455283c11546331a552c069004a00646618aa388ea0e8233bc0b300d205c40ec81df034606cc1a8884d16ed13de0348067189a380c625431b98560f2c61440e581ca1abc18d806900c62a7c5d683cb00d22ec42678bae863713dc0728aa307860f04059806700ca2e1c5ce8b8f176e0c6c0ef835b06062e94170867686370c6c7194aa389ee0f0c1e08bb9099e2eda2a5ca5d098513de0318aa51552018c26784f195460efc55040e5898a2aa2071c27500b234ec6f9859d09ee13c407180e50a9535de13d8d769c6702cc7194d498062352271fcc891c7b0ef463f4e3b91ae022a71cc4a5097d38de28d809d082938d61ad81de9c6705f40ef4e3186de0f4a6a5c1b71a9538be22984649c5707e42764e258c7e1132710ce1d15dd19f633e86769c3f02cc0a981de944300540038a2097c30f1c5f04df59bea0b6a554c69d15521abc22286b68cfb111433e4e1d87820f1c63d4e1b9452022a70cc02500320e82709c10708d93846034806316460f04668420f9c02169c107862a9c0701a40338063077e0f2c5684aa99c060c845544e0b9c0e0a5a554ce0b0166077a54ccaa902ae2a62706c6450d5e121c34e4e0b863a380e7018c989c131594292858a9c0702ec2604145828a085a6ffc15517a137f657b8bd502aa2e826fdc3391a4d37e600c80230a3608226fbc10d0b9b17340384df384ea1e3a2d2c5a5042537be15e83309bdb05ac6eb4deb86d60eec1d44de383c6377e13e82129bbb11244e2c9c50c49376e02180cf0ba1376621a83b09ba302dc0b381de9b9f02dc05a85369b97101c6e4c37307d9371e13c80c51b81371612d8252831f125c0c74dbf80ba06fc2e34775870215820aec15d1bad1bb607981508dab1bb46df86d5020e1dd26dfc10102121cba376c6ed0ebe040c4134db98afe161a6dbc56b061615e2234c38f08d215142754db5871e36c626d84e69b5b0bfc69a4dab871a139a6d4c49b0a8a13fa6d2c4d909cd126e25a849a9b430ce41aa4d9d809e02926cdc3671b2f0a4429e4d95990a2be41de8c8e9b27080c16d4d918b2a123c2bc42b185620c9619e83249b1f110429d4d8d888a14ea6c5c39109cd35f61558d7c9b130aac1664d7d82020b326b7c0fb0369359e0da80fb0599359626d84e89ac300c403988670c5d357622984669ab7358409e4d55809e028a6a8c5291a7907c60f881f30ac1353e02f81e30b31352e070844c9a8f078c0fd4d43862234fe09082da9a73034c13380a29a2f10142c34d0199020f1c64b4cfd973a0f1c5cc4ce7886a0eda66cc28104ca30260f2825097d3011c2e84bdd871e13b25e7c4db09d52ef602a89ec86a70a4c1a94bbb967a05645934bb581a22cea5c2c03107f6022a5acc0510269062e0db80e103152a2601d8a8891af235c2db408990ce02224e6c04113992ba614480be95bb03240384a8b81ea0682226c05d08992a261fd825d011a366c14b4a8781de0542542c32f05120d1a541c32f1a392a062b583010af129fe26c84e894fb0c5c16b4319863229ee08e82d694f3080c16a4a77824a0c4416b41398b2a161a099c139003604ca53ac5230b1929ce0408083093d29c6144834c94df115423b4a6d886e14d2535c595063e15e2534c57d0b0d297e03f83a383f209821cdc39b003e0e8a52ec45508f1296e22a847a94b30cdc1934a5780fe097a52ac2b705b1294e0ca81b48a07148c2814a51832a12aa527c2a90599127e25a849e8943020404184a0949b0e142734a4b825211ea524c4550951291e0e580be948b04ac16c4a43823e11e212fc29304bd290608481aa947f07941294a37810601fc51b4a3d810628d251cc2a106cd28de22184028353020403f81a8946b136c28244a188a61282519c289065e0d3a518c05f0c2a36f46ac8dc1001a084a517c083084a18aa516c04f014107060e081b7145907060e08bbb037e30220e0c1bd037207045de4a2d837606e45ee4a299b9a183a513c0cb018603245ac4a2187561e4403a4a1f943e2b7413f8ae8943f09e413b8b04943b010c050414981de052250dc0ef0331104e28d84128947128c66f4a1781ea0adc0cc4a15837a0b8409e4a1381d206b40cc4a11818e00f41ff808c8b7f10d41c144e389c616fa507c4950975283624a84c2941313942b04a07940e05540ad8be8940f2e140ac8bb4940b0df41bd8560845308a46384a0386ca161a500c01b1bad27fe15a82d493fb00c41e383ff00e627ee433808a93f30b740a649f780ca02fa4fac4d909d527ce061803100e127c6098813901d60b524f7c36b075127b646183a093d310dc4e5428f851e33f24f3c433076d27961b889e388660ec24eac9d5021527861ff808a93bf02d41a549dd82ca36e24edc26f0b0d2766015839e93af04fc4eac5d30b95274e3158e3093a3009c10449cf822a080401649cd88c604324e5c28f0a69272609f8d7d0319271e0f38208938b16ac03a48b581920f2c45a49c386d60eaa4e0c1b701c204fa4dfc5170b0d236e199835491b316ac03b48d78b5601c2469c3710741230e1bb83750ac12306026826f0816)))) (q (q (ReplayFast.packedGroup 6 0x43e037808d078201945e880dd00ce30ec2d48d5f0b4e00cc01280191922020c1b78d4f18323864230839f021a043c0d182c9063637e42084185837e04fa0bbc08d078238f2046c069030a02340bb8e1d191106666dc819882ef01bc0328069011a2f340c28155006632240658177011a0614037806500d22f340aa80dd052a322406584bb099e32340df841d09e6134c03185df04d631541ae84d10b0d09ae0348067186e018c02c8023052209d413544bb830a0234034806f00ca2f340aa8c89019603740338c3700c6016401184bb191a06fc20e84f309ee315413a85a30b4e09ae315807f01022d845fd824304d62a0a27bc08d030a01bc0328069179a055406e80331912032c25d8c8d037e107427980b306ba07740d18e1908c237da279c06500d22f340338c3700b20bbc637827b05c218ec2e244bb852a02ec1e74295830a01bc0328069011a2f340aa806301f605fc322408d830a01a411e85771b8a15dc25d806f030a00cc01280190192312c0aa80dd011a13dc13a85a30b5216bc6af8601074202cc00c8461021a068c04f825b052a0d4419081d6887702cc012801901420e740d1843a811b312c0aa80c9006601a427b85a30b4e16a42e98dcd046e02345ba83cb16ed02360128019011a0fdc1cf408d80d2008c045808d034a038c12d84f315062fba2f7c1bf027913ce03480651782307c06e8a1489770614034806f097605f427981550c89152e149835689e701a40328be117c9134605c80b3004a0064153851b073d12ee25d83cb079232fa25dccc1078e333221ec1bd1aed10ee230810c830b01a4031806f030a2bba18dc0b3003209ac04f418580d2018c0c28b1500ca2abc06e84bb162638cc031806900ca2abc1ad8afd037a019c568836115c209d4170831b019a10ec2d085ef00fe2af40d78a90887710ec21e86be8977018c0348065155e03740c28b15063607342678b13162e18fc5d8806300d2019455781bf083a019c56880b904ea03342d082dd05c20d3457e431b82fa019c034806315a2019455780b309e6075c58b836106b606fc5708afd162609d406682e1083a18fc2d0418580c601a40c2846108c63864583418580c601a40328aaf02ae03ec010854b06362a440c28abd035e066a0c2c06300d20194557815701f6152c18d8a9108fe03742ef80bb016600640db813f0baa360426880a1013e146c32a86a90d5611f40c28dcb1622063c2c384bb162d1346031806900ca2abc0ab80dd036e04fc2ea8d5f1b020c6c54880bb034604340c68041007e2c1c5628dcb1622125c58b80b31182018c03485df0176161c25dc4d109750c6e031806900ca2abc06e8a9f157a06dc4eb831a953f00e4031806900ca2abc06e806715a200840cd81a1034604342e585d3142a0cbc57e454b88fe2974354431b80720694086420d8a963862037c31b0aee01bc10680e580d2018c5778aed07722bca037c0e500de0f1c1068a9e82ef169c03840e58aee0c6a071c25d011901be037820d063601a42bb8c7a80df083403483c11c7e05dc03783c1077a0394213820d00ce01945f18c47037e18fc11b823d01c52a7e0348e3e82ef0f0410680691c7e039418d820d077a2a7c033864502ee2e3411e8aa917252a7e03285771795178616e83b281c7309463081e301c60e9c6f9420d863615dc2f040e384ea032402c8aa51b8201b46de80e3075e004410685a08d6f078c10844f98a4a13e2357c525067234f233bca9b17360f045ce45e1863619dc2f08b9c8cef19dc031831b0782178454d4677863601a42f08b9a89e30ef4640431b81ca12cc033806500c61adc32e84f106361abc213867715ce2c7455a8ad7019a09d431f82371b7e2b2c6ac81e304220b741708b03153e330c26a4a9f816605c471a4677896619dc54f46af80d2018c2598b13162a131c35786778aea135218dc65d00d201946d1831b07962f940ac81710c890c6e03484f7096601946668c6717ce032c20e8275037e08dc18d80350cee02cc034805909aa165c0b881d7034606cc5bb807f04ba38b26d1c65d00ce019421383c3078231445f58c69046e06fc0648aa9185a18fc03681e31be60e9c0714cc38172165c1a64aa9884e01640df863f154b032413a862b089a169c0028070953f05c470644f180d213c454f8baf07962eb254fc3c307822eda278c06900c613c454f46b7847a19760348cc31b460f0c320c3c1192d039655286b701ca0f041e18641047a325a320c6b701ca2aa4552864085a307e416846418b260f0c1de83c10306009400c8cc5192e31a42c38237185a0e7c28d840b0cba2df2072c0e515522a9435b8593030601a403280250032380c1e483cb197e32245f2823702b230a40b88587047a31941cf851b0816190412e8b749c0701a40c180250032322c66683c7198208dc6158587047a0e7c633851b081619745bb4dc598ca0f2c6334da39916331e1e58c88989701a40328be707962f9235bcaa5155201a40318c4b0d6e330c6638b1516260f1458384d100c601a411b8ac5004a00642c3823d073e2b84205851b0cba2a42663ccc300c6312c35b80250032331c58e83b9161608dc56584d10b0e08f41cf8ae70816146c54b865d84ba1972663c06318961adc1df83bb1612134405c80250032008c2c3839f0a36145c6e2865c998701a40318aef15ea) (q (ReplayFast.packedGroup 6 0xbe224dc49b0a8a141217cc56b057a0cc40f5819105f135be2478dd48a8315042c645d9836a17641ed8e2884c30b3c13080851add37de149853c9be7110c29f4ded83f229fa6efc7d9134a318444e4ddd896a163a6eac11f08f9372e0fc87d685f30be42d1830d1bad371e68983309b8b04040d54dbf88aa11dc52e8dad86e636a6029839e9b4703ec6c44d9180aa014423d4d5f8afe0af42b585609a9f07e43e84d47872238ba693c481071e119268dc0d1013d021e0438b6888d312142344d01857a0d042b5830703d60bc2678c56b060e0bc256ec09315ba06d2672c1eb0b45338e0fc82ca93eb07e44fa4cc383f23592630c1f910d11dd61bf8774989704242a44381870213922a4c54908d5309621f84cc983f02d40ee4bef96922d3c2c48b4c97c702dc0ee4a4b8732292a5f0c0e9025d2f7601380291baa09625e0c029003e04d25dcc52913452ec60d081b497270ccc2c74b8d8ace0ce42c64b1b870a36c256ec1c302692b461c083f4955304240824aa588620a2c12c802b07e92a7e199858c94bf03bc0cd4a4f86721fca51eca4f066114ce21885329457114c235456989b20aac2b44a25944a2602485c90d0a4a242a4d8c9b117ba25d2512c52512f926d62918529136925fe291852912fd288e25a895e8d87120c3614a21896a2612366c109020e1b3250ec0550741286625a8d2693a703344e94a039a022bd24fec3631279278602a841493af149469e49cf871e2f3a4aec23f04e11c1e22284cc8d8f120440746c389021c5a35fc10908d91aae1408259004602fa354c2a304e11a8e23385498a920b3234fc0cb1bb91a4610389ce89f3159427c467d80fe371a339c38d1b49038e01d80e28ce3148c6d4418f8376063a337c0351a8d19b606389e08cd30a0c45f4667818e27f231ac0310c6909ae20c826a863f0c7c6c8466181de37b2317c0c30c5d1976040857b0afa020c5128d1114461c1c50c8e270bbe28aa322c11d1b5918ee1438ce48bb318ec32280a28807176420186c509a2146433181f900fe0984331465587e20fbc22a837308f5191600e801f04a602f41f7443b89ea10ea31fc195095918ee05a80b704a600ac1f745d988061b1c20185d88c7310dc711460f89be14122efc4f50d69176651e86c489ef07e4274440389a213dc041807f08061a7a2d7c1950529169635285030d4d13de27b86a30a2e1b14361852f8106140a27bca5f0a5e146428d84f68a5f196c28b852e8b470af4178452f947a198227bca3d0d49134627b84d08a5b122c2bc44f7810601fc33386710807110420144f388ee15442bc44d18cd2145c3378a3d0cd912ee2af82f4887728842d243f394fe13a426d895c86c71494291893a84cb09943194089806202221b0c5d902850c6e0f1827b04210c160678a1c852b1154255426b86da0fe41e941eb83d6346a044c0c3011201c207bc0f7094e0682106c42f1c71066628b84e107c214520bbc03315b9043e1f9852c81cb14942c640bb878a0ffc01e80c708360dac6f5860f1b7a17b4312839309061122046c0490ba1018e00f83b0804b13d46ef400380ca0234001802500c60f0c1e08bea80c701940318ab5077e2aca05cc5930b0d01be0d780a08007000c012c57701c900660128019080a0e7a033c4a50335016616e8a84800701bc001815500b1000e037800302ae016607283210c89000e08780e5011a01bc0318b1d0772106c585819900ce09ac05c80dd00c6016409e85c50baa01fc04180031abe2a5c58d8407087502e6031808d163a0ee4585806f01f602ec0df820d1c21019e031808d163a039403780dd021e106c0bb806715ae02e416e82e1069a2c0a0ccc06700c62b5c13a819884d7018c0668199847a2b9a0bbc06700c62b5c02c836106b62b9c5818275019a0b840de85c50c720c1431d410f80c602340878b0b07722c72087c06300de054c0338ad701ca03ec0598b1d021e077c1ad8b0305c2019c0328e1908f219f42a8855f05f1043e03780fb01ca02ec0878363041a1352087c06300de03ec07280250032043c2c2823d1c322b9c23c839f19c61a42087c0630bee03942ba858681cb01bc031810f01ca05dc0aa815715e905de072808d00ca018c55583c317a50396037810f00c6023403280e515560f046ff40e580de043c0aa80e500c6043c037815515e6043c70c81770916387a0bbc019004a0e7c05c802302ee146c28b825282ef018c14c8ceb00ce018c087806f02aa2b3414c80650b0e0d7c1778aeb05c219f2087c08d00de0194031810f15560374579841b033206fc14a8adb02ee018c087806f00ca2aac06e865d15e6023420d83b915da06640df829515b609ac2ea8d5f1c32018c0328aab01ba019c56680b308c204340d1831b03ba0d741778aeb05c219ca18dc48d0c890a5603180651556019c5668275019a38920ccc10f00c6066432e426b821e018c32e806f00ca2aac06e818503332ee457b4177807e08cc561410f821e032404683c118ae1974034808d078238fc08780c316ca018c14c80b9016605dc2058a03054e02742978cf082ef009400c839e821f01bc01980710b4e174c2d4808d078201bc033806502ee19745e88c3b01ba2854639810f0332133c0c28c98833301bc04683c11b9a00cc0128019073e00841fb8405080e2d9404581a3034a33c45ff835f0331) (ReplayFast.packedGroup 6 0x12cc0d6847d070a36c445347b7900e1f643f944ff83d6122c01144f7816a0d32229c55f1cc212ba1a9c37107690aa63d182d48047008c1548352859f20043ec87ea85530b3c15e82b70f8e13dc15484531bbd0aa60f5857f01720aa42af8195095e10246b344f7856e20da229c4530f6d0b3e0f581cd03d60af415b84f7059e13fc44a8849114513fe40887cb03f2273c0fc886910dd0b3e2c9857f01720af415b82c50aa60aa42af819514a212bc1e68d17081206d407d81c7099e2d642bc823d059e136c6da87b909fd0b3e415838f0fd207e416747e98fd21f643ff48a39c5e0e3c3d948959cba203a408cdb5102113de15b87bf09b613dc411482b96e6309a3dbc465071e1eda3dcc5230f711f666fd84b309a9008e01183528f5f07340f5435383d60be62bf851d0171008e01182f912ce397449542f980461ebc17c8e5d12590be63d78968804707ac0e6802284c702dc261402384c60be419983450046228c3e583531311098e45488a304c61f6444e89ad0a870ce41a942639152228c44a854304c631845c685230fb5098e3cf889f03f2148c13145438a86227c415889a8a87228c46d854313120ce453a48db88ce03ec53e8e49107d228e48287af1205225644a82f906660d14011896f0f820d4c478402383d606546e381cb004602fc1ed84b90c7d2256454896f1baa25b2444c391071e244a415c5210a011f1e415888918c21f1a424c2a919c520560ca83308f470804103802c8d47081c16c45d9819a14e413c8d4c88d30e441c7891884c30c043d141eb83d6262c13081eb131d0f46083846884c7098c6ab426183d626d428041eb87a226540f58d0107a217641308a210b16148c4cb45d98d460f460f583d11a0217643e88c611129176668087af0fa6318444b43d183d60f442ec8e271a0238e42c588370a4620e22ecc1eb1a020f4471c85d88d4707ac680826107a21766733855f08aa11740e281951b8e008c00e833106860ccc09a85d90c7e126e259858e87a307ac15b83131ca206b416b431f863e154471a41eb902a07ac1e88985129a126c4ca43d183d6205435183d111b6228c3dd89511986212246dc6a3102a24143cd8dfb111a236c17c43d18d4607ac1e889531147126c4ce47a382560b5a1e8c3d11a560adc35188150f3637ec446856b06020b5416b81150f3b375c3c9c22505e90f46351890d0f2607ac69586a311da0f443ce8d2b11de04ac70c8181093d1e767298d468f27205448286a383d61a8c3c987af0fa11e4e14987af1be62542351c7af11f9141622184cc8907120c24ec1070d45098e1e6829304c602145e78385081d07ae40a81eb0f5a1f4c58d87d10a4637ec2c885050f3907ae0f58181102a1e4c2a5879b1bf6262424e88970a862e4c17c479b896a26223c9c8ff18d623d424e88fd0a8639120f5c1eb0f9a20540f58add144223e43cd82610f26163c19c88a28f3723e415e856b1cae047c0da808504be265a3c9ca2104c2163c19c858b0a462292130c567112107ae56e81eb102a12f456e8793149e0ccc19882a90f360ce413087a30f4a1ebe29185008f3731ac130879b0f62391c3d74a4f902a12f456e8a4f102a2c6c2c785670f392c6e25a87ca949f1e4c72f8d2b03f229c41618209149e0cac6114a4f896a21a444647939a561e4c15e856b1cae35bc58d88368f2734ac7138e4306660cc4161825305020a2c72a8793149d395640387e71c8e2022721cd2b1c72389c2c74e398ace1fb2130c1f904c138d608f848f08f107ae15e856b061a0be4319834503d6070c15382f502c6090a6e8c4b50e6d31ae25a88f48f270ce43c98c6b0fe92b7656e82bd1c86370e05a81de98d7148c1498c6a95bb371c0f98add1abe29c256ecdc7004e15440f58a711bae0c2c17a48738a52370a40ac873032a399c2a8855f08aa11746e38815003a07ac71f8a71061a057417a4873832a21cc2a8855f08aa116c6e3801d03d60e8471c8add098229c471a830d1cca374417a4add832a21cc2af8dc7003a115422e8e391a562b741988023095a0f6c5744e39832a21cc2af8dc7003a18cc22e84551caa38e2733c1951c1a294240ac1950c662054681830114e139962af85510b0a22a4731c30d0af139861ef8e1e9cbf046c04c81b4915306545384873832a12bc52883db0981151e0fc82cb8596151c274450189b6140240ac8a91b8d1ede43987b718c2205272ec38f1c5d396e0838d889cb314742c34e578afe371c013802b08be07c272ac3171a05394615b83131ca1246e0258134890f121c48d4e4f9c9e2492729c4830e15394631982d49c9f121439c4487890e1caa726c443087e2482725ce3f009e06d26eac8f10a463752724c523171929c653883309217159449448a9803a009c71c48a7914e159c6fd890b0b15229e4548e09114d14f6292853c9c8f159c722c5230b15390e1a68d209c8310bc1f74e3f836a03440514e39826a386271ac3db081938ce5e98c3d15ea31645cf8c75033f09ec17081550192067a34ecdd705dd000e001869c9c5b110c222880a89bf137c29085009c4f12d44174849904220fc24d88489c4b0cc470fc2c3058a00b270cc1b501a2077a708c28104a53836257842f0981126e1e8849a9c070f443384dff89be14a4280460f87a2183a6fcc5250a7512fe21784be9bab2e3444045058666))) (q (q (ReplayFast.packedGroup 6 0x85a005c00b001a05124e9c53913a53ab60a68b26900314444004eab8a720a5a0b2c16516613aa65da841b08323a9e59b8ea58c5a2ce2751c1671bad05260f18275019a10dc2188b3f1672020c20d8061167a37cc30a8dbd1ab2370410881bf03760b74593814916513a8659e8b2f019a00d403a85a71af233145a084311be62ce274fc0d5176a2a3459e80351d353a7600882109d37032c03a423b84762cc259ec3c1077e0ee45468b3d0c3e2cd2173c2e716610b8e1718b309d3318b459b4187846a061a74bc4f5085236f46f083ab002a009211ac0cd04fa0f0421d4187951a08d45984067830e2ccc0dc81bd16522c9c03381cb0419061e2178511030d3a561108b30998b2cbc13c80cd078210ec5d9cb2d10cb08bc5984863829e2cc40b6c16902da2a341e18b3c90ab090459847958f2a2c2c1e08cc48f2b0ee41de8b1c8ea30b5469a805102611d3e3a78863067a22c23a7c339066e214a36dc86506720cdc42a46c98d921b6c3a881070e9d1b6e08081030f291b2636f86c902121b6a4e2c9c517660ff459d49c587fe0fe459c4761819627143b04e578e4a2076083881c9ac3030c6b0477780a604da3b0c3f91cad1bd600983a88daf1b5c3bb81070ec11bce37986f490970ce44254e93803a3a4601583a09d1f05545cb4e8d805600a416346ab84061fb2157c6ab04e103fe15780ff0599381e21889ca8dcb03545f446cb8dca1bdc08486ca8537381c14d414181ba05023c8c7911be53a2e11583669c37031c6f983fb1c353a260de813e99c7032c6714e8787f61a7a368c6eb0da2042439545e7819a179a2b3c567067a1632742c31d14713a0e17a88a31bad276600e89d89c0303247004ba781aa0762557c437174d18fe1f1863e89bb016c02e8061155d033e02180ce831306241b9807c8713014c23b41fd84ba005400485f11b9a167c07181fd09ba0e2427348b385fa27fa432c8b3067a2192740cd1d12a2082221dc429087539fe06180749cfb0a2c12c4e7b83e2094273cc495033539de0f88d1c9ceb09ec3154e73806201ca738c01b1ce1179e13c85e69ce300a41cf4e6f805600a416388c29cdb30dc1708c6e8c17182c2de4e6b8a3202e2734c0ef1bad34360228d0c8f1f03540ef400f801e00543c74e6586e63902730cddb0485397e25c84d49cbb049416d4e0b8192382c03a4e578832112a72ac0550411394e439802d02220b5a728c10308d9391e21783ec8f1715ec28b813884c30ad4130476f8f161dba722c5251b36275a3c6c3eb09511e2e3c6878b0a4a365c7224d9b8666366a722c31d0b2a1e2c1b3833313ae1e32721c2fb1a69282e17d89fe800b015448c4001810200040028a0a9c73125c5f84d219b72145c28d8d20867f033419f4e178362066a6fdc05b1c2d37ae20d8dea9be710841b783a883e7095412881f30a29019e077806686bf0d7c2c348dd8a2223726efcc3d05c231d26eac0c900e9374615e82f486130c2417748578852078c42b4d67879a14521f7c51107dd355e2ae854f05e9353656684f515dd0a960f182a50635351e04e8412954b144455240e3818a038a0aec0e702b934ae2b58593061a31aa107c05f041d171602e85c49a030a14153485789ea215c0124ce3878e00dc039431990e60c62661c0450ba131ae2488578873b014c1ce4bdb82a22f3e15d82d6974f0a1445f4b93973e2bd40aa8bd296e70cdc2c64147828e0bd2067c0cf01452c6e2ae854f05e51bce19b86f281f3387c07c4add88aa11640d040f999ba03e40164a7d81da06d209ac053026929d616081a0949f00b40c88e24949b277c0ef4a2398da320c2c48c84944304740ef44db8326136a4e7c28104a125b660d8b6704ba3162336c03d0cd9254615b82d692330dcc0164913817a094209fc0dd027d06260c4807c921b375c17a4903866e0d5246dc45d0326236c478ce41095d236e25484ab07de064c0f440f98fee045c0c880f902ce38623ecc7d9174d212e19b884a914f00cc03948a385ea03cc2b04895822a00b2439c2b9057600b2437c2bf058200b2427ca2312c1205e09582da8d8f1b1c41147f799ba00b408b84788fe7027420847ed823a0b6a3f3c337109d1f665ed815516051b0e6e88738890f1b0c24347d18ad61eda075c0eb01da15823e3c0b703bd1ede16082f08387070c05f47af866e275a29fc4410a7d0b3e21f82ce89b7117425544538fce0cf43fb4343904210fc40b42cf8716120466242c5868602fa011c8ef11c6121438540198f5e008c23f87f300310b0e4378966803300643e888730a0100660f585930afe02e444a802308fe0b3c00c82c5058607ac2c984ff08fa0e1471587b6858b11fc0f5857f017200642c984530587157c16182c5149611dc1cb81e909861352229c4db08fe13fc526847c8033115445484531022006423b42cf83d6225401182cf0f8e071c43747c783d6164c23f8cc30fda1f6440142cf83d6164c23f87c719860b3a437c86f0e7d225615b84ff14f921be242892a804707ac0e6802288a7157c525819508a521261c68e2a90230654257480784ba02223dcc55108ed13fe0d68a70804713fc01181eb0afe02e42c9851d0f72157c16182c508f211dc52583971a2e07a426a81ad100312bc26147b983d6164c27f8db70f711fce0f587e98b2636da3dcc1eb0046164c27f8a7109aa) (ReplayFast.packedGroup 6 0x18ac2d3816d166a2cc411080211655002e599813b164e001c059800b0106003459c8149165607940028b3502da169c6c282271d2a2cb20b6c00710aa2a340b28bb48293020c59c813b164e2ccc0038865165a0b8418d8d850b4e3a7c74c40ad899e0832010c007016e0082034cbb5000d008674f8eb280230364597400780422cdc0b6800708663b0459f400780422cdc0b68007164e06f4599806915d1001e59d814900422cdc034801110ca2cb413a8855151a002c0a882dd0302169c6c28211042a001c3168ce9017e2ce459a828b015a2d020c0cb3b00422cdc42a8a8d02ca27da0b6cb3b0292008459b801110ca2cb413a8855151a3ad40b68b35006e0f1c6fd80831d4905b60108b3706e200841da8b3682cb00dc1e38e9a829310945a0802119ce2cda09dc00b02c9019616e800b02a604ec756402196760e940088865165a09d442a8a8d1d6a08d401083c108362d0414580bf00ca2c9c0b6863d029105b60de8b33037e27a459f414980b6108a078c25b052d02be1e08e9a815b0f1c4e2876106da3a6c29085a70c320f52055c1530299019e20d83b91385008659b8b2d00ce2cac0108b41046a3ac2033c27500c23aec20b8187168210c421b8b39167e020c1b78b3d1aea002c0df8b2710aa2a346f986151b6635642d880770756054c4fc4021852205247508a8c802b07b4175821c801f0dc46ec400b87b22cdc1738021001e2cfc00580ad168210dc05f8bb5001602b45a080af001e2cfc1328015165a0f6459b80f1164e0174055802110aa2abc59e8a8d165e108c03386151b6635642d883b3027601da033c3d9166e2cf401080ad1682003c59f8855151a03c459380ab00ba002c13280af084610dc05f8df300ce2ce2056cb3b07b22cdc00a8b2d04ca02ac42a816c8017005459683d9166e03c459380ab04ca0a2c5a084f500160a245994015850e003c59f8015165203c459380ab01b600840138265015a2d040578437043a02fc16e85a1037a2ccc13184c1032e07541a540ad967608c454683d9031e2cda007cbb304ca0f6459b80ad168213d40788b27037e02ac00740ad815a2cbc0788b27037e005459480ab01b60a1413280af089a16840a982dd05c22ccc1ae80d9068e06440eb40af802a2ca40148027010602bc59c40ad9d623ad40788b27037e0f6459b8015165202ac0148027001e13d45a080ad01062ce414580af8862144412c819707e902b60788b27015606fc59880db089a15dc5dd400f9462003c1d74015815a00545a08021050a099445f8015168203c459381b701020f6459b805d0156105c21885c916722cec6d980ae815b00545a080f1164e06dc04083d9166e01740558b2f1d6a14dc2e48db3015a10c459c8b3b015f0dbc59e83a8815b03c45938181002a2d04597828f05c60b744328b2d05c22ccc0568b3f004202fc75a81b70156020402e85371a76360406d8dcf069e144419180ae815b008405f80ad1b9d14de147801516820f6459b8021082e108405f8b390a22373a171c28f07b22cdc01082e3165e3ad429b42e3882e106c171428f851e005613283d9166e10a44328b2d09ea03c459381b70102017405585c70b9235646d98025002a0eba29bc0f1164e02040db80db015616821ecc02907690eae1d58074876737541d5c0070421089e170821081e303c4113828f85162d02113c0f1044e0a045974227844e2cb414380f0844f109475a822700be03bc59480810156370407880bd00520ec459b84f51d2e0ecc16e8862844f03c405e80b501de2ca40148021037606e459f8b33051e2154334828d16822a345978b2d07622cdc11a8b3a82db2cf421d8a8c82d336f46f940f181e22ccc4ee8b3081e3089c596805f01de2ca404080f10156009c19981b902d209941d58417086a10dc21885c9166e2cfc59c8179092e0dbc0b683d8875705a4077833301e2009c1d58b390a2208ea1d5c02902d217846ec8b3704ca03bc5948081015606e41138b2d00be0eac2e4817906de14dc27e8a0d07b117860b4826501de2ca404080ab0372089c596805f005203c407983ab0b9205e41998027167e178c59c8497047613f41ec836f0bc1178e28884ab07e917866ec8b368757376459b82e788362cea171cbb5017d05a60b482659d762cea0b6c4fd047505a65a08eaf084a00a44f18b371662089c59684f500be03bc5948081015606e46e085ab1b7a09940a7815302d205b41d58a8c84cb089c59684f501de2ca404080ab0372178211dc33104b1089e17380270439063e1158cc4815709cc01380ab043a02ac1138b2f04ee0b8a057c18f167102b6400845d098502ae596827b166609d459780ab004219a2055cb2d04ea2cbc13d8b3304e635ac13e8b4108622ce421a8b3706de10dc59f802104ea2cbc13d8b33015e02b405580db0052006c1918e1f065e2ca424b818f0bc617a40bc83d909fa099459581e3002e00d411d4ec387ee33b2760c1bf03762c9c59480ef02cb05946eb4ebf803e174275ec60308913aee0658eb0875701cc00483aa9d730ee44f7423b84762a3275bc1f104b13ad60648eb09d6733a459b42e385c62cca758c85515193abe2c48b3e9d4f0dec23d4425885210947534227844e2cc24fbcce91669085e06c89f6828b10641b683d480232cbc11e8b30801706f402e82e1001637042d08de10022)) (q (ReplayFast.packedGroup 6 0x11da0cec32f033922560018127112910ee13e843a96270dac1c9485786d6215a584c51719d52a1654282d6960f14a428043a988360ea21f6c49507d9085604e8214814f029c0394aa39bbe2f4a54ec12b08f6157c16b4a8d89b20e3c2734a89849e1172543c45519bd29de247812514ee2a162af8478945314541458e7a943702f41a748018ad6200250bc3fb0c5d2846182859b8b3637a24eace271061179e20f85e693a7274c5b280cd16ad274e06280c718ad27161b880b70761256603f808316952516666853918cd17fe04085fe917b15f42b0845d88ba116c01646f1993e14e462c444f883e14e422746d99d1e2baa0fdc15503f50fbe21883ee86c327145148a10844f06f41708361044d173604088bc8b97245c4a2838f12b110ee061843a885307b436c81090de10a4620f89d2815708e4579404d92a20b6c54282db04060b5c0268c730aa6157c4a88a611ced013616b82bb05b634d45ce80ab12a20a4450d8bff01be020416482770372364c0268b6500720694062863b181230ec145805f029a326c0a9810b0b96173c07e862b145e16dc0c684291922022c24a8ec319110a4614882db04060132148c2db040625445428b9d16ca00e45e880ab12a20b2414881e50c76302468e8c3b016a31cc1708a1717fe06944ea81530b9a07642cb836693ab03744ea8698942f02ac50b82d68b9b054c6f38180809b02ac0268d1a81570b6c11c82db034625445ce82c915e600cc0558bd103020374085829f0b5a05dc54240ab9a6a2a1c16b82bb1a6a02ac4a882db0b9a0324542ccd918ad17365ce82c90066068c5ff80df0b9a042a004cc9f1836325c6458009187929162af845708b21e8c5224a758aca37721d6c0c7075928c654e8159170504de014801f026d285602a88d293f307fc102802c875b0fec20c83ac8fcb0ce419b87e48d7f0e3c35f49f78a2615824f4c1e301fe089a091c5530ab2157c75b41138226048c016480b8bc6202a113c27b044d0cfe20f833e8bbf009c2ef49dd884238c24e4c3f902890bee2bd82fa938b106c75c49c382ea330a355c3150d5525860af8d0c928f15ec73548dd818639ca46dc0311cfd228e0b1878e90cb10c446e42e383660b8a318c1ad05cd17fe2138d4a8bf30b0445145d9883e17622f8c0c51511177e00d88da880f0dc475340f18a2a10d471140af81a228b2037c0d100dd00ee6cc8de11d3a2852004c03b00122d9a01dc1e3004a36142d3803b015e2bd407f823f18b100260f180250bf236cc27a8067190237842ff827d03ea082c2ef8c93080e002462c8243019a14e407880ce8bbf078c01285f91b6613d42ef85f100c20dbc70a8af50c62376a431c04f06e6101c1cf46319a0e058c5cf8bd3007e03742ce400989ea378c6c285a70c62002405788628c6313d46f185f91b6618c4431c23f15e91e561458511147d1db613e876c8977154425d413b82761e541e183bf07762c2209dc13b10c60f241e28b1290c732fc1e58b06827704ec66048599c42322242ac48b101b164c26a45558a9e15742aa82968c171654305480b8b3e07aa400c48f1cc51fce0f28e7c8ef3122c23c46ed9bae34ac0a845c18dda170423c459f8a3636e209dc13b199907f6748820883f701fc02d80c31a9103fe0f1805f04ba00ec03f85f103fa37342cf859d056603fc0fd476d885213d442c42ff85fe394c0908d348ec714543b0c28b0a69121e2438e4f12c11cc623a85208e07014c55146f381b2077a377ce8d14091b5e1a48c748c7b090c30ac28d0439182e18985e985aa154c2bc45e38a2e36e22f0c5e10f6a149429d84c71c11178624087be8897106c22545c9807a0e4c305808a8b8f304460982e1177d11a62348921071a251a29bc101020e1db2290c05317820e82212c01d004e04c2211c0b503ad0f66405839110190ece02989ec87571b5c1d5810302121bba1d5c731020220a21adc31105a90c6e3f388ee8603014402681b485f7146409c42eb862e29e2173c0e903350b8e06880a180960282152c3011a690a5e50283b4851f1f9c42f42878a320a9a132c02b04a2095c145819884c72ee44d24221873211ea10fc2031165085628d827084230ad450582fb043e0d9a107c029003e04ba0f6c1ed0206041c3b141ed8ef20404416418f885e02fa0c3c58506cd06065e88b9d02aa2bca0b6c2bd14e905265c981491702056c555414982b2055c54d413b8f2a0f1c58a40b38b2a3a2c67840a981c22722036c5170a3607aa034c5850819019628d87f280b303a470b40218de60ce419e87028023037417082a4801b107406383fb092e06342f485e502f216e41e980090115002e04c8a4e800f2ecc598800704ea08f45974007800e3aa45d9800b16620d6c42a8a8d00422cac0f180070182002c02c85a71b0a084416e800d042604ec5938011150a083c0db8b28801b008459581e300b2169c6c282111662002c00380c110aa2a3402d80650c560d6c006405980422cac42a8a8d006a001c05b8bb502ca02bc7598b34804308dc598400d8102003459480590421004609d8b27000e030442a8a8d010202a459480591ac5002e0038011000e030442a8a8d00b604ec5938b33037a002c6e08de10c56169c05b816d166a008459682e11aee0ecc034806d015e3aca010c13b164e2ccc0de8855151a016c00380c10016) (ReplayFast.packedGroup 6 0xfc620a83f0931f00a400f8130930302d40ec48cd979e0ad4161488186e60e82436c49303aa027c6bf835e90b700cc018800682fb34bc15a856b02f9216631e83668ea3216c258412d97d2174409682da8e07341c16d467b90b2263c71e8af28acf11d4154c3971101088611082a888b3116457983bf15dd11661e18cc6824729dc1898595024611fc381857882470c4c33d84590246043c64f836386c624b2091c67b14ee0844091892d06c621b42b388b88cf70c4c53b848b14c61d4222cc31308b2182c0878239193e08941198af51406325c61e8c59046a0d4c64544598cf6043c0918a77062608442ca898106ce34241db83131199048e22c8a7702460c4c2bf82b71a06254431982070402046423a82e719e204e428e83df0952103c116809e930329dc49248cd846608fc16d84751b2a1c1c4da479b8f36264233dc99b160e265a2fec55d07050c4616082d681cf0c4407345018a4614a44cd42eb85d63202073c0e70bfa0d8c280892681cf17f418980e70cf632fc4c08db5112223344c9833d1aa1260626f89648bfb24b44b48db5132d0c4618885951302182c535855305ae080c1198d150bf90a6e64f8af518b230f45b3827d01920a6c4f94981930205cc69449818b2a0c444c0831114aa354a4c7ce1d07722bb24c0c1731be9259e50d84c085cb013441b42c385aa0b5c0288cf2809b23f41618a77009a0b92175caf5077a322a172c31114d6154c16b860b0b2a0bac11982011a2617f2026c92b09220c440b982db03ea013417289bd13762a344c042e5888a26c2161c8fd05ca11fc18985950af20b0c381c54d0ea10b9617288fc89e3014c381802902610b964ce84f1125508462b582b5141616541898211044a0b9242dc9e7070513c62788707131d1e0e6a082da8cf70a8442d8c13040619ec4f8473f871e1196232854509cd13c62ca83130e7e182c53185790aa60b5c0878c9f0ea213c44fe4751862616542bc855305ae154430584770232161c091820119e20e5c28e44f180a204c401483b5191608e41d084f08e7f122c4b3878312561cfc596899481cf0c4c5058e43056a15ac3a880e70f252cb61c78e508e1311543848373095d29d61c68b2c91e3032c0394883894a35ea440c22105ad1c2622a88f105291b360d486588a6f1b3429b87088e6b38dc48c80648853220c4438a75110107b621481ed0e6935ae66d88cc9ac709c430d8e609a970ed41bd84768443157c1104b2f856e2cba227c0cd089d03b623980ec961315ec5844d498b2a3a122efc0290bbd256604089589a87079474040b3860e02ca008c05f00211d4615a8750852309e4148400d83760032278c4f115e9350602989f0979f16d45e7814c8247304c09140958a360254354409b8136014c20a4d3b871e0e3449f467b808a19ec12141238542216c187812d02450a7614e82709a3f085414ec29d04b1048e33d8a790406090c2e880b5024527b6461839c91770e3c1c687208d470e3c1c688ba80af026402b43b387661a8c4f64d0f840e014c16d4cf185821e8c16d422185720b041108872862b0c544398cf088b30c3c2af84591a1b115c1544cf19696009c1544ceb829a16d422c8478965f0c54597895099bf081c6a1470f8dfa0ce4387436198e631bc636836116b931c66398c7118ee2fdc0068b5c930f261c25a898c824f049c103820119bd049e16a82db024e21ca66fc89510e60b5a66eca3f1a050b6615c82d891630ac44584cd981d604c2076c0ed0269052e0a5807c8f57347c075474b8f5626da307c74b0e86183c39242e585ca0bd20a5c14b1afd3316022847a82fb05f40b382f485cb0ad41728dd701ce0b5a160c12d0581044e662847908ee0e5c0894cc588ae2cec089839908f92cde15e8b3706610e261c484788583046401641478582051a660c0e705e932fe15b8d0f061e081c3198951192703a409846f18de2325a409c813121d304e15b830f14f1302619e8a18924b35040ec4923924612d449248ab8256291423c485b861e364a425c84b1156216a5ddc34910da31d4455c84b067a22aa5dccb3b08f12ed605b81d696bf2ed45dc83fb07f22d7a5dccc7d07fe2d8a5dacb6519220ff463f4bb3825625425c9ce6f073d2e0e43782f496af36fc52448899cd2386231cc88912610b6621282d88007000c31c445d80061172522c003148927e600189f88227000c08940f1800603c217fc00305fd063e001818e8017000c00540058006001218cc00306312d2e0018e52955f000c5574a4f8006293a0e1c003038503e600180f89233000c48c42c580060b123fbc0030fed21ce001887290df000c43747a380061e8a5a0c0031c492cfe0018dba917f000c45f4ae980062ba2334c0030cd12cf60018e28948f000c523469180061a4205fc003017d00b6001802c9677000c66e4b3987221c4a59bce6905e52cd615b831514f100662cf85e300312cce3f684929513146c09c4a5582e6364a409ce4d12391ed66d287b51c56204a528c28101a60a9a180c003060229440938a888f1b000c22e878d00590c0652a81950c7e0c041258e3e96631584271c00309c52cbe08882a980060aa2596c39111c122f600182010f46138445e4a7d8a32161a209c249013a29f41ba837f082529f60018a4f005a0cbc53e4b2b80062944124845c965306b40eb4b27872e))))) (q (q (q (ReplayFast.packedGroup 6 0x164c2bc40238442263c026804b136a0ed415186d706aa008a151c02110960bac242831a8537126c26a404b84420134367829b14f2080c6c9855f0ab2154c4f88783003e012c5da8423099e134c50983130b0e338425582a3050e0fd41da867d06920cd403b429b88fe088402683490d9e2ed421184d307020b6c0fa8201040e346c5e783b70a6a10941c2829b09e20d2432082a90d221cea212c2db03ea01341a484250d4619ec278c84b06c61c5c36c8bde884b0d2433d884b12221c7436c8181168a0ffc5ec4381844213c4212804d08461b3c269821d176a0d246a281890a161a8c2078cef0702090c103856f19b1142e02686cf09a62ed41a48d450312161c0268bb5076e19ec2128423043a0d246a2818919de147412182070ade3364285867c8d4715ec4df43358e9e1b6c26c84e70ce60e3c3518875066a239a110c6cf0442080c36e83978b2617a2110c6dd150a1b740268119072e11dc11089d9084609421cbc55f1a1908861cb82208dbb122c367c04d03b51a4639f8d650e651906276874e8c6329fc36d412d825a2c0a30ac34f1bb6035c05a83128c170adc13288728bff08e409d45e791ca237c53a84ea8bc313b438d4567833629c221cc913076d0fce6b284ed07e629fc1c8897c885317843ef43f181462ec21f3ce0d09550d7e2148973143225aa1a7cbe90ba2011416d431384e2146475b430f9276275c49e42a98db22f220c4c57d0b0615ec03e818907e109865e88c7305c230ea096ccb5078e329a03bc12d00ee0ef41e38cac825b329457d83c11945029601483a0813f1b94381404d814a0c3c04f804d05b6071437240a59a0e027e026809f06260714052812d0ace2a72052c04d039a01342ca81c50626027c249826102562a7440b8bb305ae39c44ec8559014a161c0e488c117622924119896706cd027e0268313039a07142ca85790aa60b5c09584870aa22a045e7860b044a08cc1b381ad0366027c3c5880b021e26c44b384ab0bfe1904491843b1645027e2ca83130af2153430582330aa60b5c026836706be06cc0e48691040607340e2812b090e07d40ea851d07ce18b45af8a03013d084609582a883ab22ac1cd417d95ce31a41e08c66825b0734249404d861e0132073c71f0e26110c38c407795fa0ee4580404d80ee29dc02680d50259029668783730621021e73482ee809b05f403b804d05b611d4305404d82fa343c03b804d0f1639c44ec891906a616542bd8a7706a207d41018225046608440528367179e13741a785790aa60b5c09c808703aa039c72f863112b2142421c871d08762bcc56d8ab915f22aac0db85e6810f260468483590a6a2d5c043843988b219021a7c48b08ea26041a742d985b21d1c220872282fb013421c8a0b05aa340c15c817d05f6273a21cc077009a16542bd8a77040e0804119821116760d9c18884e1087211da043c923010e10ec57b4439891615bc2b082b71249021e36e8713010e1b3a108ca77042110564fe8acc86b705545e64123897a04ec4f9404d80ee0d44091804c862321cc18842d9887e111439442c58f3611144a54077861e01dc381823900ed073e1f0831481cf0b1468e4077839e01dc18780e714160b640be40e7839e0c3c03b88cd01ce07d41038201040610e414d841506b61bc4052871d0b2a08441b38615013e2d7c703843b10da2bcc5778aed01762a3a436cb0b152e0ffc58e471d8e3a29fc38d46f186b6080c073830f00ee081c100829b082a2c2468c8487097a27ca1adc0e7061e01dc1038203039e10e42498595042207541b384cf0ade21b4144835a8cfb2d7c488443b8a0e19f40ac8bcd168610ec5eb467d96ce322c21d8c9e8a0f30f40ac8bc285370e6c1d0819900520a2c14d441581ce0c3c03b81cf040e080c21c8415027510e631683b519ce155401485150262350c0c34415839e01dc18780e70af6165410883670ade10544d883b5056e281220ac30f0cf50d6e2bd84150a160d6a20ac57b017e10e4283835b99b20d3e4a8834e853709440988950839f0c3c03b82a104660b6468189ce813f245c53f891480ef01dc505830f013e186c121417d8b2a216204fc07706b60ae41878d030542273a03bc30f0466074c11282030402337c0a980e709fa16540be81cf06ce027c18a802906d213840a88a631a46105414d8a15073622041fb851714d21d8c25e8631082e17fc22c892300ee169c30c83d5192917fe4f989950cfa1bc45608b15152e2b9c55a8b23018a09d42ff46f18782322a33ecc69163a2fac6668c0f19aa09d451385fe853700a40a8809f02a60d4414d86f10c5a0edc4f38ce7082e2a0c3c68a6b1246326455d805f0cfa01de57b8a2700ed19f62d58c0316d22f546508c5b036e19f255dc9591862313c56c8b5517e62f1c62983fb00b606dc1484a6b92b229ac02f8acf07960f1455d8b0f161a2b7c0dd85e6959f2bcc1e48c7e94d729ac56a83c9188d29ae1e583c5159d1bc62b1855109c20ccc09d838307d6248c2c7429b87ce339c378829a87cf1544270838307ce2ba2531c233040616541878367040205cc6948d1c9437248c485858e8c83322c3208af493fb30dc1e08c3a93e7248c64e49bd851609424dac0530741105669a84149363286c1db499595ae31341e08c5085cb31dc5ea82e1187d039e1a882c901ce0b9220acbdb02fd) (q (ReplayFast.packedGroup 6 0x15e42b1829a80ef027c2e1812b0ade0ecc087807702f90706011802b0246075408e85930aa615e40118559017204ac014814d0246013404a851d036606b4267825b073601341a481a306c208440e08bc917ee03846384123809a0d24011812305ae04ac08e82d50af602e41008a790872025428b839b047214340d980770cf9048e08e8023038e008c093801f0572157c08e82af04060b4c091860b07d61de421c839b03a10abe0118127003e0ae408e804d05b6205c4a383970c1610e404a809f073611fc07d8349055d09960d9827084c706b4257412385a6080c15d860b034238fa08ec11d00460adc53c81eb024e09940cc895114f6340c5d9804d04720e6c249848704c60a3c1db84c10602048a147c0bd0699099602688af0046047415b895104c706b4198411d8046047409341218f8e0f3a08ec121004600ac08e819903ab04b413241cf92fe2892096c2031a3d0486011811d024208441b88a9d009a0d241bd802b03aa0a3c0e782c1042201f4355820314f2154c30a8d93153a124c2f48585053a06c4257834f06be04b41318305062a1214307434f926624dc48a89391c0624c218ac74b136e26e433889ae860b25e4292897a85830134011812106f60dc454e811d0422075414786ab1b2603ec101802b058217a42c28d6304ce0a72160c1cf08fe279c25482c0851f008c08e812104220a3c0eac37d0056145428c8438824301341a4831500fa048401183050736075409585731b263962182c315063229e418243198abe17f218ac11d00460dcc54e837f024201341a4830514f2080c35585590aa6185424384930276212c1b18cba860b0484147c02b04ad048600f802900560474011804d09c20a3c28a851904a202d405e80a3024213043c6428f86e60fac1bf857b0056008c147830504720b543f68553069e185405a8250860b008c54e804d069204ec4258305063207d418a43198fda121a182c13b097a248c65c428f86e6008c54e8305051d0abe03b8425055d0c16011823916650a3e1b98023153a0fac0268349039e01dc50d411d99ce0472108c379024d0476147811d0046043c1828d0f04220e84015802906ee1cd41fa43059a8e0994093428f823a008c09383e1021d04865108bb0823b04740118121070229ec2af855d1c6a0e6c1c1831882430474011812114f2080c0e888170735048608e8023009a0484687839b03aa39c40958a45051e38fa090c33d069e013408e851f00462a740e8812105aa04ec0fa884b0a820c1219ec0b5016e14d2147c7c703420f3c25441d18abe15741c18126823b074401186ab023a049c00f8029086214d408780b507d60fc20e8c023024e07441b98a9d009a121c5dd809f02750746011812706e6048654e8492812b0a3c19e87e71159008e21d8121012a008c5978029056e013422c856708b612a423381d10006066425985930af2158c2c5846b8a022664292899c88cf1164248802288b310ec090809500462cbc59a804d00520adc2b3845b0952130405e84370332337221dc121012a008c5978029056e01341ef85668243048421d8095056e008c5978029009a12442c983b71cbe159a21dc023012a34941cd81211a0607d40268239092204ec18ac2af062a24d449c88710d5e2392212c4e108ce11b46ae845107060fac31c41218046048404a4315862a13b2090c04d1a0608e40908be3076d0486692839b12a203ec68181f5024204ec15783050a8a11ac493831594fe0e442e543058bce13a449a89390d5e21c2157c91f12422384357886a824334944a880fb1a0607d423f839b024219ec233854509d2249a090c39b0cf6204c266891c812b008c0908203062a0abc04a804d03b90abe011812104060c5453c82b91b260c1421285e90b0a096405a80bd01420aba212c02314aa04821afcb0519560f1c65b431589220e5a182c02307020484101851914f2157472e83150c36091c026834907360c3c1af84250a2a0fac1bc843b060a257221dc13b097a248c6118cb1195232f442b8c44884b15742af85110b7e14d21afc51914f215642b98586861f1d3c18d884b151a1b6a090c02306be10ec0908425009a12441cb81f5061e22446b588b0861f18c46b284ed09d20c3c1c784d912f910ee011835f0876164c24885790ac601343a7858f09661244406443b8876008c1c0835f084a0e6c2c983970af207d410085510a9e10e418a8383079a13b4274846909b224a442e85ca8877008c248835e884b12340928a848703081c69f43358aba157c31687510769073e19a884a8243073c2bd82db05aa04842af85530aba0e021afc02306be01340158c1f04a10d7e2128201040e2d2a160c2c109ce11a44eb835f1b16172a212c2db05aa044409082b90059073e1038201039e0fd42708b4a87eb145c4de85148703073c28b8a288583151426c846706bd008e04f802282fb0d8c63c404b90ee0ce447440238d9e013401182b71a06254453c8201040e0e04119804b0b2615e42a8861b12a216d468181f5058211dc1b48b27070a0dc46ce83f50bc22ed4211853502f90fd65da84230a6a0d340be843b159a2bac57c8aef15560b843b6417d88b226540be8c9f15ea325c11a8c8a8703008c15b804d12a2340c10386cf0916012a151c70113ae1bfa025c13101d229c2011c04b0d9e008c16b85530443) (ReplayFast.packedGroup 6 0x124c30f847a840705b42b5800b02c2080c4b08045041e2e0a101c49305f215ac15c847b009217442b982fd13be0af46af890d118613943518e7082db058400582f903aa15ac249837b02da1cc41328117121a0af410182f1149a0bba101c5730576080a0b6c56b05720be423d888905de355c17a8d5f0bf2386469987fd02da2924002824284cb15ac15c82c304860bf417b8dd10ff907562aa83b71abe02f402bc34b05f9002e00580570ad6086c0b08231045608940ed81d5058a124c2bc858504c90b160b0821b00ae08c4115822503b607542b5821902522cec1628e6703660c4a162c1610436015c118822b044a076c0ea856b0432045c094802d1676086c3e382e3076e0c4c15e824b1186080e33d835e83ab0754249848702ee31620eac56b1112075422a8a5d14b6399c2b98313057606bc38441d5897a0df40c08dfd058a248a02bc1610456089410a81da8017002c0b080570926080c167400b8ad608640b082310456089402b8493090e15e460d8af518b21614064803503b6068c18c81771782148417587b300ea25b42d3863b001606c407e832305da30040c58bd282ef2e7c44482ff17a605dc0db81bd180231d40ca8a4c80af15ac1128231043205840ea855f16760a5c1bd812900ae0c5470c832f166d0c5622a837d097a2b74725867b124622246fe40578252015a0eac21902c207546af84d706f607ac27080f902520e2423d847f070a0c521bec4bd01ce1b0c64c431589ce0c5448389b30a961f721bdc16103b50d8e07f86b685ff12f417f8c9c82ef2f4c57a82dd02922e7c0bb80dd1ab50bfe36189d5020e213a0b0c3030ad60ae41b1816105fd0de65ce8b9907722e6a1b1c3030ad60ae405982ff05f634721b0c1ed0a4a0eaa1afc4bd021e0d8c4918ca0869f17440468cc485ff0c0c17f42c58f3611041624341896a1dea19ac57d15110b3e1cd898b12c6249c167894c863318b41a9840c862f15ac1874315932e1c1c493431192321042187c5930a590c162918d8e8603083c20340b3857a0d0405942ff8b2a3a2c17ec7d10d390be62b5855b0abe3a0a178ce6905a90b9e1c7881885cb08443fb8399025211f2114c01b0712157c48642038046080c234822909b234ec274853d0f6607e414987fe84070e6c01187b50ad615e42c282e50bfe04ec067823f05ce36941018e2b0d8e2102173c82b0e7e36943e242e58c5a1554673851507e636c417242298b960e4411442e59a9e20da16dcdb109da369441b81f90fc10b5622a83e680af0e6402b42d3888a37e2161c05104110b061ee81f2857f07b44eb83aa857715ec53e4197812e065a15cc027057e086448642b780920e8204cc09913c1024e28b84110a2a024c001414d829a145215ac86711b50abe0f28242854b145c1ee840c82232cec08842a3819a0324579429b8a660192131c3e3102109461278a4e846b01444e8812e84530e3448f42238e4a1cbc1c5871a813f22ec04f421f88f20e2423b8e71025d00ee170803a8423115c59342078046271a008c03f002100ee13d803a840710a43f142019b1e100428f8d6683cf02f41a541c188f20e245f04197803604a45d841618682369a096c7b70d3904ae1508dae81af035c138412782a205fa092c1e301fe009208cc9870a4a1e6a088c57b1661021e46181e7141101a62458db680470c5c011812b024e046409281110ad60ad418b808713fe0bd4178820102c2360c17f83b315021dd403441258256049c09681198ad60ad418b8119024a0444486412d8ad60c5c0888250824f0a940954115844607042e84087810e04b4011c023056a191415288b3022a15ac3ce4111844a22ca043c111040604b468182b714f2021c319820712a2324c09381970f46008c2bf856b13da33945028333046a17fc1b1890b0b1904460968203009a34940ed8087025a080c15b8a7905f1021e043812d0046080c6818207024e254415b856b117a04441084087824e04b41018d03040e080422e831107d612bc69282b700460cbc1128086824f080c15b812d12a2008c2b5826305ce0cc41998d03040229e40938b2f09c2081c10f82290afe28143ba89ed046a2a042ff85851246145428f859084c704b41018d0312a2080410382b714f2049c10f8211004508a66958210843f046459d84e31abe04aa101c12d0046087c10182010451094601182b505860bd211ac1610f2508a6112856b056a347417842118ad60ad41618792840722cc01141d58432086c12840e785b2039a0e8cb7f16b62a5c5be8b77046a2d4a0e0c9df05e1021e043833082fb082c26c84fa829b10dc3b1412d85fa04ae18b8022824f0b9c6e34123817a087208eca490d85027e38a8b390e3501de5da83b6804701dc15b89510046013427f40778046049c091811d0b2601dc22d8a69013e364c16b851d0aa60f7c2bc84cf0951027e026812300ee008c095809500560d2404f825b14f204b41cd81b3035a0cd41b0409f824604742c9807714d2008c22d851d07be098a03bc11d0046071c08e8029024601341a48023029a01dc6c982db05ae2ec40fa855f0ab2376c3bc80b9044a1474187840908160c644f381a105520a8c5fb822905ca125c3a18a7f0e8901de0268349023a164c04f81c1012a170c03b89e7140a15bc26a4077804604740e0804d0692164c091809500ee))) (q (q (ReplayFast.packedGroup 6 0x10020b4c075078e270c5664135987605cc00680e681c30eec07240c182c2053a05dca010ba1003661d800d02a6376c10b800d02a6376c5668353186a02d61e380e4801b05a405d8c3502a601d40ce80bb186a02d40b4813517862d440a980751476023456681551716014c12980c103ae1bcc59481a3099e134c5f88587187e03840068c3906e61434140826916820952060c07502a602ec61a8169178602345668155171611d40ec81cd0181076605a836502d22f0c03a8153017630d409a808d159a05545c58253186606f402e8b51147607640d181ad0b0e2fc40708283187e003461c850d050209a41784283818e01fc03a89e5186e106c1408003031e310461c827f1ae62e12129c28306ba0d320cec507011a2b3209ac2ef178604d461e850702ae2b346838b8a826b054c03a835d0de6008c1418a3b011a134c566858702aa0a1c5c58135004e09a47084169817630d40b4819d042f1054072419d82a601d4046416982ba2e2c5a881531cd22fc40d28dd701b602ec61a89e50c5a30fc0068c3882cb0fdc1cd40b5817630d40a98075011a02ec61a824300aa2b340b28b5102a601d41a98c37083605a41fb83fb016a0e7a0b4c0311d3616a46e680c701161a7c0d1861682cb054c03a808d028b0d4c20a40bb96a2031c0a9807507fe02ec1dc83c7186e2b3411c85d1047e304400f8c2f04ba038c6ec85bb1882180413c8eaa81772d4405d8145159a0ffc01e815302d2059434f85a9098a373433681a31c09051605d8acd185e2d440ce83ff0b6e1874312862f01c60cfc12d8c11188207943ca828b04a630e427e814481772d4410b801f008e02ec60842b59d462f0a05dc3ff007a031c0a9823f185e038c2db85bd0c0e180c19f8c411bb230dc20d80bb1626112461e8461098a124a10bc15300ea17420b4c41f083a31045578c3e81a70ffc2e440c1804604ca05ac373187101d610b80d5159a034c61e83b3018230d403a80b7016a22fc61780d5159a034c61e83e7187623746b085a70b62096c12e86190c06304445a8a3f188213f428889c91871030603a80b7016a22fc61780d5159a0f9c1f782b51ac101d605b8075016a22fc61780d5159a01fc02d84b307ce30ec06083f707f60ffc61c8c3506e639941c184fd17e205a4620841f04f214e41f788dd0b4e189c315852b037234b21f7c0d5159a034c61e83b382a6141c0ad83b282d330ec1fd83ef1871034e03a80b7079d01d605b807501a60edc61b40d3816a02dc61d8c3f167a2d4406a8acd0062036461783e701a630e40b4844307e6310413c8e0b18760ffc61a8c2f056b096c12e8c1105230154104416981a630e405a80b718762cf45a8807f01aa2b3402d80d9185e0f9c0b4825b04ba30443ca8c41096e0a420b4c0b5016e2cf45a880d5159a0f9c15a862e81a730ec06c8c2f016a02dc59e8b5101aa2b3420e83e706de034c50b81690b6d034e61d83fb07ce02d412d825d182228fc27e83d5033a187203acc3f00ea30dc0688b5101aa034c1f88c3881a70354566803101a630ec20e83e70d3e0fce61d83ef87ee0ffc1f783731869034e62080d307e5102624a8dc881a701fc0308c3b083a0f9c0608279089e189431085ab0c56173406a81bf17e22b345e188dd02a639a203acc3f00ea034c200c62d187106762d588da81a730ec20e80d30c4612646e6819d07e70364617419d987609dc61980d116a206744e28c34833b09ac3368495092e068c0ce8bf081a70f9c61d80c108920fec1fc8b51186a034c6178279080101d603a821781a22d4203acc3b187e10741f380c1016e01fc03a8bc300ba06fc315862108920ffc1f94075987630fc20e83e7018202dc05a80d5042e2b34617803100ea1a7c2d883ff0c0630d42278401801e31021f8cacd006230ec20e8e8707cf0f9c05b83f107e733a461a43f198760f1c06a8acc87cf035420a43e197e219845e143b385ee2e2a032c3e300c904ae0958d48853715dc633428587660a1414d43b38fe608521cbc58909950e462c280910d510e260e38dda87071294723413588ea04d21c0c46f07410dfe24a84bc86fb307462e825d16d50dee0a684a8825304a459d43638b2631aa18ac30b062d039618a89271252242c1b188b906f624b419b80e486f7238c48589290b2a24b42928a7f03f20c743d98a9f14710d8e1b1892b1bfe24a21b1c92914fe07e412587b2862b008c407431381ba17ba180c85b00e50bfe03080830842370217ec2750d6d0bc60f5825484c72bc457b8497157108260f280230411024e1f182630c7e156c049407d869201f2175c41907f218da163c32d058d0b3e1dc844a858b174c6bc84270dea0612161c87b067223aa132c33d03bd08a645484c2844315fc1a480950b85080e3ec8a3102b6055c55640a5803602920eac15517cd05de1db83b5016e3afa0b6c56b044104be18083b4825b2d8454783c116c9028e2c989470d46028a08bcc591836015e13a83628017015c005816102da015c005816105f2341c0ea856b022e121c645852119020dac61e82dd04ca0bac3b68c9f021e092c69b812c822f15ac114812f022e243415e8dd305f904be107812f10de33020b6c2f90f1e11e42438b9f05fe076c44481771cce0bbc3fe8c5880af002c17c856b092605840b682030586011408b85d1121a02d415e80568587) (ReplayFast.packedGroup 6 0x30e461b8df31b6616c4001803d17160034453803981822b3200dc003186e010c61c803d1716003461d801b19f22b3420a8033019602a200dc003098a02ec61d8043187230dc2108acd082a010c61c803d1716003401980cb014201cc61a85b10c0611241fb83fb015e2d42001c0a700de00f45c58bc301ba010c61c8c3706de10840308083018637cc05f85d5093237344ee83d5092a13f40018c3f092e2fc400d81a3035e2d4401c808b018a023c2ce8c2f04b60784708401b8336006c67b80d2800701d40018c37008630e41b78421178601bc06183af017e175424c83d50a523102069cc3b077e30f205fcbc3007a2e2c00680be818700f45c5800d0c26341405fc14113823a2416e8bf1146630ca053cbc3186e010c61c803d171600345668033082a029c6f9406f978601bc61d40a78c2636cc68285b1014e04fa037c3f7008630e403a83fb07f22d4461a804f015e355403781a317e202fc06680c2817f06dc01e8b8b01ba30dc0218c39017e17546cc8d8105fe06341398497187e2cf421b8c4104f2030e1338c2e817f06dc01e8b8b001a04fa056c1a31421019e24c837f04d5010e61d80df001a042c61a8043159a338c2d886030b4e35e42d580cb00b602b45a880d300ce030c5e18ea301de006c5f88081017e06ec61f842f079d02fe20d810b186a01d46e08273017e10c4620852704f20b3c61783f71a71030e20d80d3018600340858c3500862b3467185a70ba616ac065805b00ea061461f84cf041a063c5f88273010206dc6e040c3807a2e2c06d80dd0569010e0568b5101a601d40218cf4815b00f45c580c301a603bc5e180ad187e00f45c580dd021630d40068c3b01be0ee420d81850bba36cc4f7410b81a600f45c5800d10c62d443168c371876014406381a517e2187c56684150602169c0778bc3058a02b461f40ef81de3a8a069cc3d021630ea061cbf1034a014205dc07502c602ea054c79100e502160618e3a80a3021456680510152015400681450c6a096c10440a98152021601e8b8b010a03745e1805100ea058c04640a982622b3401e8b8b010a004c61d80c70072003403a8b3f00e2169c2d48d791b9a2e1461c80a9085a0ea461b40859876021461e80d3021703941df80df8c5a30da069c085187a014461d80c7007a2e2c01c800d18720fec04585b70b7a173c301810d01a62b3406f83bf090230dc67d823f001e30bc29c8c4081bf0144006803d171600e461d8c3d18720fec0698acd0092118470d88d3186d034e1e581b2810b30ec063803d171600e40068085159a034c61c88d71709034e042862d042d021630f8051987600f45c58039010a003461a86670cda2b342db85cf01a60ee41e28c37187a037c316810d081e1184028817b05b1034e61d8c350cda16dc2e7800d0cce2b3401e8b8b007204d461e80d308c2037c085815f186e01440bd849282bf19b42db86071b7a16cc1ff807f00c20dac03383950b3207dc53f40df807a2e2c06e80df07c1034e33685b70b9e031c01c80d30026043209ac66d0b6e173c0638463139a004c0694131959a30440068807185d03060b180c1114501461a9805081fb0f2c072405180a230d42628c3b05062b340bd81768143338c70782ea80a330d461d84c500a202840e38c35187630f41e2803d1716118c3168c3907f2067448740a1986a30ec61e83c5007a2e2c231800d0e2901461418acc808b04cc09880511a0500f601e8c3d18760a04072403d807a011461a805308ea234a022cc3b007a01d44e18acd008a1064200403d80ea04d44e18acd098a30dc61d84150836032c0228c3508ea00f41fb844902be189201ec045186a032c01e8135098a003403a8a2d073a2d441b988dd187216c41fd8ebc808b00f409a84c5001a02846718e0f0c6d00f60b4803d034604d40d681cd17e2076456680c300b601fc61d80fd008a106c20c8401186d03f661d8acd018600342d985a7170a237461c80a98c5a1052022c1b7001a174c07e862b0d32062c139833b05ba0c8c1a38c32807b00f461a813500ea071c046403d826a00f40618acd008a071c2eb403d80ea00f461e89c3034600345668667187500f60ec803d0346003413486130b7209540458c3707ee0ff461c8ced092a06b45f881b7015109a60068d05138206b45f842559bd630ea0d9c8dd018627ea0b4c1b316a1057e566800d11b1028603a83f707fe02845a84135826a05a40af41a7878a03920afcc3d02be30d46838acd02e70f24072415f82be30dc0b98c3d01ca0f0c1344173826a05a60b9849282bf014c469813581f600342308c3b026a30f40af8bc30502341c56681690e32047c3b884890c5218142e985ad138223740d3416984aa30dc0b48371187604d461e84c713c630fa0b4cd07159a30ec09a8c3d04aa30dc61a8a6f02d20a0e0068ce30b62180c175840085030f2c134cd071599057e09a8c3d187601d413483c5079630d4566847302be0d3a134c135187a30ec12a8c37050230fc263800d0e32047c3168268850327945378d0a84d330e461f8a49125e297c71c4255826a30f461d8253877e03920ecc15d178506762cd840e82d3131c6858c3e826b05a41fb813482d330ec23a8c3502d2118400681d902ea06720eccc3b08ea30d40b48461001a01d4661819d959a00dc67185a90bda2c4c1c98c3706da)) (q (ReplayFast.packedGroup 6 0x124048806500fe020c05e834b0269019604b804900ca024404d856b0692026204dc04900ca2a946e9809b151603dc0a2857b13ed026e04b8091010201fc5f74099813a01fc5b786b1096a1ab204bc065097901260328091012e057c25f809100ca025c0af806d010201fc0248b4d036a092c122886501362d3c2098099069a16245a44099810201fc6af8b4715a205c43e34049849206440488065012e057c036807f1c6e1cd404c8049042a092c3798d11064204b41af415f80da104209fc58916f1046e1858b62812f092c0c2819b027d01960488065032a294c1258959049209140af85df02361f1c16a819512b20924122815f0046294c0ca8959049209142ef811b08062f0472080968237070c08d83e503d1057e0ca8a5300da0f6c1ef81c3112a0b542608097832a294c26d84ab16b2157c138866906610196011809700ca025c0b4809102bd05a6040868b065220da0afc2851ba6020c03f809d16e2148c51a86c4812f0244040807f0356068404b8dd31692057c51b81b6812f06ac04b81a082bf0cdc346409782be025c116819302d212a41f582bb13f20e420b4c0911ba6020c03f84a7026b2db404ec693066e1a1204bc091012e129c0ef807f01060c845b14097812214640ef8097013a145412383e90385027615d808300fe144c2ba8b62812f1464432850f06f502460408091012e06740c68696812f024404b809d0d62092c0418a370d4219c435240978102020c360849f0d7502460d7809d034a04d434d86a701ca10fc048833306720cdc33f8def0d19024604880970102020c6068c07051205a40c78b2a826b02740408135035606cc0dd8dd3180d06ee040844314b21a0a0d9c09d0366110c0dbc3370d0506ce040826d14d215d45ff41ab81021a0419480230cc904d61258083146e04d20d2c0830d82069412585030d79069634b81a1810206320cec08114e61a5452c8686833728dc35c415f827e02040ca815e831b2964465418581061af428186c082d302040afca370d362964346413f8106169209ac5030d4902e609a8947027e02e20a2cbdd034104fe041807f0afe15f432e813f09de27aa09fcd870cb904d605c8df10cb902e601180b8826304c40e68131009a04fc0b4813509a204e209ac169026a034c026849108fe165c0c28a8902be05120c2c08100fe290432441699ad219720afc40314d201042508646828b020403f8a410ca104fe09880d30922122c026808100fe19ac09f8642826b034c026848b0922020403f81350cd6190c0e6813f9b8a194a09ac0d3009a124409a813f039a192a09fc07f07461aca05cc403017104d6040807f148206ac081c1030dd504c6358813114e61ab2098c023080615f409c4123817a0b02061c0c3106101f62bf807c822b187c0c040478afe011c14c40d79bb6035c2e84113849207aa086c47d00922ee2085c4a30381034e18e80d281eb017c73a401b8d96006c3b281070ea9034e08580d281d319cc07240d381a6008c41c40d38216034c07480f501ca25a44cb838f09b228ac16889891b161f4c19a895281eb03d42ca84f281eb03d4085899681eb042c0698d2f01ea043416887a4821b03a426c8385021a07d4275410d8b2a15e42a68a89054216542bc85511a5e0e6c4ec88591a0e11e2085c10b01d214946cb410b8b2a03a429285790ac62a7c2ca8366804f009c7384105999a335c27a8c5081eb034c6c440ef876a0edc015812281d3037c69780d31b12224a06fc0231069034e06985950af203ec2a880df08f2259206fc5950af2154c07d82d701a620d408481070f02071439e40d38b2a034c2bc855301f60b5c2a884790b2a208c4b4896313ae0ccc51c8ded0f7d034e06f80d3039a16542bc855301f60b5c074810303a61baa074c759151a1d7a06fc0d3039a11842ca85790aa603ec16b810703a61b42069c5950af2154c07d82d701a620c441c80db85a60392069c109020e039406981c50efa0b4c3c240d38e720b4c3a040c58fe204243b440c3820a232a022c0e9142606b402240bf978a13d45f240bb820e1522057c0231051009e0138113014902b62b5830b001616042bc40a98616029e011800a8143083c6d4408f86ea0e02045c0f5058d011e023811480eb00d46cf4073860628e2037cdab071a135c1004067973a15dc5db406188fe1cfa028c5370ead010e37488690ded0106709803d8716039201cc0230fe9006e08181010fd5003e6a68af8801b003400788f2801b0d444b8897300460034412400f92ee16544b9831d1c8900364bb88f3059607e43e187af118e092c6ff8974800730ec0218c39000630d40078acd001a338c05085a70b52131430c806704d612d461f400386a6000a007c003003601d402485d102c62f0c01e8b8b01ba010c61c8c3b0832020c006800f047e31046178279019a11340df81bd187e30cc2198ae8803700f45c58c350082010c61c836d18760fe400d8c3d08c60f141c98609053e003401c8715121e058c2078bc301ba02b44e64039803600f423e401b808600f45c5800d00ea05ec30f8ddb16a22d7c207802300a21b9c0d181a502122fc43908a87069d000e61b8043187200f45c5800d1876000c6f98db30b62006c566803311e1006e00d81a300a22d4400183890071000e00180bb082900e661d800300c2032c01c40618086) (ReplayFast.packedGroup 6 0x1860588061130601cc072843f008e37e44c44061839a0182039c061039a01ca041c67b01c901ce030807301a6071424940738b2a0184039880b129101ce030831f12921e2c0e480b31512261403989ad1bfe26aa039c04d00e6020c06b8e0911362344155832481af261c53f81f90f9502ce0308557149612f408785d10bf60464308408380e603d43f74073816202cc0118073134620f446880d70106379206bc0b100e626ac4d180d308fe03940988707133d01ce05880d308fe165401180e500c201cc4d3883f01ae04ac67081cd12ae30944d040d79bda1f6a039c0b10b2a008c417898513ae37b419980730f9502c647a80b1004620ec01180b1107e035c292883c81af02c441e856502fa02c406b87ef107e0c2c4eb856b01620ccc19b85a30ff103d615887f881af008c058883f01ae150c3cb40d7804602c406b8cdb0ff1035e1258023016220fc7248836816336844c480b1111a261406b8357052634ac07280f502be139c2a2896b1a4e260a0afc061070a0e341c789411c6e1f0207ac5251b4a0e3c07a40d780c235bc1c28da5008d02c64c28547016201843e5815f030a06240fa80d7092506266f288c90afe061405880a881af0c2c054857f0b060a640cb80d682bf057c0c2cda11119057e05882c9015902c605887d50b261f5c3ed80e50a4a01844eb8d8f066e1ef400c87a8816302c44c281310b260aec07285931b6e26b42458db512dd04c607285930576043c6db848b026226a46da896a826303942928d8f026233844aa8db5128102c62c9806106a2057c0c28ce100320b7c1a480b0830b164c15d80e51b42227c43c83051139057e2c982bb134a226472489a68187363c0724091871a0392031c44101c901860c280c300c20244695815f113e164c2a580e5113614fc031879e830b030c03080911a56057c44f859305261e7c44c80e5113619cc031c7af10f2167c428406180c61d0c03080630e1a06146d086fa830b024418a80630e5a1b4c01186eb189605a61c780e480c703943bd809100c605a43f48d7d1119018e0b48091091606140a98023026601842bb8bb503122a6c30f8cf700c60de20c4c06b19fa33a433b40918122062446a8061120624120c4c06111ea037c03080911196240c48040918122057e0308da111e90246048889f02be227426f889a82bf0184430889f0a96092c3cf40918122030e03088f4812315ac15e835506660cc452f830b05e50186011882f0186024407280d308fe06340c480c300c202cc0af81910f0e2aa4465419181ca1114069847f099906363c4896f0d7e269a096c49301a5030e03080e502d20624069847f01660c1c39b84bd0322030c096818c8187008c08087070185064625e879b031b2994054418980c234ac0b041858202041c3b94169804620ba030c0611309057e048895e80c3057c048895f01ca0184069415f804620bc446877b1afa1cda0a3c1b1026d05161de80e4826b14a409a413f936e148c4dc41358a4a26ea098c30b14cd025e04b883081e318b42aa80f0817f02fc5f6412d86821df205cc1bf0171011e4c98131008e2594096873d1a562634040c08101c904b6098830b008e25940118835090626340b6806101c9011e0988047133634ac4c6812d11f6037e072844506aa0e5c29d4047826215ac096802301be0c2c18b82b9001615fc2bd85830ab2011c14c8ddb053904c609688fb1b42224a06fc0df0f9e151c4c9412d9326008c41a812d0a8e1f3a096c12d13362634069847f0a0a13244a78335130d04b601180d309221cf42458965106a041c1668023106a0aac15688930166233a094c30d028d046e4ef818881eb36340064049809203d203ac04900e900460248010822301246cf40f9809235c207bc0490bb103ae02485c481730124226409d8092370200bc049002d026e02485a081330e6459d40979c5a0d0a049c3d9071a0b9a048c48f01a5020e6e5883c8103120439f407f8916034a032c333166d016617a828d05e501260d481310092193c02c864914ae196202cc1a900ca092c02c4065809204c4040864d14b2193a02cc04900b214bc0d4865680b31b34024c13101720124049809900b219d435a86af0d75016653986b08093024c024806503d615fc2b582bd012e016403f8775013501fe041807f023606bc04080830122016403282bd0afe15ac3ba8097012601240f5809b8a26117c6af405980b20194049804903d60204041807f032212f404d830d17fa2d1c6018511180a2ffc528879b0a722fd204dc1911c31025e024806503d6093c15e856b012e03e40148110812f025c032857f009e35bc054409780ca016404984bd009207ac041807f036a0cbc1858b6316d22d74288858916d50166049809706160204041807f17fa01645b14097809201940f5824f057a15ac049857f0eea144c6af80eb0252117a049c065009207ac049830b012d024e032804903d6024c04c809b0cbe1b042a186788137026c32d8a370cc5026e03f825f1b4219fa04cc04900ca07ac34b80990d2a024c3478a370d3502665398696812f0af4040808300fe20540ca834517fa2d1c1f48b3c81230c2c5fe40658d0a0274040832680930264048806500fe020c024809716da277c57440978106019403f809101362dec04b813e8137024403f808300ca012469b81348133)))) (q (q (ReplayFast.packedGroup 6 0x18607c81530926133c03082010c5a029411640f981f20b740a986e51bb608c411f8c1916ca000c02b8c5681f303540a9812d029e1b946618ddb0ba202345e88c19173a007c0178c7f00ba055c06e8c97099e32640df80f9076a322207cc36b084e08c411f800318ae274c0f1827501f105561188002825b01340a9878e82130d4c6a54101809a2ed450640e9809a122c03b885503ae042c5da80d5141a04640fb81911b5a06aa06fc04d03b502064b180230101034e02688ef1b42221c074887481030204185807e810301344778081001a208c2c9807f1a5604cc39581010a8e240c3df88c50b3e2e7449f806312d1020602688ef01be25a203fc04d11de368443f404d809a074c03f800d01a611fc0aa804d12d201fe040807f025a04240c3899702d236c417d899c825b04b40d9806e825b074c026800d025a034c23f8160830f265c16887d282c311b40b4898a82730d4c5cc80b5173904be60a8ac3016a3062084c04d00fe1e140848968825b07b4040807f009a0d4400681090edd04ae5ce8ba113ce01ca08ac1691b4902ce2b28046810307340e2804d025901fe011804d00fe081c4188823010220ca03fc04d01a6082424940739536070c5cd404d863a034c097835308ea01cc247807f0b2a013417d812b19c239c4684861f06b219540f58e790251013602687d3009a02cc069848f0dc2034c0978475091e01fc3e68385022a36943ef41158366053c08a404d809a02ce069848f02c1013609c804d00e602cc41c899718c20b44080876a8167034c09c804d025e11d4039807f08fe061c059875c830f061c0808b9d05a206cc4c54187906205560d984cc8273034c247812f070a01343758e2b0e7504be069848f025e01cc03f8ba6825f034c2bb8073009a123c0978082810f092455f40738b2a034c2bb80870b0e123c0e48073069e08fc2e881870c1a0cbc56e40b189ea011a045cc8519360784647407381a601cc2bb809b0116020c1da8407010618b40d6813b02f9026e4f38082811701fc039818f0311021e03980d3091e155c23d81c9041d01ce069848f00e604e42bb81c9011a0a62039c0d30ade15dc2c1846f070a013424781c902c202340a7808b0dd601cc0f782a104560d74043873b03f202c2043c5c70dfa29fc37f407381a6123c2c1847502c215bc2bb846f009a1654039820504de0bec6708a39172606d419680868117034c24785770b2a160c23a8161029e0724046807f06a615bc237804d05220a340c081fd052a2a3c54d8aef018e106c04d815500e607fc17d8a390116021a04dc0dd01a615bc2bb81f503de0d7411586d9000606f413d82e1013507be2ca81ef10b10a56069847508de165414c858703fa06d2148caab05222f2c05a8bd085232aac146c0d308ea0d4c1268180850f0ed40414285832a0cc2141c35318da02d463941458506051457e8173195d0516070814516050a0e6538afb0382328a140caeb18ea07040b98c6f06a631b2138c1ad03b509ae44786af132109a625a873884cf333c66a81c1163d02862458119091601fc2c9802304ce15e4050830b044102862c9807f0916338405081f7176a283426a42678b26122c2a8854d19c2087a131c277019a0bfa0c7c191035a07240af81ab1a62063a0f4caf519020514645414d834a145c0f481ab0ab6053212fc1a50ec509560e180b5175e27945d5417d88e206b4100817c82ab2b0c5df8155171109360e1835b173507f62058863009e06bc0d5839f06fe0dc4094413b827602d413141298402098c0e18c8d17f6125c64340558252015401185850a3620040fe41298522089409481ff000a1042125cbd1192e05646838af284932c6424b8b1e848f091c54880fd16e9091e12981c11529088e1118c0b01fa2af2111c253044507be0f78242848b1d3c09a8cb3196e094c65d422d98fe2bcc0a28c888447070455f41a18342135210bc24d148d08061008c90842b06540d841d383a60822107ccc30531027e04f822284130734069847f00fe0c7401181ed026608245cc806703c202d45cd81771535082603f802302660c740f680d308fe0d4c5cd80670386187c54d41ed839a008c03f81d3063a165c1b081ed1b360734011807f03a60afa103c49101a5080664c849717fd07de0c8847883d706440be41e9834a06c2072c3a701c907861dc80e483b3111c07241c3878203920e0c3c301c906ee1c380e4836f121407241b3888a0392030c4ab00c106c62568060835712bc03041a9896201820d2c3e300c1068625c8060832b0654030419d8afa0182091c517024504a62b5812883371bbc6ec4197887e03920c9c5af00c104fe1978dd2826b04d409f419188aa01820c6c57f057a158208dc0b70afe046a0c4ca5b00c106162ab82f882fb12a4030415f852a018209dcc8318fa125c5fc413196ea319412e8c28823304ec07240f587360154052851b0621035e6c4805681671dfc3b38c610ea502c66d286e280d323fc072806911ee1114037cdf9008d01a62c98023100601bc47488f900d234ac42f804718c202c42cf87ac80d3164c0728023100601bc47488f90e1602cc3d681f918c20f4442f806911dd02ce023859301ca23e40598db709162a3447740b38b26167c02380b1812a275a037c8f90046200c072838d1b6223f4424806f0a321eb2039cd91040d) (q (ReplayFast.packedGroup 6 0x8c2bf80e90226002c260814f01ce042e0c7806081cf064c00a810b05ca039c09b83310abe11dc23c84091a0e04a209bc1ad033e0522089c85502da0c3c5068553032a061a085c217003903a601180df03a621540b6830f01fe03a40858113141a154c02a814d0475049e0908023024e14840a2412782920084140407798de094c63a402982da008c03b83b5005204dc09342098446070424b8cc883cb3a4c0f241f1841207c407e825315f908265808cad038232d20f8cb03038632ba0f2c1190472079412781210235079608c8241002a08c408781a10012094c63d41a1821e07840d380f319a502ae2c98e7903410076015801d0155046e04a811b195e32d40f08ca68237046c65680e11949046e0d382531945034613380d1162e094c59140d181fa070c668405581aa00ac05b83b1023200741cf80d901a2046c2ba856d03ca086415c80550485079606a80d90c360aba08dc0d5005602dc11083b1023200741cf8db7023506460118db70d460b6c104411b831e170406a811901a2046c06c80b70c3607941218571064207c42398191141a215406f880b012a080c38286f918121ce2110c0d5016e00ac74983b10231073601581cd1d2600740e581c70ba204620e6c5930399051604a814481db008c076880d067a10dc50681d70355083e61681c11851082e63481c118c907364f184d4838b07140b481cc80a310cc1d88ce908ae11da026c04d00a1082602682448237013408d41e7809a079a09fc04d027d081e0268dc280fb013403e4205809a2932100c04d04c907fe02682c28097013402541fd809a1c3a03bc04d00ed07d6026822083df013437941ed809a0a3a04ac04d012907ae026853683bf01345f141dd809a2ed20edc04d19dd075e0268b2883a7013421141cd809a1d3a0e4c04d0db500860268020838b013418d419f809a1e3a0c7c04d09ed062602687c6830f01345384181809a34020bec04d1a6505860268cfe80d30134034415b809a23ba0a0c04d11d904b6026834a824301341a4411d809a2422089c04d069903fe02681d681e3013438840ef809a202206bc04d1009032602687b080cf005412080150aee013406b8b951542032400a830b06422edc0a78b8702b208bc5c78067087a0a3c5d240d7847a0052033c06702e607045d48ce9175902060408764819f013409040ab84a2044a042c04d04e101ee65a8c6918a22edc58e819f17d5018602681de80b7056c5594045809a1f942294037809a0d241478228806b02043ad402d8a2e097a012c7411c12011a00aca6100460184012848f002a021401a802d045a15cc1cd8e931caa276c02a4035802a02ac0678c5700b600d40018275002a0184012848f008a28541db89e718fe105c64c80370222009403081bf00f5021600a8239019e021400a8061004a123c53080230ae615bc1db808307362ef47498a1d1caa167c74640cf84660052042c04d082e315c042828f18e5021602d8035000609d402f802500c20114042809d007601ea042c02500c206f403dc16717a1016e012806102f60a8a01ac225002b01340308025091e0054105802d048600d467383b706a6326c05e80b700b500d60268015041600b40128c1915e600d412180610922123c04180d9010a077202dcc7f054e03cc28c80f0805b00940bd8060802b000c1188c1900c20094247804515e6016c2b7822b18ae0a8c70085a70b5218646e680151912020c052839b1d260fdc0718b65009e218c016808f19220da41bb842107aa186c27e821b031a096200aca6119ce18b407782971936324410d801505d209e45178bd1037a31ca012cc97004a01ec06b8af280f701340128231000608e460c807b05ba0edc1da828f00520544130407b804a042408e80cf193609f435b835318fe08fc0798c5700f603fc5b240cf886a14d203dc06100f60ed40cc80f104da033a08ec0bd076d03ce09a8169039d009664b8061191207040708af318fe0094118823910c6000c60c8c91023a03cc1448c72823b013464b81c115e6018408e82dd02c60d34130411d992e0704579823f18ae000c03082fd0bea3414022816302de2f440a08b9c81e70dbc0b1816f17a200445ce4025992e0704579823f16ca315c0308239183208c4001827503c603fc35b802519360a2c02682dd0a6a0a3c0b1826080c3018464b80f3191207040708af318fe376c046823f16ca08c411c833d18ae000c60c8125193503ce079817715e503ce0308c9701af05cc1a98c7e80c301140118061173a035c368804501ae047463f809f01e6020c11c812c81e718b44f380f3081d04b660c81a31bb608c411f8b650006315c13a80ff109a368435b411d81ae01845ce861f15e600cc042c61f15e6068c53080450ae60e6c1fb80f9010a2d9207cc40b0b0d03ce0d780f281af122c23f8045099a1ce2054cce1013d01860118a610e6231fc2b78061008a279c3168c990152122c08e40a9813e103c20685170f56246a030c0fb0046011437587310106376c11c823f16ca08c460c8c5701ae000a022c02302a603e403081810496011431687310459011603080f90302092c0a980a90916133c02280f3840206c2054c04d00c203e40c0824b02a6124c0ed87c708e205f40d68a0f0355018607c8af314c2054c734815d1bae053c5ce80f302b6325c030848b0151) (ReplayFast.packedGroup 6 0x6a2007c00f0022011c00d801f132e06cc00a401f822a011a00dc26b00d1004603f800f000a123c00880470df201a400d86af0e8d006e06d874080230014247800f0046062408583b700221cc4683808280230054002848f03120edc06f81a3019e093410080111bb6187c0148027144500466fe82a90b122be2007c011000a12440078177076e07b41418aea801f0014248848b0046003c01f801b0022186c0018049001e0014248801f18dd01261d584f5171a01a201fc011004600142458491001e04cc5cb801f831e03fa008c023000a122c0078491026600445c0801f153604e401180050922122c007801102662e0400f802180e6005200fcddb000e08e411f823117122e444f480028023006c19c81eb009a040c0ad400f8c36008c2c9800509220054008801f06a607d4398848b1d260e6c6708e55009200fc0e582430302012c01081c9049a003a025c0230b26001424880150022007c1a981f50e62122c749839b19c23954024803f0032178c0fe8135049a2be2024c1ed0cd218f201fcc6f03862baa00fc011000a122c2488023003e2f04143401f807e0014008848b0922007c024862d076e103c0f682a9013e31b2024c0110105007e002856f039600440fa8593004606bc2c380830b260ed41db801f0dde02f40f680a31a4209b428e403f800a00542678011007e06bc041862d027606c201fc011010618b42078b5f00950046002849102ee004401d81cb002a00a40f68ae88077187c0024011800a187c002849102ee376c0d184cf0dca072c68380150022009e0f08bcd16c232340de80c70cda107411885b30092000a008c06b000a12445e58b99182a009c02380e504620044001402998da0784637401d89b236941c284f9074a046200bcc8f01e631ea006c15b1b4611e2005c1ed141900266988a6c800b001405e80091b6e05b42c2800d0016005c00a801d005203f418c8c8a8017001405e800902da0034005839b002f005400b81a701fa2bb200bcc81016a2bd2006c56b046203040154009800a005c1c28009021e0a9400680148013005c002800903be07b40058015034e003401d862d07ba0682006c00b0012005c00681a7000a07b401f81ff18e9003601e8197001900fe0b480d280770e14206806d0a2e07140798cba802f00140f68017007600541298c7b086a10cc511403b8016002400b8005031207b401d801500ee094c07e88d300f200a201dc005017a002c749821d0006002400b8015000a002c0c4825301fa00a46838239018201e415b88d306d22f345cd8011182d00a61a98aee802f320400281ed18ea02f40058e93043a000c13d805f014a00240c48153082e05445e98aa3037a00ec447809d03b20052004c00503da002c05b80bd0046164c2bc854d001207740a781cd043a005c0148c810a420e6c0468ce103b638ca014c0050b2602dc00a84d504a603f4219802798f602345774017804e001405e800b001207740e6821d0006053c2c985790aa607b420b8c7517a62a8c0e2827b037a0cc401f81af173e2d9c0fd8af5047e08e408b4009800a07b40058023038e005c004817f014208e41188003004e31d45cf8bd318362a8c008808103760312013c1a7002900260e3800b02c605440148027001207a2050c017038e054c00281ed02fe08e4118800301422f2c60a8c6d03c6089a050c5930af2154c00281ed001602f40528e9307360adc26a80ab086e066411d40178046002c00b8d07038e00a408c4017814a14840e387768017002c002801702da06240ef8a43002a007411880c10975007612981c315e9005e00281ed0b82005c1408095003a02b418780a10f7102b60c4811f03bd028600285c1003a07b41878553007e009c08f80ab030d00fe05b81d70661007623c817f0aa20c3c0c44017800a07b40848d07021a11e42a8830f03be007404a80770029002e00b800b002a03f40d38109000a105c05b8c7b15de0234683823f0462054c0b18b9b08f2315400184bb179a0374066827503da03ac0de8c6e802f002c00a80fd0212001416e81ed0b822f3457782311cd9002e0848c8a8013071c0b086ed004e0024577817318f5002607081c115d9001600a80a1047208c400283b70ec20022002c015014208c4001805f047200140b7816300f202b40d382530172164c1b183b70aa231ec5e68b9b182e1de401380dd007e078c00582b7073624641b483f7190e005c26a84190c3a28341e940b984a602841188003047e00140b7816302a60edc2608bcd1736315464680dd019a09d420e80b8815b0014695801501420354060823115d20bba050c0a115ea02d40e18c8119d2322a050c1a701fa094c5768ce915dd00ae17a82ef057a04b2005c02b07620792002c3b700160284260820701be008c03081ef033e015408c80d1015a08740528521029e090c0a48127000a09a410a40a180160edc011859302da15e40a785530142072c26a8a0d006e0a1408d8521011a07c40a4802081430edc005816d03ca074c10e802301fe2cf406c80d50486046407a8e5480170edc011800b01be074c42a816d01fe283402a80d901aa07dc050821d046a090a005c00b0b26215418781cb141a15442a681f708ee075c0d58d171b59002e01180ad001608141db80e901aa039a074c20501ce0234661847c81cf02540f8400b876e))) (q (q (ReplayFast.packedGroup 6 0x1a46d0888e8063122c01584d500a200c2006c00f001a149444b400d801a008c2928838801b368401985690016114400680330a4a05a401e81b7007500f623681070077004407840338a4a265a018c00303e100be25a894a805b2a9c55b81571649000e1208002805715d400140298ae2000a013c2370005002e2bb80028003014c0118001000605c40d68be08003000c2ba800108e6002c0ce8d170355002e0018d070aea000400583cd080a161c2fb85f304a61a22005c0031a0e15d46db807d000208440298171070a009c67080f90822145c087800b10aa202c10281908017002c0f88b410129009e06f810110a9005e5718ac715fe2b4c54989e91561005611e80028003000c004823d0001002611780028003000c683857508e605c4011821f1b5a0b8c0a58587046e15c40d681ab034636a40ae80fb1b6e39bc1918015001221540058a0d03e2105c00b801f0002070c07e829b19a630ac6658277128a17c2000c0c703e2137450f801b0042088c12981b900020eb45884021956a2b9c59281bd01ed007e12381d08037006c1298ac504ba2b8200dcae704ba2b2a00bc0170262006c5728ad515922c840928a94803704c4105820f038209745be40178346011c08280bf048e088c0c585e50b72005c57282b31591005e0ac8088801306ac00b800901a2021c02382090209005e00185710296008c2ba8db71cde0ddc2b08097065628f200ac0031b5a05c4076820703121424298401383ee02140af40118642000a007c30b000500260c48a0e800f167c3d04005800615dc08c40038036000c003800500121eec01182d1103500260028003129900160028007002611fc01e846c800f003c0048003000a0c5c00984910046001c0088107000a11fc0118465106500460098011001e001400483170006008c2488007002a0014248847f08ca1d3200ac06300dd004601180050012124400783170026000c0038e57002236943934011804600140048491001e0c5c0098003000e041c40f88210166009a003c09f02d200f440e40038012164c00186a3021d000e011800500121244007831700260044003813300062a6c09c8020800f1b5408a83aa8007008c00280090922003c18b81330036376c11f82390462000c00386c906c20df2008c00f001200142488015046200ec008802905de355c6af8049003e005a014c0050922376c17b8e690369005e0078009062e00142488177002e08c400180b10115007e00485930d45005600480130b26007c0b486a3021e04d457c80b50029007e007801b0026001400484910ad60ae42c9847f1c5e00a4015801f04ad00ae004801b001e0014248856b0572043c02481a5029a0fd47348b1a80530af42f181951b8d009e0078005092215ac01185251b4a035c5b9858d00ca1fea00fc01b0246145c004800509220694016814d03e61574734801e8037004c0048947021e006c0b4846b001e0c5c2c98a67190a33841cd401b8012164c0078947021e004c18b813514ce33841cd8c85007a2532009c0130012164c0078317128e043c0e78a6719c20e6c642801b12f6030c4a1401b812224fa009c009001e0c5c4b4800f062e056c00284910ad6152c48187c50f4e01944eb4011830a003a003c00f05ba2e4400380571711002600782dd000a006c0a9848f004e00a400a81c3019600ac1a9839b179a0fdc0178c8f0012043c646801109fa10740df80710222169c13985d30c3214d409e843100260f54643402f800a006c013806b091e00a401580a51d260d4c00a81c3004600fc259837f009600bc01980310742023c48c812b16c2051c0d5404b8036009c0078005005200ac1a9803f06fe005420f848f07360fdc0e18bcd019602d40a982dd00e222dc2d38bfb0c32083464383d709fa36c409a403f802a003c00281c3179a032c247815305ba32340df803f002222dc09f8bfa802302947498015038601ac0028023005e00cc01883a1011e24640398b61028e004201fc015083e032c0e18153001e0c24637822504fe01d460b402b802a032c05a800f00d6060c0a9856b01062f2c1db8ce7052e279c20b8c85057a320c0f381bf061231b4112827f00ea04ba014c00502ce006a013c0050036123c01f837f1a62279c0ce804b085e009c577809b15e20e6c1fb89dd02f216f40b38005001e123c1cd83f70ae615ac01580f9044a08ac5478ac301c62b6a013c03f00360014007856b02d6009c014817c804f001400d816b004e003a025c3cf000900fe002801b007e012c57b8167000a339c0078aef084e043c27e848f02a60b7455581bf0286011c2ea8d9901ca12640268e0715e2020c0b283d4809b003c5758309043608ac29a8adb002a10c41318af08097003c2b5801b000a05ac1188d5709760bbc0c6804983ce272a01fc03f047200fc00d8af715f208cc56d804902ce001201fc005003600fc1158167001e15ac6ab84bb05de06346b6403f801e001400d815305ba00fc57c8c5d194230740b5817517ae2e8c18985db1ab20bf40aa403f801e00fc57b824315b60124176858915d5012600d8153155606fc02e82790856003c16e81431b320a8c04e403f803605ec0024029857a08c417a402784620c2200fc00f0ad6016200dc0050926006c053800e8037155c14c80d5069d003e002800f02ce053c00740118252) (ReplayFast.packedGroup 4 0x209c4168da5034e37e2004c001000a02bc00881b70dd500160058069000a003c00a80450242317c00480130f320a4c4234013800a003c02280128013001400780450012002c0908c43004e30840f1801518be09d40018b030bee00a412d866f0bd63614109800d1976066c0f84005801e01a400287f1108a1abc4214005801e006400f8005002d0066000802b02d2024c00c8034803f00040138009002a000c034802b0016007c1cd801908ca00d200fcc6316163124613829304ea078c33785eb1b0a3694109401b9b4203c200bc8470027003469e400580720ce4077400180160424001800500160424000800b03ee11f423c8013016e01545dc8099002e28344064017801607dc05b847908ae0fb423e804f021200440078ceb004e002400a8003141e034400d818f067a00bc01d801707f6007a00dc00300160424068801104d1004e00880610026215400884b30049004e00980310056002c23c855f03ee00440078ceb0006042426e8027001200540c381af09aa00dc4418a0d086e080c00f803b002e00cc016801b0042287c54c82530a7217c4562403381fa070c01940178016281c00b403b80ce01ec0ab805a8063004407f4013801e00c4262809500220624260800b016613146ee801280630254018403383aa0952018c1210062)) (q (ReplayFast.packedGroup 3 0xc00985f700560014004800d023a318467080c8801300040028009000e004c00a897b0082256a00ac001000e1364006815b1b160502006c00d1719002600a80078012001c00b40098002001c0058003002617dc015800f00220014021872f03f2369405486de800f001c00c800102b6003c06980088033004c24e8004800f002c001801d001a00ac0348df7001e1ebc5c6800710a5004e0028013036e005400981b7002f003c008811503fa275a00ac00f0022006c3804013800200ac007815b002625ec4458c610f920aec0e78b8c802700040ad80030016003c00e80098d5e2212002c0090002001400886eb036e) (ReplayFast.packedGroup 2 0x4600140018069001e36840004005801e00440028003000e1d2472d88a0800f0044002800302d2001c05d86fe800f368403440018002221a001c001001e0014005802b0006004c2fb80070012229444584d902d2362c4fa887d19c21e92004c0070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25350 : (runProg 6 (evenMask 217) (s25350,get4 s25350 0) p25350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s25350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5342,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z892 84),Z6172,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7358 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3550⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5465,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z6656 u104 104),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2253,(R Z7744 u28 28),Z2253,Z2253⟩,Z4371⟩,⟨⟨Z452,Z5625,Z452,Z452⟩,⟨(R u124 Z1424 124),(R Z6851 u104 104),(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R Z4810 u120 120)⟩,⟨⟨Z599,(R Z5783 u120 120),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z7043 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z3195 126),(R (R (R Z5024 u43 43) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5370 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z998 84),Z6264,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),Z7535,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3689⟩,⟨⟨(R Z295 u69 69),(R (R Z5494 u114 114) u115 115),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1219 84),(R Z6743 u104 104),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7767 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4523⟩,⟨⟨Z480,(R (R Z5669 u100 100) u120 120),Z480,Z480⟩,⟨(R u124 (R u84 Z1440 84) 124),(R Z6877 u104 104),(R u124 (R u84 Z1440 84) 124),(R u124 (R u84 Z1440 84) 124)⟩,Z2826,Z4849⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5820 u120 120),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7134 u28 28),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3322,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5398 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6424,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2042,(R Z7596 u28 28),Z2042,Z2042⟩,Z3982⟩,⟨⟨Z334,Z5538,Z334,Z334⟩,⟨(R u121 Z1277 121),Z6775,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z7799,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,(R Z4663 u120 120)⟩,⟨⟨(R Z517 u43 43),Z5709,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1580,Z6900,Z1580,Z1580⟩,(R u57 Z2939 57),(R (R (R Z4873 u43 43) u107 107) u120 120)⟩,⟨⟨(R u7 Z725 7),Z5960,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z7208,Z1825,Z1825⟩,Z3384,Z5269⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5435,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R Z6552 u28 28) u104 104),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z2136,(R Z7707 u104 104),Z2136,Z2136⟩,Z4239⟩,⟨⟨(R u1 Z398 1),(R Z5588 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z6832,Z1358,Z1358⟩,(R u121 Z2550 121),(R (R Z4775 u43 43) u107 107)⟩,⟨⟨Z576,(R (R Z5754 u43 43) u107 107),Z576,Z576⟩,⟨(R u80 Z1649 80),(R Z6994 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R u121 Z2964 121) u122 122),(R Z4947 u115 115)⟩,⟨⟨Z811,Z6048,Z811,Z811⟩,⟨Z1903,Z7265,Z1903,Z1903⟩,Z3443,(R Z5303 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5349 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u114 114),(R Z6196 u28 28),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1960,Z7367,Z1960,Z1960⟩,Z3637⟩,⟨⟨Z268,Z5469,Z268,Z268⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z6688 u104 104),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R Z2264 u43 43),(R (R Z7749 u28 28) u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z4406⟩,⟨⟨Z459,(R (R Z5640 u114 114) u120 120),Z459,Z459⟩,⟨(R u84 Z1428 84),(R Z6858 u104 104),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u85 Z2749 85),Z4828⟩,⟨⟨Z615,(R (R (R Z5793 u43 43) u107 107) u120 120),Z615,Z615⟩,⟨Z1718,(R Z7085 u28 28),Z1718,Z1718⟩,(R u63 Z3231 63),(R Z5033 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5377 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z6284,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),(R Z7547 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3725⟩,⟨⟨(R u7 Z308 7),(R Z5503 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,Z6753,Z1235,Z1235⟩,⟨(R Z2342 u110 110),Z7773,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R (R Z4554 u43 43) u107 107)⟩,⟨⟨Z484,(R (R (R (R Z5675 u43 43) u100 100) u107 107) u115 115),Z484,Z484⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),Z6885,(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,(R u63 Z2836 63),(R Z4856 u120 120)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5828 u115 115),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1787 u43 43),(R Z7147 u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3352,Z5227⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5412 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1054 85),Z6440,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z2052,Z7608,Z2052,Z2052⟩,Z4055⟩,⟨⟨(R u7 Z340 7),(R (R Z5551 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z6801 u104 104),Z1288,Z1288⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z7818 u104 104),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z4734⟩,⟨⟨(R Z540 u79 79),(R (R Z5717 u43 43) u107 107),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6923,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u57 Z2947 57),(R (R Z4889 u114 114) u115 115)⟩,⟨⟨(R u80 Z798 80),Z5980,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1833,(R Z7248 u28 28),Z1833,Z1833⟩,Z3390,(R Z5274 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5440 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1106 85),Z6572,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z7723 u104 104),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z4271⟩,⟨⟨(R u65 Z418 65),(R (R Z5599 u43 43) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z6838,Z1378,Z1378⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4789⟩,⟨⟨Z580,(R (R (R Z5758 u43 43) u107 107) u120 120),Z580,Z580⟩,⟨Z1659,(R Z6998 u28 28),Z1659,Z1659⟩,(R u57 Z3033 57),(R Z4960 u114 114)⟩,⟨⟨(R u65 Z847 65),Z6076,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1911,Z7279,Z1911,Z1911⟩,Z3449,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5355 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z6216 u104 104),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7491 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3645⟩,⟨⟨Z287,(R (R (R Z5475 u43 43) u107 107) u114 114),Z287,Z287⟩,⟨Z1182,Z6724,Z1182,Z1182⟩,⟨(R u124 Z2287 124),(R (R Z7754 u28 28) u104 104),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R (R Z4434 u43 43) u107 107)⟩,⟨⟨Z469,(R (R (R Z5654 u43 43) u100 100) u107 107),Z469,Z469⟩,⟨Z1432,Z6863,Z1432,Z1432⟩,(R u85 Z2761 85),(R Z4835 u120 120)⟩,⟨⟨Z631,(R (R (R Z5799 u43 43) u107 107) u120 120),Z631,Z631⟩,⟨Z1729,(R Z7118 u28 28),Z1729,Z1729⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z5048 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5383 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6376,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2019 71),Z7585,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3823⟩,⟨⟨(R u7 Z317 7),(R Z5515 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z6758,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z7779,Z2347,Z2347⟩,(R (R Z4595 u43 43) u107 107)⟩,⟨⟨Z488,(R (R Z5681 u100 100) u114 114),Z488,Z488⟩,⟨(R Z1496 u94 94),(R Z6891 u28 28),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R Z2874 u115 115) u120 120),(R Z4863 u115 115)⟩,⟨⟨Z683,(R Z5839 u114 114),Z683,Z683⟩,⟨(R (R Z1813 u100 100) u107 107),Z7155,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3359,(R Z5244 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5423,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z6508,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z2083,(R Z7623 u104 104),Z2083,Z2083⟩,Z4079⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5561 u115 115),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6811,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u80 Z2490 80),Z7827,(R u80 Z2490 80),(R u80 Z2490 80)⟩,(R (R Z4742 u43 43) u107 107)⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z5721 u43 43) u107 107),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1606,(R Z6961 u28 28),Z1606,Z1606⟩,(R u121 Z2956 121),Z4927⟩,⟨⟨(R u80 Z802 80),Z6004,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1879,(R (R Z7252 u28 28) u104 104),Z1879,Z1879⟩,Z3417,(R (R Z5281 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5448 u100 100) u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1128 u94 94),Z6592,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2166,(R Z7735 u28 28),Z2166,Z2166⟩,(R Z4303 u120 120)⟩,⟨⟨(R u65 Z427 65),Z5609,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z6842 u28 28),Z1389,Z1389⟩,Z2629,(R Z4796 u120 120)⟩,⟨⟨(R u80 Z584 80),(R Z5768 u114 114),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u65 Z1689 65),Z7008,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 (R u116 Z3106 116) 124),(R Z4995 u100 100)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z6100,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R Z1921 u69 69),(R Z7322 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3500,(R Z5321 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5363,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),Z6244,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R (R Z7526 u28 28) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3661⟩,⟨⟨Z291,(R Z5482 u114 114),Z291,Z291⟩,⟨Z1206,Z6737,Z1206,Z1206⟩,⟨Z2313,(R (R Z7760 u28 28) u104 104),Z2313,Z2313⟩,Z4455⟩,⟨⟨Z476,(R (R Z5660 u100 100) u120 120),Z476,Z476⟩,⟨(R u124 Z1436 124),(R Z6869 u104 104),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u126 Z2807 126),(R Z4842 u100 100)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5807 u43 43) u107 107) u115 115),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1756,(R Z7129 u28 28),Z1756,Z1756⟩,Z3317,(R Z5203 u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5387 u43 43) u107 107) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6408,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z2024 u104 104),(R Z7591 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3895⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),(R Z6769 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2429,Z7791,Z2429,Z2429⟩,(R (R (R Z4611 u43 43) u107 107) u120 120)⟩,⟨⟨Z492,(R (R (R Z5695 u100 100) u114 114) u120 120),Z492,Z492⟩,⟨(R u63 Z1560 63),Z6895,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2888,(R (R Z4869 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R Z7164 u104 104),Z1819,Z1819⟩,Z3376,(R (R Z5255 u100 100) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5428 u120 120),Z88,Z88⟩,⟨(R u85 (R Z1075 u69 69) 85),Z6532,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u121 Z2119 121),(R Z7693 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z4111 u120 120)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5577 u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6815,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u57 Z2509 57),(R Z4748 u120 120)⟩,⟨⟨Z555,(R (R Z5738 u114 114) u115 115),Z555,Z555⟩,⟨Z1637,(R Z6987 u104 104),Z1637,Z1637⟩,(R u121 Z2960 121),(R Z4940 u100 100)⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z6020,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1897,Z7257,Z1897,Z1897⟩,Z3427,Z5288⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5456,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1139 7),Z6632,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7740 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z4343⟩,⟨⟨Z436,(R (R (R Z5619 u43 43) u107 107) u114 114),Z436,Z436⟩,⟨Z1393,(R Z6847 u28 28),Z1393,Z1393⟩,(R (R Z2634 u52 52) u179 179),(R (R Z4804 u43 43) u107 107)⟩,⟨⟨(R u80 Z589 80),(R (R Z5774 u114 114) u115 115),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u65 Z1698 65),Z7024,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u124 (R Z3120 u122 122) 124),(R Z5018 u120 120)⟩,⟨⟨Z882,Z6136,Z882,Z882⟩,⟨Z1925,(R Z7354 u28 28),Z1925,Z1925⟩,Z3506,Z5332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5343 u43 43) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),Z6180,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7359 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3613⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5466,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z6664,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2255,(R Z7745 u28 28),Z2255,Z2255⟩,Z4379⟩,⟨⟨Z453,Z5628,Z453,Z453⟩,⟨(R u84 Z1425 84),Z6852,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z4813⟩,⟨⟨Z606,(R (R Z5789 u43 43) u107 107),Z606,Z606⟩,⟨Z1706,Z7044,Z1706,Z1706⟩,(R u126 Z3197 126),(R (R Z5025 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5373 u43 43) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),Z6268,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),Z7536,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3690⟩,⟨⟨(R Z296 u69 69),(R Z5495 u114 114),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1220 84),Z6744,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2334,Z7769,Z2334,Z2334⟩,(R Z4531 u114 114)⟩,⟨⟨Z481,(R (R (R Z5672 u43 43) u100 100) u107 107),Z481,Z481⟩,⟨Z1447,Z6878,Z1447,Z1447⟩,(R u63 Z2827 63),Z4852⟩,⟨⟨Z652,(R (R Z5823 u114 114) u115 115),Z652,Z652⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7136 u28 28),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3325,Z5218⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5403 u114 114) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z6428,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2044,Z7601,Z2044,Z2044⟩,Z4011⟩,⟨⟨(R u7 Z335 7),(R Z5539 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z6796 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z7800,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,(R Z4679 u114 114)⟩,⟨⟨(R Z518 u43 43),(R Z5711 u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1581,(R Z6907 u28 28),Z1581,Z1581⟩,(R u57 Z2940 57),(R Z4877 u114 114)⟩,⟨⟨(R u80 Z795 80),Z5964,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1827,(R Z7217 u28 28),Z1827,Z1827⟩,Z3385,Z5270⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5437 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6556 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2151,Z7708,Z2151,Z2151⟩,(R Z4243 u120 120)⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,Z6833,Z1372,Z1372⟩,(R u121 Z2551 121),(R Z4779 u115 115)⟩,⟨⟨(R u80 Z577 80),(R (R (R Z5755 u43 43) u107 107) u114 114),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u80 Z1651 80),(R Z6995 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z3018,(R Z4949 u120 120)⟩,⟨⟨(R u1 Z814 1),Z6052,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,(R Z7267 u104 104),Z1905,Z1905⟩,Z3445,(R (R Z5304 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5352 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z6200,Z917,Z917⟩,⟨Z1969,(R Z7378 u104 104),Z1969,Z1969⟩,Z3641⟩,⟨⟨Z269,(R Z5470 u120 120),Z269,Z269⟩,⟨(R u85 (R u71 Z1171 71) 85),Z6708,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u124 Z2280 124),(R Z7750 u28 28),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z4407⟩,⟨⟨Z461,(R Z5643 u115 115),Z461,Z461⟩,⟨(R u124 (R u84 Z1429 84) 124),Z6859,(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,Z2751,(R (R Z4829 u43 43) u107 107)⟩,⟨⟨Z620,(R (R (R Z5796 u43 43) u107 107) u114 114),Z620,Z620⟩,⟨Z1723,(R Z7097 u28 28),Z1723,Z1723⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5037 u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6292,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1997 7),Z7548,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3729⟩,⟨⟨(R u7 Z309 7),(R Z5509 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1239 57),(R Z6754 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u110 110),Z7775,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R (R Z4590 u43 43) u107 107)⟩,⟨⟨Z485,(R (R (R Z5676 u43 43) u100 100) u107 107),Z485,Z485⟩,⟨(R u85 Z1484 85),Z6887,(R u85 Z1484 85),(R u85 Z1484 85)⟩,Z2848,(R (R Z4859 u43 43) u107 107)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5829 u115 115) u120 120),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1788,Z7148,Z1788,Z1788⟩,Z3353,Z5231⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5419 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1058 85),Z6448,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2053,(R Z7613 u104 104),Z2053,Z2053⟩,Z4059⟩,⟨⟨(R u7 Z341 7),(R (R Z5552 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6802,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z7819,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z4736⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z5718 u43 43) u107 107),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R (R Z1603 u79 79) u127 127),Z6926,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4890 u114 114)⟩,⟨⟨(R u80 Z799 80),Z5988,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1836,(R Z7249 u28 28),Z1836,Z1836⟩,Z3412,(R (R Z5277 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5444 u100 100),Z141,Z141⟩,⟨(R u85 Z1108 85),Z6576,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7731,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z4275⟩,⟨⟨(R u65 Z421 65),(R Z5602 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z6839 u28 28),Z1381,Z1381⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4790 u43 43) u107 107)⟩,⟨⟨Z581,(R Z5763 u115 115),Z581,Z581⟩,⟨(R u1 Z1663 1),(R Z7000 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 (R u121 Z3048 121) 124),(R Z4963 u120 120)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z6080,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1914,(R Z7283 u104 104),Z1914,Z1914⟩,Z3488,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5358 u100 100) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z6224,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1975 u110 110),(R Z7522 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3647⟩,⟨⟨Z288,(R (R (R Z5476 u43 43) u107 107) u115 115),Z288,Z288⟩,⟨Z1197,Z6725,Z1197,Z1197⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z7755 u28 28),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,(R (R Z4435 u43 43) u107 107)⟩,⟨⟨Z470,(R Z5655 u100 100),Z470,Z470⟩,⟨(R u124 Z1433 124),(R Z6864 u104 104),(R u124 Z1433 124),(R u124 Z1433 124)⟩,(R u85 Z2764 85),(R Z4838 u100 100)⟩,⟨⟨Z632,(R (R (R (R Z5802 u43 43) u107 107) u114 114) u115 115),Z632,Z632⟩,⟨Z1734,Z7120,Z1734,Z1734⟩,(R u126 (R u124 Z3302 124) 126),Z5193⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5384 u43 43) u107 107) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6380,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2021 71),(R Z7588 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3854⟩,⟨⟨(R u71 Z319 71),(R Z5516 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1253 57),(R Z6759 u104 104),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,Z7781,Z2401,Z2401⟩,(R (R (R Z4599 u43 43) u107 107) u114 114)⟩,⟨⟨Z489,(R (R Z5687 u100 100) u114 114),Z489,Z489⟩,⟨Z1553,Z6892,Z1553,Z1553⟩,(R (R Z2875 u120 120) u127 127),Z4864⟩,⟨⟨(R u80 Z689 80),(R (R Z5840 u114 114) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7158 u104 104),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3372,(R (R (R Z5249 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5425 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z6512,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u57 Z2089 57),Z7631,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z4083⟩,⟨⟨(R u71 Z363 71),Z5562,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,Z6812,Z1322,Z1322⟩,⟨(R u80 Z2499 80),Z7829,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z4743⟩,⟨⟨Z546,(R (R (R Z5722 u43 43) u107 107) u120 120),Z546,Z546⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6967,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2957 121),(R (R Z4928 u43 43) u107 107)⟩,⟨⟨(R u80 Z803 80),Z6008,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1893,(R Z7253 u28 28),Z1893,Z1893⟩,Z3422,(R (R (R Z5282 u43 43) u107 107) u120 120)⟩⟩,⟨⟨⟨Z163,(R Z5450 u100 100),Z163,Z163⟩,⟨Z1129,Z6600,Z1129,Z1129⟩,⟨Z2171,(R (R Z7736 u28 28) u104 104),Z2171,Z2171⟩,(R (R Z4334 u43 43) u107 107)⟩,⟨⟨(R u65 Z428 65),Z5610,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R (R Z6843 u28 28) u104 104),Z1390,Z1390⟩,Z2631,Z4799⟩,⟨⟨(R u80 Z585 80),(R Z5769 u115 115),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u65 Z1692 65),Z7012,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u124 (R u116 Z3114 116) 124),Z5013⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z6108,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1922 u69 69),Z7329,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3501,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5364 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),Z6252,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),(R Z7527 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3663⟩,⟨⟨Z292,(R Z5483 u115 115),Z292,Z292⟩,⟨(R Z1207 u20 20),(R Z6738 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7762 u28 28) u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4459 u120 120)⟩,⟨⟨Z477,(R (R (R Z5663 u43 43) u100 100) u107 107),Z477,Z477⟩,⟨(R u84 Z1437 84),Z6870,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u126 Z2818 126),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R (R Z5808 u43 43) u107 107) u115 115) u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z7130 u28 28),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3318,Z5209⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5391 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R Z6412 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2035,(R (R Z7592 u28 28) u104 104),Z2035,Z2035⟩,Z3915⟩,⟨⟨(R u71 Z329 71),Z5532,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),Z6771,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2449 u79 79) u107 107),Z7793,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,(R Z4639 u120 120)⟩,⟨⟨Z499,(R (R Z5698 u100 100) u115 115),Z499,Z499⟩,⟨Z1564,(R Z6896 u104 104),Z1564,Z1564⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R Z4870 u43 43) u107 107) u114 114)⟩,⟨⟨(R u7 Z720 7),(R (R Z5857 u114 114) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z7179,Z1820,Z1820⟩,Z3378,(R (R Z5259 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5431 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z6536 u28 28),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z7694 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z4211⟩,⟨⟨Z387,(R (R Z5578 u115 115) u120 120),Z387,Z387⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6829 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u57 Z2512 57),Z4768⟩,⟨⟨Z561,(R (R Z5740 u114 114) u120 120),Z561,Z561⟩,⟨(R u80 Z1638 80),Z6988,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u121 Z2961 121),Z4942⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z6028,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1899,Z7261,Z1899,Z1899⟩,Z3428,(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5458 u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1146 7),(R Z6636 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7741 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z4355⟩,⟨⟨Z440,(R (R (R Z5620 u43 43) u107 107) u115 115),Z440,Z440⟩,⟨Z1421,Z6848,Z1421,Z1421⟩,(R (R Z2635 u52 52) u179 179),Z4805⟩,⟨⟨(R u80 Z590 80),(R (R Z5776 u114 114) u120 120),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u65 Z1700 65),Z7026,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5021 u43 43) u107 107)⟩,⟨⟨(R Z885 u20 20),Z6144,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1928,(R Z7355 u28 28),Z1928,Z1928⟩,Z3545,(R Z5334 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5346 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),Z6184,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1956,(R Z7361 u28 28),Z1956,Z1956⟩,Z3633⟩,⟨⟨Z247,(R Z5467 u114 114),Z247,Z247⟩,⟨(R u71 Z1165 71),Z6672,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2257,(R Z7747 u28 28),Z2257,Z2257⟩,(R (R Z4387 u43 43) u107 107)⟩,⟨⟨Z454,(R Z5629 u120 120),Z454,Z454⟩,⟨Z1426,Z6855,Z1426,Z1426⟩,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R Z4817 u43 43) u107 107)⟩,⟨⟨Z609,(R (R (R Z5790 u43 43) u107 107) u114 114),Z609,Z609⟩,⟨Z1712,Z7047,Z1712,Z1712⟩,(R u126 Z3201 126),(R (R (R Z5026 u43 43) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6272,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1993 7),(R Z7541 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3691⟩,⟨⟨(R Z298 u69 69),(R (R Z5496 u114 114) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1225 84),Z6745,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2336,(R Z7771 u104 104),Z2336,Z2336⟩,Z4539⟩,⟨⟨Z482,(R (R (R Z5673 u43 43) u100 100) u107 107),Z482,Z482⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),Z6880,(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,(R u63 Z2830 63),(R Z4853 u114 114)⟩,⟨⟨Z657,(R Z5824 u114 114),Z657,Z657⟩,⟨Z1765,(R Z7140 u104 104),Z1765,Z1765⟩,Z3326,(R Z5219 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5405 u114 114) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1051 85),(R Z6432 u104 104),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z2047,Z7602,Z2047,Z2047⟩,(R (R Z4014 u43 43) u107 107)⟩,⟨⟨(R u7 Z337 7),(R (R Z5542 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z6799,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,(R Z7808 u104 104),Z2454,Z2454⟩,(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R Z519 u43 43),(R Z5712 u115 115),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1590,Z6908,Z1590,Z1590⟩,(R u57 Z2945 57),(R Z4878 u115 115)⟩,⟨⟨(R u80 Z796 80),Z5968,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1829,(R Z7222 u104 104),Z1829,Z1829⟩,Z3386,(R Z5272 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5438 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1103 85),(R Z6560 u28 28),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7713 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z4263⟩,⟨⟨(R u1 Z402 1),(R (R Z5592 u100 100) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,(R Z6834 u104 104),Z1373,Z1373⟩,(R (R Z2556 u114 114) u115 115),Z4784⟩,⟨⟨(R u80 Z578 80),(R (R (R Z5756 u43 43) u107 107) u115 115),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1652 80),(R (R Z6996 u28 28) u104 104),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u63 (R u57 Z3029 57) 63),Z4956⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z6060,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1908,(R Z7273 u104 104),Z1908,Z1908⟩,Z3446,Z5313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5353 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,Z6208,Z932,Z932⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7383 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3642⟩,⟨⟨Z270,(R (R Z5473 u43 43) u107 107),Z270,Z270⟩,⟨(R u71 Z1172 71),Z6713,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2281,(R Z7751 u28 28),Z2281,Z2281⟩,(R Z4411 u120 120)⟩,⟨⟨Z462,(R Z5647 u120 120),Z462,Z462⟩,⟨(R u124 Z1430 124),Z6860,(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u85 Z2755 85),Z4830⟩,⟨⟨Z621,(R (R (R Z5797 u43 43) u107 107) u115 115),Z621,Z621⟩,⟨Z1724,Z7099,Z1724,Z1724⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5379 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1004 84),Z6352,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2016 71),(R Z7557 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3756⟩,⟨⟨(R u7 Z312 7),(R (R Z5512 u43 43) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1242 57),Z6755,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2345 u110 110),(R Z7777 u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R (R Z4591 u43 43) u107 107)⟩,⟨⟨Z486,(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120),Z486,Z486⟩,⟨Z1485,Z6888,Z1485,Z1485⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),Z4860⟩,⟨⟨(R u80 Z679 80),(R Z5832 u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1790 u43 43),(R Z7153 u104 104),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3355,(R (R Z5238 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5420,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1060 85),(R Z6496 u28 28),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z2054,Z7614,Z2054,Z2054⟩,Z4067⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5553 u43 43) u107 107) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6808 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z7823 u104 104),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z4738⟩,⟨⟨(R Z543 u107 107),(R (R (R Z5719 u43 43) u107 107) u114 114),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6929,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u121 Z2954 121),(R (R Z4891 u114 114) u120 120)⟩,⟨⟨(R u80 Z800 80),(R Z5992 u28 28),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1871,(R Z7250 u28 28),Z1871,Z1871⟩,Z3413,(R (R (R Z5279 u43 43) u107 107) u114 114)⟩⟩,⟨⟨⟨Z156,(R (R (R Z5445 u43 43) u100 100) u107 107),Z156,Z156⟩,⟨(R u85 Z1112 85),Z6580,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7733 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u65 Z422 65),(R Z5605 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z6840 u28 28),Z1384,Z1384⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4793 u114 114)⟩,⟨⟨Z582,Z5764,Z582,Z582⟩,⟨(R u1 Z1666 1),Z7003,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u124 (R u116 Z3102 116) 124),Z4981⟩,⟨⟨(R u65 Z851 65),(R Z6084 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u69 69),(R Z7286 u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3489,(R (R Z5318 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5359 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),Z6232,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7523 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3649⟩,⟨⟨Z289,(R (R Z5477 u43 43) u107 107),Z289,Z289⟩,⟨(R Z1203 u20 20),(R Z6726 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2295,(R Z7756 u28 28),Z2295,Z2295⟩,Z4439⟩,⟨⟨Z472,(R (R Z5657 u100 100) u114 114),Z472,Z472⟩,⟨(R u84 Z1434 84),Z6865,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2766,(R Z4839 u100 100)⟩,⟨⟨Z635,(R (R (R Z5803 u43 43) u107 107) u114 114),Z635,Z635⟩,⟨Z1735,(R Z7123 u104 104),Z1735,Z1735⟩,(R u126 (R u124 Z3303 124) 126),Z5198⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5385 u43 43) u107 107) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z6392,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2022 71),(R Z7589 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3866⟩,⟨⟨(R u71 Z321 71),Z5517,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),Z6760,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2404 63),(R Z7787 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R (R (R Z4603 u43 43) u107 107) u115 115)⟩,⟨⟨Z490,(R (R (R Z5693 u100 100) u114 114) u115 115),Z490,Z490⟩,⟨Z1554,Z6893,Z1554,Z1554⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4865 u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5844 u115 115) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7159,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,Z3373,(R (R Z5253 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5426 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z6516 u104 104),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u121 Z2115 121),(R Z7690 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5563 u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6813 u104 104),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7843 u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,(R Z4745 u114 114)⟩,⟨⟨Z548,Z5728,Z548,Z548⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6968,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2958 121),Z4937⟩,⟨⟨(R u80 Z804 80),(R Z6012 u104 104),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1894,(R Z7254 u28 28),Z1894,Z1894⟩,Z3424,(R Z5286 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5454,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),Z6620,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R Z7737 u28 28),Z2177,Z2177⟩,Z4339⟩,⟨⟨(R u65 Z430 65),(R (R Z5617 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z6844 u28 28),Z1391,Z1391⟩,Z2632,Z4800⟩,⟨⟨Z587,Z5770,Z587,Z587⟩,⟨(R u65 Z1694 65),(R Z7017 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u124 (R u116 Z3115 116) 124),(R Z5015 u114 114)⟩,⟨⟨Z864,Z6120,Z864,Z864⟩,⟨(R Z1923 u69 69),(R Z7343 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3503,(R Z5324 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5367 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u115 115),(R Z6256 u28 28),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1986 7),(R Z7530 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3665⟩,⟨⟨Z293,Z5484,Z293,Z293⟩,⟨(R u84 Z1209 84),Z6739,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7763 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩,⟨⟨Z478,(R Z5665 u100 100),Z478,Z478⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z6874 u104 104),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,(R (R Z2821 u114 114) u120 120),(R (R Z4844 u100 100) u115 115)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5811 u43 43) u107 107) u120 120),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1760 u100 100),(R (R Z7132 u28 28) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3319,(R (R Z5213 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5392 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6416,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2036,(R Z7593 u28 28),Z2036,Z2036⟩,(R Z3927 u100 100)⟩,⟨⟨(R u71 Z332 71),Z5534,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z6772,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z7795,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z4659⟩,⟨⟨Z514,(R (R Z5702 u100 100) u120 120),Z514,Z514⟩,⟨(R u63 Z1566 63),Z6897,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R Z4871 u43 43) u107 107) u115 115)⟩,⟨⟨(R u7 Z722 7),(R (R Z5863 u115 115) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z7185,Z1822,Z1822⟩,Z3380,Z5260⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5432,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z6544 u28 28),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z7696 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z4218 u43 43) u107 107)⟩,⟨⟨(R u1 Z389 1),(R Z5581 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z6830,Z1341,Z1341⟩,(R u57 Z2515 57),(R Z4772 u100 100)⟩,⟨⟨(R u80 Z573 80),(R Z5743 u115 115),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u80 Z1640 80),(R Z6992 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2962 121),(R (R Z4943 u43 43) u107 107)⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z6036,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1900,Z7262,Z1900,Z1900⟩,Z3430,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5461 u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1148 7),Z6644,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7742 u28 28),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R Z4358 u120 120)⟩,⟨⟨Z443,(R (R Z5621 u43 43) u107 107),Z443,Z443⟩,⟨(R u84 Z1422 84),Z6849,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2719,(R Z4807 u114 114)⟩,⟨⟨(R u80 Z591 80),(R Z5779 u115 115),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u65 Z1701 65),(R Z7027 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R Z887 u20 20),Z6148,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,(R Z7356 u28 28),Z1931,Z1931⟩,Z3546,Z5336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5348,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),Z6192,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,(R Z7365 u104 104),Z1957,Z1957⟩,Z3635⟩,⟨⟨Z267,(R Z5468 u115 115),Z267,Z267⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z6680 u104 104),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2260,(R Z7748 u28 28),Z2260,Z2260⟩,Z4391⟩,⟨⟨Z456,(R Z5632 u114 114),Z456,Z456⟩,⟨(R u124 Z1427 124),Z6856,(R u124 Z1427 124),(R u124 Z1427 124)⟩,Z2746,Z4822⟩,⟨⟨Z612,(R (R (R Z5791 u43 43) u107 107) u115 115),Z612,Z612⟩,⟨Z1715,(R Z7048 u104 104),Z1715,Z1715⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),Z5029⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5376 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),(R Z6276 u104 104),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1995 7),Z7542,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3696⟩,⟨⟨(R u7 Z304 7),(R Z5499 u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1232 u120 120),Z6747,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2339,Z7772,Z2339,Z2339⟩,(R Z4543 u120 120)⟩,⟨⟨Z483,(R (R (R (R Z5674 u43 43) u100 100) u107 107) u114 114),Z483,Z483⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),Z6884,(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,Z2832,(R Z4854 u115 115)⟩,⟨⟨(R (R (R Z673 u16 16) u30 30) u142 142),(R (R Z5825 u114 114) u120 120),(R (R (R Z673 u16 16) u30 30) u142 142),(R (R (R Z673 u16 16) u30 30) u142 142)⟩,⟨Z1768,Z7141,Z1768,Z1768⟩,Z3351,Z5225⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5409 u115 115) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1053 85),Z6436,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z2048,(R Z7607 u104 104),Z2048,Z2048⟩,Z4019⟩,⟨⟨(R u7 Z338 7),Z5544,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1282,Z6800,Z1282,Z1282⟩,⟨Z2459,(R Z7809 u104 104),Z2459,Z2459⟩,(R Z4711 u120 120)⟩,⟨⟨Z522,(R Z5714 u120 120),Z522,Z522⟩,⟨(R Z1600 u79 79),(R Z6922 u28 28),(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R u57 Z2946 57),(R Z4886 u120 120)⟩,⟨⟨(R u80 Z797 80),Z5976,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1831,Z7224,Z1831,Z1831⟩,Z3388,Z5273⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5439,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1105 85),(R Z6568 u28 28),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7714,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R Z4267 u100 100)⟩,⟨⟨(R u65 Z415 65),Z5598,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z6835,Z1375,Z1375⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4788⟩,⟨⟨(R u80 Z579 80),(R (R Z5757 u43 43) u107 107),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R Z1654 u94 94),(R Z6997 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4957 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),Z6068,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1909,Z7274,Z1909,Z1909⟩,Z3447,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,Z6212,Z935,Z935⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7388 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3644⟩,⟨⟨Z272,(R (R Z5474 u43 43) u107 107),Z272,Z272⟩,⟨(R u71 Z1175 71),(R Z6721 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u124 Z2284 124),(R Z7753 u28 28),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z4427⟩,⟨⟨Z464,(R Z5653 u100 100),Z464,Z464⟩,⟨(R u84 Z1431 84),Z6862,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u85 Z2758 85),(R Z4832 u114 114)⟩,⟨⟨Z625,(R (R Z5798 u43 43) u107 107),Z625,Z625⟩,⟨Z1726,(R Z7102 u104 104),Z1726,Z1726⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5047 u115 115)⟩⟩,⟨⟨⟨Z35,(R (R Z5382 u43 43) u107 107),Z35,Z35⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6360,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2018 71),(R Z7578 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3818⟩,⟨⟨(R u7 Z316 7),Z5513,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),Z6757,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2346 u110 110),Z7778,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R (R Z4594 u43 43) u107 107)⟩,⟨⟨Z487,(R Z5680 u100 100),Z487,Z487⟩,⟨(R u85 Z1487 85),Z6890,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z4862 u114 114)⟩,⟨⟨(R u80 Z680 80),(R (R Z5838 u114 114) u115 115),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1791 u43 43),Z7154,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3357,Z5243⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5422 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1067 85),Z6500,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z2055,Z7620,Z2055,Z2055⟩,Z4071⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5554 u43 43) u107 107) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6810,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u80 Z2487 80),(R Z7824 u104 104),(R u80 Z2487 80),(R u80 Z2487 80)⟩,(R Z4739 u100 100)⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R (R Z5720 u43 43) u107 107) u115 115),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6931,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u121 Z2955 121),Z4921⟩,⟨⟨(R u80 Z801 80),Z5996,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1876,(R Z7251 u28 28),Z1876,Z1876⟩,Z3415,(R (R (R Z5280 u43 43) u107 107) u115 115)⟩⟩,⟨⟨⟨Z159,(R Z5446 u100 100),Z159,Z159⟩,⟨Z1121,(R Z6584 u104 104),Z1121,Z1121⟩,⟨Z2164,(R Z7734 u28 28),Z2164,Z2164⟩,Z4299⟩,⟨⟨(R u65 Z424 65),(R (R Z5608 u43 43) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R Z6841 u28 28),Z1388,Z1388⟩,Z2626,(R Z4794 u115 115)⟩,⟨⟨(R u80 Z583 80),(R Z5765 u120 120),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1672 1),Z7006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u124 (R u116 Z3105 116) 124),Z4984⟩,⟨⟨(R u65 Z853 65),Z6092,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u69 69),Z7313,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3498,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5360 u100 100) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z6240,Z943,Z943⟩,⟨Z1977,(R Z7524 u28 28),Z1977,Z1977⟩,Z3651⟩,⟨⟨Z290,(R (R (R Z5478 u43 43) u107 107) u120 120),Z290,Z290⟩,⟨(R Z1205 u20 20),Z6727,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,(R (R Z7759 u28 28) u104 104),Z2310,Z2310⟩,Z4443⟩,⟨⟨Z473,(R (R Z5658 u100 100) u115 115),Z473,Z473⟩,⟨(R u124 (R u84 Z1435 84) 124),Z6866,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,(R u126 Z2806 126),(R (R (R Z4840 u43 43) u100 100) u107 107)⟩,⟨⟨Z644,(R (R (R (R Z5804 u43 43) u107 107) u114 114) u120 120),Z644,Z644⟩,⟨Z1743,(R Z7128 u28 28),Z1743,Z1743⟩,(R u126 Z3306 126),Z5200⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5386 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6400,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2023 71),(R Z7590 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3868⟩,⟨⟨(R u71 Z322 71),(R Z5518 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z6763,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2411 63),(R Z7790 u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R (R (R Z4610 u43 43) u107 107) u120 120)⟩,⟨⟨Z491,(R (R Z5694 u100 100) u114 114),Z491,Z491⟩,⟨(R u63 Z1557 63),Z6894,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R Z2877 u115 115) u127 127),(R (R Z4868 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),(R (R Z5853 u114 114) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z7163 u104 104),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,Z3375,(R Z5254 u100 100)⟩⟩,⟨⟨⟨Z87,Z5427,Z87,Z87⟩,⟨(R u85 (R Z1074 u69 69) 85),Z6524,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u121 Z2117 121),(R (R Z7692 u28 28) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z4107⟩,⟨⟨(R u71 Z366 71),Z5568,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6814,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2507,(R Z7845 u104 104),Z2507,Z2507⟩,(R Z4746 u115 115)⟩,⟨⟨Z550,(R Z5729 u120 120),Z550,Z550⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z6982 u28 28),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2959 121),Z4939⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z6016,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1895,(R Z7256 u28 28),Z1895,Z1895⟩,Z3425,(R Z5287 u115 115)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5455 u43 43) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1137 7),Z6628,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7738 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z4342⟩,⟨⟨(R u65 Z431 65),(R (R Z5618 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z6845 u28 28),Z1392,Z1392⟩,Z2633,Z4803⟩,⟨⟨Z588,(R Z5771 u120 120),Z588,Z588⟩,⟨(R u65 Z1695 65),Z7018,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u124 (R u116 Z3117 116) 124),(R Z5016 u115 115)⟩,⟨⟨Z873,Z6128,Z873,Z873⟩,⟨Z1924,(R Z7353 u28 28),Z1924,Z1924⟩,Z3505,Z5327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5368 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z997 84),Z6260,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),Z7532,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3670⟩,⟨⟨(R Z294 u69 69),(R Z5485 u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1213 84),Z6741,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7765 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R (R (R Z4479 u43 43) u100 100) u107 107)⟩,⟨⟨Z479,(R (R Z5667 u100 100) u115 115),Z479,Z479⟩,⟨(R u124 Z1439 124),(R Z6875 u104 104),(R u124 Z1439 124),(R u124 Z1439 124)⟩,Z2825,(R (R Z4846 u100 100) u120 120)⟩,⟨⟨(R Z650 u69 69),(R Z5818 u115 115),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7133 u28 28),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3321,Z5214⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5394 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6420,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2041,(R Z7594 u28 28),Z2041,Z2041⟩,(R (R Z3939 u43 43) u107 107)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z5537 u115 115),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u121 Z1276 121),(R Z6774 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7798 u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,(R Z4662 u120 120)⟩,⟨⟨(R Z515 u43 43),(R (R Z5708 u43 43) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 Z1569 63),Z6898,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z4872 u43 43) u107 107)⟩,⟨⟨(R u7 Z723 7),Z5956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z7205 u28 28),Z1823,Z1823⟩,Z3382,(R (R Z5268 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5434 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R Z6548 u28 28),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R Z2131 u107 107),Z7701,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z4227⟩,⟨⟨(R u1 Z392 1),(R Z5587 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,Z6831,Z1352,Z1352⟩,(R u57 Z2518 57),Z4774⟩,⟨⟨Z574,(R (R Z5753 u43 43) u107 107),Z574,Z574⟩,⟨(R u80 Z1642 80),(R Z6993 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u121 Z2963 121),(R Z4946 u114 114)⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z6040,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1902,Z7264,Z1902,Z1902⟩,Z3441,(R Z5293 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5464 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z6652,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R (R Z7743 u28 28) u104 104),Z2242,Z2242⟩,(R Z4359 u120 120)⟩,⟨⟨Z446,(R (R (R Z5622 u43 43) u107 107) u120 120),Z446,Z446⟩,⟨Z1423,Z6850,Z1423,Z1423⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4808 u115 115)⟩,⟨⟨Z596,(R (R Z5780 u115 115) u120 120),Z596,Z596⟩,⟨(R u65 Z1703 65),Z7033,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z5023 u43 43) u107 107) u114 114)⟩,⟨⟨(R u84 Z891 84),Z6168,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1937,(R (R Z7357 u28 28) u104 104),Z1937,Z1937⟩,Z3547,(R Z5340 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25350 ok25350)
