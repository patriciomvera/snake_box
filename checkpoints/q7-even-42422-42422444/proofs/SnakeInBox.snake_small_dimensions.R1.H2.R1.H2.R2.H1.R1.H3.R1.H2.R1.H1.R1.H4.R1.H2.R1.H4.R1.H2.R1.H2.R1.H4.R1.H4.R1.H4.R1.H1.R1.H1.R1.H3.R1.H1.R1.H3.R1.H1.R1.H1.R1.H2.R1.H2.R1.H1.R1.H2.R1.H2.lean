import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s41543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918817895927611416) (lf 57349) (lf 57349)) (node (lf 6375596055) (lf 9150422824656682041388) (lf 6375596055) (lf 6375596055)) (node (lf 140750441922736) (lf 134701583761450) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589668560) (lf 936849887629803542) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1253513) (lf 954865381221548043) (lf 1253513) (lf 1253513)) (node (lf 8412526040113556504708) (lf 9150611980239078457396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13960265864) (lf 828744803935240200) (lf 13960265864) (lf 13960265864)) (node (lf 7584211047) (lf 130854232637472) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940553) (lf 6641530511643681980440) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 8855473095452583051340) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220432) (lf 675616915825278988) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17181868252) (lf 1071950177185234986) (lf 17181868252) (lf 17181868252))) (node (node (lf 18143619768329) (lf 9150611964845915668504) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002839869819446395028) (lf 134699570495500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769369) (lf 855765297221861396) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 1071978764487688286) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 810733698323546123) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 8412724198492798189612) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 16443179096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57181383442500) (lf 84668301180954) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 112711552868493) (lf 1035933474257109003) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416491657) (lf 8486484160886587736122) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 6493992579054663139336) (lf 1679437) (lf 1679437)) (node (lf 62129789796432) (lf 6494019616045590200356) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14161207443) (lf 9150359763266782461976) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 8486511200076538052698) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206673) (lf 76971719786508) (lf 15101206673) (lf 15101206673)) (node (lf 3252619) (lf 999895881279586352) (lf 3252619) (lf 3252619))) (node (node (lf 101165338624136) (lf 8486313007608072929308) (lf 101165338624136) (lf 101165338624136)) (node (lf 16711688377) (lf 1103472078725873686) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 765693306419363860) (lf 122610245001371) (lf 122610245001371)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 864785690750451723) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 8855274923874838855732) (lf 11476967587) (lf 11476967587)) (node (lf 14295867589) (lf 134703462678598) (lf 14295867589) (lf 14295867589)) (node (lf 61029808136231) (lf 7453340374375221149722) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385035) (lf 1026937269984591883) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 8265096213702441074752) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989769924) (lf 999900281473581064) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 6577340466) (lf 828755801064947750) (lf 6577340466) (lf 6577340466))) (node (node (lf 86321931657363) (lf 8486340027006813945880) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686381) (lf 9150621013826612281444) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 792710506137124876) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 936859785516154954) (lf 3162383) (lf 3162383))) (node (node (lf 981871590655615122) (lf 8855355975473992138780) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104466155389082) (lf 134700510019610) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832738461) (lf 8191291198819703324692) (lf 14832738461) (lf 14832738461)) (lf 3293521))) (node (node (node (lf 319495) (lf 1008905279020367879) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 8043735278220454035508) (lf 11611185315) (lf 11611185315)) (node (lf 13893165251) (lf 5682227753418909384712) (lf 13893165251) (lf 13893165251)) (node (lf 62129454243941) (lf 101166478606368) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 927837191354318982) (lf 1080987063388209163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292645) (lf 9150611986836148224064) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 6493920523659648335884) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 7231916403891613597738) (lf 16712130791) (lf 16712130791))) (node (node (lf 6641530511650192507012) (lf 8043735262827291246616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 1103496267042521096) (lf 12148170915) (lf 12148170915)) (node (lf 14967005383) (lf 891789697939456012) (lf 14967005383) (lf 14967005383)) (node (lf 3162395) (lf 999903577189843006) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230797) (lf 9150593952646429409308) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565935583390) (lf 1103486373316771876) (lf 105565935583390) (lf 105565935583390)) (node (lf 1008928926708908190) (lf 6272631657866327261206) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162479)))) (node (node (node (node (lf 548869) (lf 1008889885857349643) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 8855301941074556616748) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1103490772168654896) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 7305766419586253045782) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 1080966172666970119) (lf 614411) (lf 614411)) (node (lf 11745419427) (lf 7527136375461634375738) (lf 11745419427) (lf 11745419427)) (node (lf 99739700883462732043010058) (lf 675614717875765256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143398363182) (lf 999903577189629984) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1543675923) (lf 8412417942723020161048) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 9150566961834990714964) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 828747003226963980) (lf 123709085573325) (lf 123709085573325)) (node (lf 770110) (lf 101166881636400) (lf 770110) (lf 770110))) (node (node (lf 48930482233365) (lf 6641602571436743295004) (lf 48930482233365) (lf 48930482233365)) (node (lf 3422871575) (lf 1103475377126588436) (lf 3422871575) (lf 3422871575)) (node (lf 12691900407449987481624) (lf 6272631656766815633428) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3195179))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 1335443) (lf 1335443)) (node (lf 87045020344130017658339344) (lf 8486529189186280128556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 1103489673596534846) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 7674611231267590848538) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552966797) (lf 1116998268757737483) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768164659336) (lf 8855446063959214129210) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 7305658325498614562824) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363537) (lf 828759099465662500) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 7822230218754297856024) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 8855464095949909688410) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 738667310608580620) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 104465953390654) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 8264979100320919928860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 134702523662358) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 891813891221798932) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 1008900880973791243) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 8043645206227906461748) (lf 12013854883) (lf 12013854883)) (node (lf 14295801989) (lf 134703731245130) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526599) (lf 936833390794637338) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 1117009263874179083) (lf 647215) (lf 647215)) (node (lf 12550791339) (lf 9150539929242110165056) (lf 12550791339) (lf 12550791339)) (node (lf 990906280989720716) (lf 855758701897170952) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007219) (lf 855785095410728998) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 7822284261949826400280) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460881) (lf 1103463281693196296) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 882806691430170636) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 114361558040656) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 8412670146501176623132) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 16443179040) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338139) (lf 693636808134836246) (lf 6510338139) (lf 6510338139)) (lf 3227993))) (node (node (node (lf 1368199) (lf 1026919677798285323) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 8855392017465150701620) (lf 125905692565667) (lf 125905692565667)) (node (lf 1892551) (lf 6493884492663606050824) (lf 1892551) (lf 1892551)) (node (lf 1621357445551800420) (lf 101166881308704) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 3288473613) (lf 1080989263955099748) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 8412670172889455689804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 7305577262904345001996) (lf 13893198023) (lf 13893198023)) (node (lf 8121024600) (lf 936849888971980842) (lf 8121024600) (lf 8121024600))) (node (node (lf 7822230220957683957892) (lf 8855392002071987912728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 837768498751226002) (lf 1103463281961631756) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14966907031) (lf 8191291194421656813580) (lf 14966907031) (lf 14966907031)) (node (lf 3293467) (lf 909835982286176326) (lf 3293467) (lf 3293467))) (node (node (lf 120956816408716) (lf 8855473069064303984668) (lf 120956816408716) (lf 120956816408716)) (node (lf 1581121) (lf 134701180977188) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 738672809240461334) (lf 53332689952801) (lf 53332689952801)) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 1035911484024225803) (lf 548875) (lf 548875)) (node (lf 999903581552459926) (lf 8265096202707324796972) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13624713411) (lf 1103503966308384816) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 909809594007109654) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 954868683179196480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 8486367067296275890234) (lf 11879637157) (lf 11879637157)) (node (lf 13893214411) (lf 765686706262507528) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 114355115524128) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 6641602569237720039448) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 9150593983432754987092) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353743) (lf 693631314334793740) (lf 132506252353743) (lf 132506252353743)) (node (lf 17249018049) (lf 855780693203468336) (lf 17249018049) (lf 17249018049))) (node (node (lf 84122774184073) (lf 8412490002516081475612) (lf 84122774184073) (lf 84122774184073)) (node (lf 3355754518) (lf 1103489670777962516) (lf 3355754518) (lf 3355754518)) (node (lf 51683154083914) (lf 7674584206371291693076) (lf 51683154083914) (lf 51683154083914)) (lf 3211569))) (node (node (node (lf 1089541) (lf 1026906483658555399) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 9150620983040286703660) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940565910645915652) (lf 134702925938750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134155788124324) (lf 7674638252865355120666) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 918828892453732493) (lf 1035940071326973963) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1400875) (lf 9150611983537613340730) (lf 1400875) (lf 1400875)) (node (lf 43985633050636) (lf 7010528434717234380808) (lf 43985633050636) (lf 43985633050636)) (node (lf 140753663541456) (lf 855785095276511268) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46731190542357) (lf 8486313005409049673752) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 9150666044325327929434) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 828755799320117260) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 909834889216999492) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 7822284264148849655836) (lf 102814874558611) (lf 102814874558611)) (node (lf 34088820228122) (lf 1103492969447112726) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832853205) (lf 855765298966937620) (lf 14832853205) (lf 14832853205)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 1080958476085460999) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 8855301945472603127860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 134704133898320) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 1071941381092212762) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 1080983764853276683) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 8855419045659984740416) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 74773770731528) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 936849888703545382) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 8486367048604578218008) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 1103473177297993736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216432660) (lf 999900281742016524) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227925) (lf 130854232637528) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 8265123215508996046876) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592287) (lf 134703730999328) (lf 4362592287) (lf 4362592287)) (node (lf 12913153249393756454942) (lf 792716001010778134) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244383))) (node (node (node (lf 9739988966106397196292) (lf 1080962874132037639) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 8855419039062914973748) (lf 15369347237) (lf 15369347237)) (node (lf 14027382981) (lf 666607513789169672) (lf 14027382981) (lf 14027382981)) (node (lf 16040681643) (lf 1071953475719790624) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957257) (lf 1117018059967332363) (lf 5435957257) (lf 5435957257)) (node (lf 96768634421388) (lf 8412697194487219961932) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714439) (lf 8191020978444014092300) (lf 16040714439) (lf 16040714439)) (node (lf 141303956299961) (lf 7453340383171314171946) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10268893331) (lf 8486484142194890063896) (lf 10268893331) (lf 10268893331)) (node (lf 29140413874196) (lf 1103472078054785036) (lf 29140413874196) (lf 29140413874196)) (node (lf 122059885166742) (lf 675621310113693716) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244321) (lf 999910174259609674) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 7822230229749414133804) (lf 2214846491) (lf 2214846491)) (node (lf 4362469408) (lf 1103478676869480486) (lf 4362469408) (lf 4362469408)) (node (lf 53332622835744) (lf 6494019608349008805910) (lf 53332622835744) (lf 53332622835744)) (lf 702645113813434392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976279532273688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 8265123224305089069100) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161600707) (lf 134703329247300) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 765696601867157530) (lf 1859747) (lf 1859747))) (node (node (lf 95117487743109) (lf 1008911878707740736) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879637129) (lf 8265096210403906191418) (lf 11879637129) (lf 11879637129)) (node (lf 13893198019) (lf 74772696530952) (lf 13893198019) (lf 13893198019)) (node (lf 62129856913489) (lf 130849266401312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 8264916047727113371672) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 8855473099850629562452) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 101164465258508) (lf 132506252353741) (lf 132506252353741)) (node (lf 1157561459784024256) (lf 936845485422542896) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84122707067016) (lf 7822230220953321111580) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416622745) (lf 134700107235348) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 7674593213570546450452) (lf 122610379350171) (lf 122610379350171)) (lf 3326257))) (node (node (node (lf 4630585349) (lf 1116978478555529244) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 8043618184630142189620) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 1103503967650562116) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616135) (lf 891813891624452122) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385041) (lf 1117004865827602443) (lf 385041) (lf 385041)) (node (lf 10994520702001000833034) (lf 8412634137495366893632) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 112713566560397) (lf 792708308187611144) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753663295664) (lf 909817290588504100) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 46732801122309) (lf 7822257240352062128152) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686383) (lf 8855473106447699329120) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 765688909446594572) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 108863999901766) (lf 3244301) (lf 3244301))) (node (node (lf 120407194820755) (lf 8486367050803601473564) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 134700509429786) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 7674737328758622568468) (lf 15101305037) (lf 15101305037)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 837768490630152203) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 8265060178308352278580) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 134706147213400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720846502) (lf 101166210138144) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695879) (lf 1035951068658057312) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 8855446067257749012544) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731147) (lf 666609712812425228) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 1071957877524906022) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626117) (lf 8265060162915189489688) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187619) (lf 1103486371437723656) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269653364884) (lf 855760900920426508) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211543) (lf 891817185730150462) (lf 3211543) (lf 3211543))) (node (node (lf 15944663597068) (lf 9150566931048665137180) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691405487) (lf 16442523680) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 82469277925398) (lf 15101321423) (lf 15101321423)) (lf 3178857))) (node (node (node (lf 1122437) (lf 1116991672695062580) (lf 1122437) (lf 1122437)) (node (lf 99517413499013) (lf 8855446060660679245876) (lf 99517413499013) (lf 99517413499013)) (node (lf 13960265924) (lf 666607517547266056) (lf 13960265924) (lf 13960265924)) (node (lf 15973564586) (lf 114361557975072) (lf 15973564586) (lf 15973564586))) (node (node (lf 9731940489) (lf 1117019159478976523) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 9150593979034708475980) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 6051207673089068548108) (lf 62128917192783) (lf 62128917192783)) (node (lf 140754200461496) (lf 882798991359115306) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1253401) (lf 8855446045267516456984) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 1103486371706159116) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568218308758) (lf 675621314945531924) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195173) (lf 999913473465630800) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 8486313016404165951532) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695665) (lf 134701315325990) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 828759098526138390) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 837753097467133963))))) (node (node (node (node (node (lf 90117) (lf 954846692946640920) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 8043645201829859950636) (lf 6375858207) (lf 6375858207)) (node (lf 140750441873584) (lf 134702523875376) (lf 140750441873584) (lf 140750441873584)) (node (lf 140752589652176) (lf 101165136805910) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 106507) (lf 981886979388424203) (lf 106507) (lf 106507)) (node (lf 1368103) (lf 8855473082258443518004) (lf 1368103) (lf 1368103)) (node (lf 13960249480) (lf 7010438362724686807048) (lf 13960249480) (lf 13960249480)) (node (lf 7584210991) (lf 891817184522125344) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 7084252369413516525592) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 9150621000632472748108) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 6125012663782550487052) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449862207) (lf 855785096081817648) (lf 7449862207) (lf 7449862207))) (node (node (lf 48930482233367) (lf 8855473066865280729112) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098977826827436180) (lf 1103464382010146836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549291054346960920) (lf 936830091722489876) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3309863))) (node (node (node (lf 1204359) (lf 837755296490422283) (lf 1204359) (lf 1204359)) (node (lf 35736342700049) (lf 8486511174787770613804) (lf 35736342700049) (lf 35736342700049)) (node (lf 1613893) (lf 134705074077790) (lf 1613893) (lf 1613893)) (node (lf 57181383442468) (lf 828753601236353050) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 95118293049477) (lf 1080969472745799744) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589961) (lf 9150566947541339553850) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 828752500516749320) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789796400) (lf 828755800930730020) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 12013756563) (lf 6862999526919656341528) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 8855446081551400173658) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174948497) (lf 1071933684510359564) (lf 16174948497) (lf 16174948497)) (node (lf 3260675) (lf 891817192172601406) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 8855247889082935050268) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 1103473178237517846) (lf 136902151184537) (lf 136902151184537)) (node (lf 120410684874907) (lf 7674638249566820237332) (lf 120410684874907) (lf 120410684874907)) (lf 3260741))) (node (node (node (lf 4630683653) (lf 918828887084204043) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 9150422829054728552500) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 1103503967784779846) (lf 15369609413) (lf 15369609413)) (node (lf 495453140528414790) (lf 7674701303260138422298) (lf 495453140528414790) (lf 495453140528414790))) (node (node (lf 647179) (lf 1035944469373550603) (lf 647179) (lf 647179)) (node (lf 11611234467) (lf 8412670166292385923136) (lf 11611234467) (lf 11611234467)) (node (lf 936861435992506508) (lf 101164197412872) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 765703202024013862) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190675) (lf 8855274908481676066840) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 9150666049822886068324) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369477) (lf 8191147079233580695564) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211535) (lf 111063023157322) (lf 3211535) (lf 3211535))) (node (node (lf 981886983952629915) (lf 9150503880653881835548) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 102816283967642) (lf 134701180551200) (lf 102816283967642) (lf 102816283967642)) (node (lf 8265136760400524181660) (lf 936830093333495828) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342673))) (node (node (node (lf 581639) (lf 1008905281637974068) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 8265096207105371308084) (lf 12148056227) (lf 12148056227)) (node (lf 1630403) (lf 630578716770140168) (lf 1630403) (lf 1630403)) (node (lf 66527500755045) (lf 855777391849848864) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 8855473088855513284672) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 828743704692031500) (lf 14027448519) (lf 14027448519)) (node (lf 2040055) (lf 792726998811541546) (lf 2040055) (lf 2040055))) (node (node (lf 7822122132367603810436) (lf 8265096191712208519192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 134699301928968) (lf 12148170899) (lf 12148170899)) (node (lf 14967005335) (lf 909804096448970764) (lf 14967005335) (lf 14967005335)) (node (lf 3195163) (lf 104460584681534) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 8486529180390187106332) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299262110) (lf 1103489671851704356) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 6493992586751244533782) (lf 1843297) (lf 1843297)) (lf 3244399)))) (node (node (node (node (lf 155655) (lf 1026904286984699928) (lf 155655) (lf 155655)) (node (lf 12819095703) (lf 9150449846254446313516) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1103492971191943216) (lf 5033746499) (lf 5033746499)) (node (lf 1876195) (lf 855766398478565398) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 1080966172666970123) (lf 1155085) (lf 1155085)) (node (lf 15503515811) (lf 7822284280641524072506) (lf 15503515811) (lf 15503515811)) (node (lf 12175202411205714526218) (lf 8781325793804024987656) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194343) (lf 104460584468512) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 8486204919017992585240) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 8412724220483030745172) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 7010456379322219577356) (lf 132505178595533) (lf 132505178595533)) (node (lf 7382745150) (lf 999900284157935664) (lf 7382745150) (lf 7382745150))) (node (node (lf 48929945329673) (lf 7822194192156302082076) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228177943) (lf 1103478675661520916) (lf 4228177943) (lf 4228177943)) (node (lf 1794139) (lf 6493992585651732906004) (lf 1794139) (lf 1794139)) (lf 3244331))) (node (node (node (lf 1597587) (lf 954848888546885643) (lf 1597587) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 8855464070661142249516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042021381) (lf 1103490773108179006) (lf 55531042021381) (lf 55531042021381)) (node (lf 134155788370116) (lf 765696604954247194) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 774704907479523460) (lf 954875276826345483) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101166211170440) (lf 9150593969139103825978) (lf 101166211170440) (lf 101166211170440)) (node (lf 43985633099844) (lf 8781397851398063046664) (lf 43985633099844) (lf 43985633099844)) (node (lf 141303419363505) (lf 7010555471708161441828) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 29139004465171) (lf 8043591147639215128600) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 9150612001129799385178) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 738667311682322444) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 999903583229689918) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 8486340029205837201436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1103486372377247766) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 936849887495585812) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 1026915279751708683) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 8265006135112823734324) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 1103512764146368586) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526567) (lf 8191291202118238208026) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 1008926169741606923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550758563) (lf 8265123235300205346880) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 855758702970912776) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 882806693175001126) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 8043645190834743672856) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174817457) (lf 1103464381204840456) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547396) (lf 909828289194442764) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326223) (lf 114361558171728) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 8486457122796149047324) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 134702925594656) (lf 4362592315) (lf 4362592315)) (node (lf 6510338127) (lf 6272586621870053474326) (lf 6510338127) (lf 6510338127)) (lf 3277145))) (node (node (node (lf 1630343) (lf 1035926877187244039) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 9150539922645040398388) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893165251) (lf 828739306377019400) (lf 13893165251) (lf 13893165251)) (node (lf 1621361844068098148) (lf 936845484885409824) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 5435957261) (lf 1080989262411497483) (lf 5435957261) (lf 5435957261)) (node (lf 96768634470564) (lf 8855392030659290234956) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966972619) (lf 7453151215494289850380) (lf 14966972619) (lf 14966972619)) (node (lf 991336) (lf 101166478983210) (lf 991336) (lf 991336))) (node (node (lf 7822230220957885309060) (lf 9150539907251877609496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 1103464381473275916) (lf 1482805) (lf 1482805)) (node (lf 16577716375) (lf 1071933684510818316) (lf 16577716375) (lf 16577716375)) (node (lf 3326235) (lf 936857580050448454) (lf 3326235) (lf 3326235))) (node (node (lf 990878240020267148) (lf 9150620974244193681436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356162593) (lf 1103503965503078436) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 828753600967917590) (lf 53332287299617) (lf 53332287299617)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 1080947482513244184) (lf 286739) (lf 286739)) (node (lf 35736342749213) (lf 8412670155297269645356) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161584323) (lf 134701986414640) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 936831191771381782) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 954868679756480523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508069) (lf 8855301948771138011194) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 101164196823048) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 114356189265952) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 7084324427007554584600) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 8486529211176512684116) (lf 12819226795) (lf 12819226795)) (node (lf 15101206733) (lf 8191048000041778364428) (lf 15101206733) (lf 15101206733)) (node (lf 17248952545) (lf 8781505959779352690736) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715094462613) (lf 8855211860285916020764) (lf 101715094462613) (lf 101715094462613)) (node (lf 4161060886) (lf 1103490770289606676) (lf 4161060886) (lf 4161060886)) (node (lf 51683154083866) (lf 738671708655091732) (lf 51683154083866) (lf 51683154083866)) (lf 3244337))) (node (node (node (lf 872488965) (lf 1026906483658555403) (lf 872488965) (lf 872488965)) (node (lf 87046201075363972785569808) (lf 9150666019036560490540) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11953940565911115702276) (lf 1103512763341062206) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892455) (lf 792718202718519322) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 1080976068271767559) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 32438613270563) (lf 8855473085556978401338) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724082885) (lf 7231889363602151653384) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753663541424) (lf 101166076461092) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 46732801155093) (lf 8855247886883911794712) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 8486529217773582450784) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 7231889365801174908940) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 936856486981271620) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 8043645193033766928412) (lf 120407060603027) (lf 120407060603027)) (node (lf 32438948806682) (lf 1103496267982045206) (lf 32438948806682) (lf 32438948806682)) (node (lf 14832853197) (lf 855765300040679444) (lf 14832853197) (lf 14832853197)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 1080958476085461003) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 9150449850652492824628) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1103512764549021776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 8781650062872800903194) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 1117012562409111563) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 9150566950839874437184) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1071931485487562760) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 101166210547750) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190661) (lf 8855301930079440338968) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 1103475376321282056) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 101164465848332) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277077) (lf 122058139566174) (lf 3277077) (lf 3277077))) (node (node (lf 144131132739452940) (lf 8412697168098940895260) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 516155) (lf 134704133701664) (lf 516155) (lf 516155)) (node (lf 15101321435) (lf 101165136347158) (lf 15101321435) (lf 15101321435)) (lf 3277151))) (node (node (node (lf 1188959098322862084) (lf 1080962875676033076) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148056197) (lf 9150566944242804670516) (lf 12148056197) (lf 12148056197)) (node (lf 13356277897) (lf 828743704423596040) (lf 13356277897) (lf 13356277897)) (node (lf 15235375275) (lf 104465953177632) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288604689) (lf 1080990363466727526) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 9150566957436944203852) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 666609717644263436) (lf 16040845519) (lf 16040845519)) (node (lf 140754200477940) (lf 855777393594843178) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10671562903) (lf 9150566928849641881624) (lf 10671562903) (lf 10671562903)) (node (lf 3557064724) (lf 1103475376589717516) (lf 3557064724) (lf 3557064724)) (node (lf 135254830104726) (lf 828744804740546580) (lf 135254830104726) (lf 135254830104726)) (node (lf 3277089) (lf 1071967769371279434) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 8043591158634331406380) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 134702523793446) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332220182560) (lf 7010528442413815775254) (lf 53332220182560) (lf 53332220182560)) (lf 774702707851493400)))) (node (node (node (node (lf 1106053) (lf 1116976278524854283) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 8412697176895033917484) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235342531) (lf 134703463465030) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 101165404782618) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 1008911876090232843) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416508041) (lf 8412670162993851039802) (lf 12416508041) (lf 12416508041)) (node (lf 14698537163) (lf 74773770272776) (lf 14698537163) (lf 14698537163)) (node (lf 62129856913457) (lf 122052770775072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 8412490000317058220056) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 9150621005030519259220) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 855760899175350284) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162371) (lf 8191291214212866113584) (lf 3162371) (lf 3162371))) (node (node (lf 101165338640532) (lf 8043591149838238384156) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622837) (lf 134700107366420) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 6494019607249497178132) (lf 121510733373595) (lf 121510733373595)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 1116978477548142603) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 8264979113515059462196) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 134703328591940) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 101165405241370) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647185) (lf 981901273039798283) (lf 647185) (lf 647185)) (node (lf 10994520702000933650442) (lf 8855355995265201438784) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301381) (lf 855785093397463048) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 936838888352776228) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 8043618169236979400728) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 9150621011627589025888) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728659) (lf 828759097855049740) (lf 1728659) (lf 1728659)) (node (lf 3260685) (lf 999907981276201030) (lf 3260685) (lf 3260685))) (node (node (lf 120409073901723) (lf 8855301932278463594524) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 1103475377529241626) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 7674755343157132083220) (lf 15101304989) (lf 15101304989)) (lf 3211601))) (node (node (node (lf 1105927) (lf 864790093561856052) (lf 1105927) (lf 1105927)) (node (lf 10773132750418740527108) (lf 8412634130898297126964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468229558381068294) (lf 134705073422430) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1071983720075411622) (lf 855775192826560544) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433759) (lf 1035951066443415563) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 9150593972437638709312) (lf 26391299309580) (lf 26391299309580)) (node (lf 6375989319) (lf 6051198665889813790732) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 936839987864404006) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 8412634115505134338072) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 1103489669972656136) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 8191210129628363997196) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227927) (lf 909831584239665214) (lf 3227927) (lf 3227927))) (node (node (lf 17594132365324) (lf 8412724189696705167388) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691405471) (lf 1103473179177041956) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 999881586956828694) (lf 15101321375) (lf 15101321375)) (lf 3228009))) (node (node (node (lf 10268844169) (lf 1116991671687872523) (lf 10268844169) (lf 10268844169)) (node (lf 125906229502117) (lf 9150593965840568942644) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362498449544) (lf 666607518621007880) (lf 114362498449544) (lf 114362498449544)) (node (lf 15168258218) (lf 12348751904) (lf 15168258218) (lf 15168258218))) (node (node (lf 11879456909) (lf 1117024658043895920) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 8486529206778466173004) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 6272568601973985820684) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105589) (lf 891806190613872682) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768341) (lf 9150593950447406153752) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 1103490769752735756) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 828747003763834900) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 8781650092559614853200) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 8855247897879028072492) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 1103486373719425066) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095056) (lf 792716003695263766) (lf 123709958095056) (lf 123709958095056)) (lf 864774695634010119))))) (node (node (node (node (node (lf 155653) (lf 981868287690473483) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 8412580083304722071596) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 1103486374122078256) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 101165136936982) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 1026922976333217803) (lf 221195) (lf 221195)) (node (lf 6912598055) (lf 9150620987438333214772) (lf 6912598055) (lf 6912598055)) (node (lf 1663051) (lf 7674521149379438624776) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 936853181466918944) (lf 7449927759) (lf 7449927759))) (node (node (lf 936845489248239752) (lf 7822122132363240767512) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7449468967) (lf 9150666036628746534988) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078755344) (lf 6272586616372495335436) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 901214) (lf 882806693846089776) (lf 901214) (lf 901214))) (node (node (lf 48929945346057) (lf 9150620972045170425880) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296204436) (lf 134700106776596) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1549304248486494232) (lf 81369766297620) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3326247))) (node (node (node (lf 1335431) (lf 864776894657298443) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 8855446056262632734764) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412128323) (lf 16443179112) (lf 46734412128323) (lf 46734412128323)) (node (lf 55531914428452) (lf 7231889373497756303386) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112710479093893) (lf 1080969471201902603) (lf 112710479093893) (lf 112710479093893)) (node (lf 828759099600830600) (lf 8412724206189379584058) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 738665112659066888) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129789599792) (lf 765702102512386084) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14161240211) (lf 7084360455804573614104) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 9150593986731289870426) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 828752500785184780) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 909831590682116158) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 9150395794262824747036) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 1103475377260806166) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253867210) (lf 792714904183635988) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 954857688062918700) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 7527136372163099492404) (lf 15235063971) (lf 15235063971)) (node (lf 13758931077) (lf 134703462809670) (lf 13758931077) (lf 13758931077)) (node (lf 495453140528414758) (lf 7674755346455666966554) (lf 495453140528414758) (lf 495453140528414758))) (node (node (lf 385055) (lf 1080980466318344203) (lf 385055) (lf 385055)) (node (lf 12550774955) (lf 8486457142587358347328) (lf 12550774955) (lf 12550774955)) (node (lf 990906280989769868) (lf 1071957875511640072) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007267) (lf 828759099599880230) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235091) (lf 9150422813661565763608) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607917) (lf 9150666050922397696102) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972369429) (lf 792710507210866700) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244303) (lf 999910180299456586) (lf 3244303) (lf 3244303))) (node (node (lf 981886983818403986) (lf 8043735265026314502172) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 134701314785312) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8781587009179482718228) (lf 1826911) (lf 1826911)) (lf 3178841))) (node (node (node (lf 1122439) (lf 1008905279020367883) (lf 1122439) (lf 1122439)) (node (lf 15369281699) (lf 8412670159695316156468) (lf 15369281699) (lf 15369281699)) (node (lf 15503777987) (lf 6051162634893771505672) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 93464394285088) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957193) (lf 1117015860944044043) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 9150620994035402981440) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 7010429357724455305228) (lf 14966989007) (lf 14966989007)) (node (lf 2023655) (lf 792726999885283370) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309074) (lf 8412670144302153367576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550824099) (lf 134699302060040) (lf 12550824099) (lf 12550824099)) (node (lf 14161600663) (lf 909804097522712588) (lf 14161600663) (lf 14161600663)) (node (lf 3244315) (lf 1071961172301512766) (lf 3244315) (lf 3244315))) (node (node (lf 86321998758028) (lf 8855464061865049227292) (lf 86321998758028) (lf 86321998758028)) (node (lf 105565935485086) (lf 1103490771363348516) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690018385) (lf 828752501456273430) (lf 53332690018385) (lf 53332690018385)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 1026904284635267083) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 9150503889449974857772) (lf 14966579351) (lf 14966579351)) (node (lf 5570650179) (lf 1103496269726875696) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 8781505945485701529622) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 1116994970222805003) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503581351) (lf 8265006138411358617658) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500754599946) (lf 693629111553441800) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 1071961172301299744) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 8855139800492854706200) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 8486511196778003169364) (lf 12819243183) (lf 12819243183)) (node (lf 15101206735) (lf 7231817308207136849932) (lf 15101206735) (lf 15101206735)) (node (lf 17249018097) (lf 101166881767472) (lf 17249018097) (lf 17249018097))) (node (node (lf 48930482233353) (lf 8043555121041219354652) (lf 48930482233353) (lf 48930482233353)) (node (lf 4161159206) (lf 134702523645972) (lf 4161159206) (lf 4161159206)) (node (lf 52232909840411) (lf 828752501322055700) (lf 52232909840411) (lf 52232909840411)) (lf 3309867))) (node (node (node (lf 1597603) (lf 981870486713761803) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919820312) (lf 9150611975841031946284) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 11953868503918561476612) (lf 134702925807678) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 134155788370084) (lf 8191120065332397817882) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 918820095555379332) (lf 981896874993221643) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166882275464) (lf 8486529196882861523002) (lf 101166882275464) (lf 101166882275464)) (node (lf 43985633099788) (lf 6494019600652427411464) (lf 43985633099788) (lf 43985633099788)) (node (lf 132507191877809) (lf 792723700276658212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122323) (lf 8264952076524132401176) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494649641645491191824) (lf 8855473103149164445786) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704933395) (lf 828753600296828940) (lf 5704933395) (lf 5704933395)) (node (lf 3227913) (lf 104465953521726) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 8855274910680699322396) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088820293674) (lf 1103489670912180246) (lf 34088820293674) (lf 34088820293674)) (node (lf 999919527894007962) (lf 101165002588180) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 1035922481355735084) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 8412580087702768582708) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 134704133767248) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 936833391868379162) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 1026940568519524363) (lf 1187975) (lf 1187975)) (node (lf 837765199746654370) (lf 8412697187890150195264) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465227) (lf 8781505937789120135176) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 891813892429758502) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657349) (lf 8265006119719660945432) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686353) (lf 134699301470216) (lf 16174686353) (lf 16174686353)) (node (lf 48384216547348) (lf 936849886958714892) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178773) (lf 1071971072872398928) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 8855392004271011168284) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592303) (lf 134703328296992) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 7010456384819777716246) (lf 6510338079) (lf 6510338079)) (lf 3342681))) (node (node (node (lf 1122313) (lf 1035926879402246196) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 8412697181293080428596) (lf 12148121765) (lf 12148121765)) (node (lf 15503777987) (lf 7453115184498247565320) (lf 15503777987) (lf 15503777987)) (node (lf 16040878283) (lf 96762929217568) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214731785) (lf 1117018059967332359) (lf 2214731785) (lf 2214731785)) (node (lf 96768634470540) (lf 9150539935839179931724) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 7674512144379207122956) (lf 16040714443) (lf 16040714443)) (node (lf 991320) (lf 999900283755282474) (lf 991320) (lf 991320))) (node (node (lf 1237015) (lf 8265123213309972791320) (lf 1237015) (lf 1237015)) (node (lf 3557179428) (lf 1103466580496564236) (lf 3557179428) (lf 3557179428)) (node (lf 16577519767) (lf 999876090070286348) (lf 16577519767) (lf 16577519767)) (node (lf 3178785) (lf 1071965570348023878) (lf 3178785) (lf 3178785))) (node (node (lf 120956816359564) (lf 9150666010240467468316) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362584112) (lf 134701181108260) (lf 4362584112) (lf 4362584112)) (node (lf 53332622901328) (lf 7010510428015306260502) (lf 53332622901328) (lf 53332622901328)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 1080947480969019403) (lf 548883) (lf 548883)) (node (lf 53328528793625) (lf 8855392013067104190508) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235326147) (lf 1103512762401538096) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 82470352125974) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136398098442) (lf 981890277923356683) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11208532105) (lf 9150449853951027707962) (lf 11208532105) (lf 11208532105)) (node (lf 13758980291) (lf 855758700152094728) (lf 13758980291) (lf 13758980291)) (node (lf 1080995317645164718) (lf 1071971067906097184) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 7822194189957278826520) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 8855464092651374805076) (lf 16040452267) (lf 16040452267)) (node (lf 16174948557) (lf 693631315408535564) (lf 16174948557) (lf 16174948557)) (node (lf 17248952513) (lf 891809489148756016) (lf 17248952513) (lf 17248952513))) (node (node (lf 101715094462601) (lf 9150359765465805717532) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 1103492969312894996) (lf 12953526453) (lf 12953526453)) (node (lf 51683154018330) (lf 828753600833699860) (lf 51683154018330) (lf 51683154018330)) (lf 3260721))) (node (node (node (lf 1409359877) (lf 1035913683047514123) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 7084387492795500675124) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 1103496271069052996) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616163) (lf 8191147086930162090010) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 139275) (lf 1080976068271767563) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 9150620990736868098106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 765686709349597192) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507124760752) (lf 855774096133701668) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 29139004465157) (lf 9150395792063801491480) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030849709) (lf 8855464099248444571744) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 7453250294686092181516) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 999906881764573252) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 8265006121918684200988) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 134700241453078) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 8781505944386189901844) (lf 14832853149) (lf 14832853149)) (lf 3195211))) (node (node (node (lf 11074183301) (lf 1116987274648551468) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 7822338320538517733428) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 134705073340504) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 101166075904032) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 1026943867054456843) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 8412724209487914467392) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 5534689831825006821388) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 999900283486847014) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235077) (lf 9150449835259330035736) (lf 117108257235077) (lf 117108257235077)) (node (lf 434227) (lf 1103478674856214536) (lf 434227) (lf 434227)) (node (lf 121510330671253) (lf 7453340366678639755276) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326229) (lf 1071978769453793374) (lf 3326229) (lf 3326229))) (node (node (lf 17594132414484) (lf 8486484144393913319452) (lf 17594132414484) (lf 17594132414484)) (node (lf 516143) (lf 16442392608) (lf 516143) (lf 516143)) (node (lf 123710025195727) (lf 855766396733489174) (lf 123710025195727) (lf 123710025195727)) (lf 3318163))) (node (node (node (lf 1188963496369373188) (lf 1080962874132037643) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15369412773) (lf 8412724202890844700724) (lf 15369412773) (lf 15369412773)) (node (lf 14027382921) (lf 7010429355525432049672) (lf 14027382921) (lf 14027382921)) (node (lf 15973761226) (lf 107764488110112) (lf 15973761226) (lf 15973761226))) (node (node (lf 5436088337) (lf 1080990361923141643) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 8412724216084984234060) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 8781316788803793485836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058410315284664) (lf 8191210146121038413866) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671546515) (lf 8412724187497681911832) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740197) (lf 1103478675124649996) (lf 101716973740197) (lf 101716973740197)) (node (lf 135254024700054) (lf 7674521155976508391444) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326241) (lf 114356189331536) (lf 3326241) (lf 3326241))) (node (node (lf 4228128799) (lf 8264952087519248678956) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 1103486373450989606) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212113) (lf 765694405930991638) (lf 123710025212113) (lf 123710025212113)) (lf 774702701744422923)))) (node (node (node (node (lf 1204357) (lf 774704900767711243) (lf 1204357) (lf 1204357)) (node (lf 35736342732817) (lf 8855419034664868462636) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161633475) (lf 134703731900490) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264549) (lf 855768595756744730) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 95118293082253) (lf 1026926274868150283) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589989) (lf 8486457139288823463994) (lf 12416589989) (lf 12416589989)) (node (lf 14698504387) (lf 1071931485487104008) (lf 14698504387) (lf 14698504387)) (node (lf 62129856716849) (lf 130849266532384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 8486276976612030644248) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 9150666041026793046100) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 882782497342226444) (lf 132505178579089) (lf 132505178579089)) (node (lf 3187075) (lf 96764003287088) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 8264952078723155656732) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614280857) (lf 1103512760522489876) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245066955) (lf 828755799856988180) (lf 122610245066955) (lf 122610245066955)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 810742494416699403) (lf 2483134469) (lf 2483134469)) (node (lf 3422904355) (lf 8412553066105004310580) (lf 3422904355) (lf 3422904355)) (node (lf 125907840311491) (lf 1103512763743715396) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 999900282681540634) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 90119) (lf 1008922871206674439) (lf 90119) (lf 90119)) (node (lf 102816082665643) (lf 9150503900445091135552) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 936849886690279432) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 999889283538681892) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 8264979098121896673304) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460909) (lf 9150666047623862812768) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 7010555458514021908492) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 108864000032838) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 9150449837458353291292) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454634) (lf 1103486372645683226) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832804045) (lf 909808494495481876) (lf 14832804045) (lf 14832804045)) (lf 3244369))) (node (node (node (lf 73735) (lf 864790088797028363) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 8855355988668131672116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468229558850871302) (lf 134706147213416) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1108012517094375590) (lf 936839987327189024) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695903) (lf 1080987063388209159) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 8486529200181396406336) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449731143) (lf 6124985642184786214924) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 1071947978161979430) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 8486421091800106762264) (lf 117110136348821) (lf 117110136348821)) (node (lf 483379) (lf 1103490769484300296) (lf 483379) (lf 483379)) (node (lf 9003002017000365523092) (lf 882782498684698636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277079) (lf 936853182003937342) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 8486511165991677591580) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299262110) (lf 1103478676735262756) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070927) (lf 82470351667222) (lf 14967070927) (lf 14967070927)) (lf 3309929))) (node (node (node (lf 10268844169) (lf 864793387331960843) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565637) (lf 8486529193584326639668) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362498449544) (lf 675614713043927048) (lf 114362498449544) (lf 114362498449544)) (node (lf 130857051963562) (lf 122058139484192) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14026940557) (lf 1117024657037197323) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 8855464088253328293964) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 6493929530858903093260) (lf 62128917192721) (lf 62128917192721)) (node (lf 2105565) (lf 909820589123387434) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 8486529178191163850776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319140) (lf 1103492968776024076) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287332377) (lf 7674539170375017906196) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 122052770775128) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 9150395803058917769260) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119024) (lf 1103489672254357546) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668572) (lf 792716004769005590) (lf 140752589668572) (lf 140752589668572)) (lf 864774700399067160))))) (node (node (node (node (node (lf 286725) (lf 1008889888475185176) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 8486367059599694495788) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1103489672657010736) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1071957876451164182) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 1035930175722176523) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 9150666023434607001652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50032947060803) (lf 675614716802023432) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927727) (lf 104459510726688) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 8264843990133075312664) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8412697198885266473044) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 6493947545257412608012) (lf 14027448525) (lf 14027448525)) (node (lf 901182) (lf 891813893100847152) (lf 901182) (lf 901182))) (node (node (lf 18143619751945) (lf 9150666008041444212760) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228276263) (lf 1103472078591655956) (lf 4228276263) (lf 4228276263)) (node (lf 1549304248956297240) (lf 81370840039444) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3162411))) (node (node (node (lf 1597575) (lf 918820090991050763) (lf 1597575) (lf 1597575)) (node (lf 53330676293649) (lf 9150593961442522431532) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042021443) (lf 134706147819630) (lf 55531042021443) (lf 55531042021443)) (node (lf 57181383196708) (lf 7453250302382673575962) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 112711552835717) (lf 1116998269764829248) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882275492) (lf 8486511182484352008250) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 828753600028393480) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129386946608) (lf 765702103586127908) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 7748434236364146507923) (lf 7527082313574408159256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446929) (lf 8486529214475047567450) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609906966672) (lf 7010501415318493364236) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3350935) (lf 936853188446388286) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 7084387479601361141788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998273120764056) (lf 1103478675795738646) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 999920078253867162) (lf 855785094202769428) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 981879282806915083) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 7822284277342989189172) (lf 11476983971) (lf 11476983971)) (node (lf 15369674949) (lf 134703731114058) (lf 15369674949) (lf 15369674949)) (node (lf 495452590436827174) (lf 909811793030365210) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 647199) (lf 1117009264881107028) (lf 647199) (lf 647199)) (node (lf 11745452195) (lf 8855392024062220468288) (lf 11745452195) (lf 11745452195)) (node (lf 990904631520952460) (lf 7305766411889671651336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 792724799788285990) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 7527136356769936703512) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833297) (lf 1103458883646619656) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 855785093665898508) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260687) (lf 111063023288394) (lf 3260687) (lf 3260687))) (node (node (lf 981886983952621714) (lf 8265096193911231774748) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592315) (lf 134701985955872) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034767) (lf 1071938082557329428) (lf 53332690034767) (lf 53332690034767)) (lf 3211609))) (node (node (node (lf 1237127) (lf 1026919680147488820) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 8486457135990288580660) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695943) (lf 6272523563778688778248) (lf 1695943) (lf 1695943)) (node (lf 66528037642341) (lf 93465468026912) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731789) (lf 1035953267681312868) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 9150666030031676768320) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 7231790286609372577804) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 891813892698193962) (lf 2039929) (lf 2039929))) (node (node (lf 7822230218758660702340) (lf 8486457120597125791768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 1103512759717183496) (lf 12550824083) (lf 12550824083)) (node (lf 16577716423) (lf 936825694213242892) (lf 16577716423) (lf 16577716423)) (node (lf 3277083) (lf 1071964470836396100) (lf 3277083) (lf 3277083))) (node (node (lf 120956816408724) (lf 9150611967044938924060) (lf 120956816408724) (lf 120956816408724)) (node (lf 105015844126878) (lf 1103492970386636836) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018337) (lf 738672808166719510) (lf 53332690018337) (lf 53332690018337)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 1035911486239457304) (lf 286731) (lf 286731)) (node (lf 14966841503) (lf 8043735273822407524396) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 134701986283568) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 891795195497594902) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 918839882200645643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035923583015338118) (lf 8412580091001303466042) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455107) (lf 747672307484590088) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175194287) (lf 111056580591648) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 9150287705672744402968) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 8855446078252865290324) (lf 16040468655) (lf 16040468655)) (node (lf 16174948559) (lf 7674539165976971395084) (lf 16174948559) (lf 16174948559)) (node (lf 17249018081) (lf 7453340386469849055280) (lf 17249018081) (lf 17249018081))) (node (node (lf 396330512580509704) (lf 8264916049926136627228) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 4161159190) (lf 1103486372243030036) (lf 4161159190) (lf 4161159190)) (node (lf 50033349713947) (lf 7010501419716539875348) (lf 50033349713947) (lf 50033349713947)) (lf 3178801))) (node (node (node (lf 873787397950718084) (lf 1008892084880637963) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046201075363972919820304) (lf 8855473077860397006892) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953940561512599404548) (lf 1103503967247908926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099004218327990436) (lf 828759098794573850) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 918828891648401540) (lf 1008918473160097803) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882259080) (lf 8855464078357723643962) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336164282380) (lf 828755799051681800) (lf 42336164282380) (lf 42336164282380)) (node (lf 141303419117745) (lf 792723701350400036) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 29139004497941) (lf 8412526029114077249560) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 9150621008329054142554) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1745107) (lf 7453232280287582666764) (lf 1745107) (lf 1745107)) (node (lf 3260681) (lf 1071961177267748926) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 9150422815860589019164) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820293658) (lf 1103490770423824406) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101305051) (lf 7674701299961603538964) (lf 15101305051) (lf 15101305051)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 1035922479140667403) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 8486367063997741006900) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 1103503968455868496) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941383) (lf 8781587012478017601562) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 1035947767908483083) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 8486484164185122619456) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8781541966586139164680) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 909828290939273254) (lf 2023603) (lf 2023603))) (node (node (lf 99516339658901) (lf 8412580072309605793816) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607889) (lf 1103472077786349576) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734747664404) (lf 101164465717260) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195157) (lf 12348883032) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 134703462531104) (lf 532543) (lf 532543)) (node (lf 6376087631) (lf 747680004065984534) (lf 6376087631) (lf 6376087631)) (lf 3162463))) (node (node (node (lf 9739988966106397196292) (lf 1035926877187244043) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 8486484157588052852788) (lf 11611185285) (lf 11611185285)) (node (lf 15503843527) (lf 5534689829625983565832) (lf 15503843527) (lf 15503843527)) (node (lf 16040878251) (lf 96764002959392) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288473609) (lf 1117018060974129252) (lf 3288473609) (lf 3288473609)) (node (lf 95119165653132) (lf 8265123241897275113548) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 666609716570521612) (lf 14966972615) (lf 14966972615)) (node (lf 8121024600) (lf 101166479114282) (lf 8121024600) (lf 8121024600))) (node (node (lf 10256524826167014998022) (lf 8412697165899917639704) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557179412) (lf 134699569905676) (lf 3557179412) (lf 3557179412)) (node (lf 135254830104774) (lf 8781650055176219508748) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211553) (lf 936859779073704010) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 7527082324569524437036) (lf 1302559) (lf 1302559)) (node (lf 4362584096) (lf 1103512761596231716) (lf 4362584096) (lf 4362584096)) (node (lf 53332622901280) (lf 747680007421476886) (lf 53332622901280) (lf 53332622901280)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 1116976278524854279) (lf 548899) (lf 548899)) (node (lf 53330676293663) (lf 9150539918246993887276) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 134702926594110) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1071939182068957206) (lf 1859779) (lf 1859779))) (node (node (lf 86321394720901) (lf 1008911876090232839) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416589991) (lf 9150503897146556252218) (lf 12416589991) (lf 12416589991)) (node (lf 14698520779) (lf 936823494652723208) (lf 14698520779) (lf 14698520779)) (node (lf 1974385) (lf 6980042784) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 8043555118842196099096) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 9150611997831264501844) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 8781343810401557757964) (lf 14027432081) (lf 14027432081)) (node (lf 17248821441) (lf 909823887658270768) (lf 17248821441) (lf 17248821441))) (node (node (lf 828746454143238280) (lf 7084360458003596869660) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 1103496267847827476) (lf 106115288703129) (lf 106115288703129)) (node (lf 50033282596890) (lf 7010510426915794632724) (lf 50033282596890) (lf 50033282596890)) (lf 3309873))) (node (node (node (lf 2483101701) (lf 1080949679992307723) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 7527109350565335220276) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 134703328460868) (lf 14295802051) (lf 14295802051)) (node (lf 57731273482279) (lf 855785094605422618) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 253969) (lf 1117004866834595916) (lf 253969) (lf 253969)) (node (lf 10994466657705893576714) (lf 9150666026733141884986) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082829) (lf 765686710423339016) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011731607728) (lf 891802892078989348) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 46732801187861) (lf 7084387477402337886232) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 9150612004428334268512) (lf 12953460911) (lf 12953460911)) (node (lf 1794259) (lf 765688908372852748) (lf 1794259) (lf 1794259)) (node (lf 3195149) (lf 107764488405060) (lf 3195149) (lf 3195149))) (node (node (lf 102815008776339) (lf 8412580074508629049372) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 134700241584150) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 7674728321559367811092) (lf 15101305045) (lf 15101305045)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 1116987273641295883) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 8043699249423435006004) (lf 55528894275619) (lf 55528894275619)) (node (lf 1468216364241534982) (lf 16442523736) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1108016365720846534) (lf 90166933094432) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433735) (lf 1035951066443415559) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 8486511185782886891584) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 5682263784414951669772) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 101166210678822) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117110136316053) (lf 7822338305145354944536) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 134702523547656) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653364932) (lf 7674701295563557027852) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162391) (lf 130854232637544) (lf 3162391) (lf 3162391))) (node (node (lf 17594132414476) (lf 8855419025868775440412) (lf 17594132414476) (lf 17594132414476)) (node (lf 516127) (lf 134705073340448) (lf 516127) (lf 516127)) (node (lf 123710025195679) (lf 936831191234117654) (lf 123710025195679) (lf 123710025195679)) (lf 3342687))) (node (node (node (lf 1188963496839159814) (lf 1116991671687872519) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15369281669) (lf 8486511179185817124916) (lf 15369281669) (lf 15369281669)) (node (lf 14027366537) (lf 7674512142180183867400) (lf 14027366537) (lf 14027366537)) (node (lf 15973761194) (lf 108863999754272) (lf 15973761194) (lf 15973761194))) (node (node (lf 5436219409) (lf 1117019160485757030) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 8855446073854818779212) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 675616912067182604) (lf 1712209) (lf 1712209)) (node (lf 136905708437688) (lf 855777394668585002) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 711652314142883974) (lf 8486511163792654336024) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973740181) (lf 134702523580428) (lf 101716973740181) (lf 101716973740181)) (node (lf 135254830006422) (lf 675621313871790100) (lf 135254830006422) (lf 135254830006422)) (node (lf 3178789) (lf 1071971067906162768) (lf 3178789) (lf 3178789))) (node (node (lf 6375612447) (lf 8412526040109193527340) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744817) (lf 134701315194918) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 765694407004733462) (lf 141302345490641) (lf 141302345490641)) (lf 810731504870522904)))) (node (node (node (node (lf 1335429) (lf 810733703893778460) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 9150566939844758159404) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 134704134553680) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 882790193923620890) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479126669) (lf 1035933476472012864) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879620745) (lf 9150539925943575281722) (lf 11879620745) (lf 11879620745)) (node (lf 981897982156300482) (lf 6272631650169745866760) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129454063665) (lf 828753601907441700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 8855211858086892765208) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 8412724223781565628506) (lf 35737416622125) (lf 35737416622125)) (node (lf 16175079633) (lf 909804095509102604) (lf 16175079633) (lf 16175079633)) (node (lf 3195139) (lf 1071953475720118320) (lf 3195139) (lf 3195139))) (node (node (lf 101165338640520) (lf 8412526031313100505116) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526425) (lf 134700240994326) (lf 12953526425) (lf 12953526425)) (node (lf 122610245066907) (lf 7674611227969055965204) (lf 122610245066907) (lf 122610245066907)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 837764092583575563) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 8486340042399976734772) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1103492972668338246) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 101165405372442) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253963) (lf 1008922871206674443) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 8043735284817523802176) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 101164197281800) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 1071946878650351652) (lf 679987) (lf 679987))) (node (node (lf 83418980840616371656237060) (lf 8412553050711841521688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879686289) (lf 8855473108646722584676) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 7453277316283856453644) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 1071965575314260038) (lf 3326221) (lf 3326221))) (node (node (lf 837756402579759250) (lf 8412634117704157593628) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104466155454618) (lf 1103492969715548186) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832803997) (lf 936830092259754004) (lf 14832803997) (lf 14832803997)) (lf 3260753))) (node (node (node (lf 188423) (lf 954862086109429812) (lf 188423) (lf 188423)) (node (lf 10773348927598900822020) (lf 9150503893848021368884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736546106338197510) (lf 5460866824533992112136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720617126) (lf 91265370996768) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695919) (lf 1080987064931844192) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 8855464081656258527296) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449862223) (lf 6272559594774731063308) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 828759099868315690) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 9150503878454858579992) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1103492968507588616) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269653250196) (lf 7453376395475658784780) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326231) (lf 8191291221909447508030) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230805) (lf 8855446047466539712540) (lf 121506572230805) (lf 121506572230805)) (node (lf 105565935583406) (lf 134702523777060) (lf 105565935583406) (lf 105565935583406)) (node (lf 14967070879) (lf 1071939182068498454) (lf 14967070879) (lf 14967070879)) (lf 3342697))) (node (node (node (lf 1187977) (lf 918836583665713163) (lf 1187977) (lf 1187977)) (node (lf 125906229436549) (lf 8855464075059188760628) (lf 125906229436549) (lf 125906229436549)) (node (lf 13289160840) (lf 6272568599774962565128) (lf 13289160840) (lf 13289160840)) (node (lf 1957999) (lf 12348882976) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 6346382606463792283672) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 9150611993433217990732) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 828744804203675660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007261) (lf 936842186887659562) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346069) (lf 8855464059666025971736) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296319124) (lf 134699570364428) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426865689) (lf 101165002129428) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227943) (lf 130849266532440) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 7084387488397454164012) (lf 4228112407) (lf 4228112407)) (node (lf 140750441922744) (lf 134701583630378) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942032) (lf 855785094336987158) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 864774695634010123))))))
set_option maxRecDepth 524288 in
private def p41543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4e0348f92851f01a414745598dba15620bbc06702ed18c636d86308c5f1b6c317455f8dba157a2adc6dd0ab5155e36e85568abb1b742ae437f8dbe0dfa1c2c6df07090df636f837c8def1b6437b46f58db21bd288dc19321153f0e36f8fc29f0b01a47c25119863641a23c3c787056d445e0c6822a80df421c0375115810a042c0e581a680ef17ac03b51138c2e00ba888c7130d7140e617c80f307d60ca23c4d0390f11443e2f0910d8a6e16aa885c6fd07f91ede3cd87b6a21310d4883c51509811d863f68760a20b020c07482d7007a023a881c02b08a5440610490eca1ff045c01750fd805a114a87dc1730ae943e62348574a0bb417415d500d8d3e140a065c0cb0d3a40322c7c58f0d810a1e03082868e8f1d1c06550f78f7213fa87ac4730add43ce2528afaa1e3040c877c4e301c143b608190eb89ca0382823d0470125269e1e789a6a1d313c407050e7866e0382872c33901c1438e07f80e08ea71f943a950e18d3a140286fc3eb0451437628f86b8a1b71e9c39450d981fa02c286bc0fd01554356205848ca1a7040c86750d18f521ed63f787b4a19f0c24070474180ba032c3a087ed0e5201cc0039014a19b0d1c07050cb8392432602980aca18f040c86247ab861a0f9a3a2c0cb0e821d143f687eb0e521eac038800908ad4316034830b01c101de03b90c3a0b208c2860c051016542fe28b80e0a17b00cc04950bb81de1354390503d899a017481e50b981961d043f687b90a0142de07d86b8a16b1474070474b8e96032a852c05d214942ce02980aaa16301740c0816ea15f17a47d250ad8e5a1ef2390c05d0e4142ae38e845ca1531d0406549ff87a627fa806d00d065d429e1a58400a14b032c3a087ed0e5201ca80ad015050d1d5e02e875700ed426e02e909aa1471cb43c947578e521fb43ab816ea14303b484fc05d00ed42762898602a13700dc037509980ba40c284bc05d007201c284ac3eb065d424e2f48502a12311a432e502581964094118508f8eb61d92814c019019640a438f478d8faa1e323d0c7eb0f41423612082eca117045483047b18f361ec2823d04701951d0e3a180ca9f4b032c2818fa50e81422618786b0a10f4164114508580ba0394047807121071cb439c42b587560ad2840c087056941fe1e583eca0fb1d6c3b8507b8f861e6c39f473d8f1a1f5439e504d81f60b9c826507983260ffa83bc52b0afe15323a4c749019541d60bd836e9f930d5c1b747878f0e3f2419443b386ae0eca839c3cf07d941c610383e6a0df198c375506d86ba0f4c1d7474f8e9e1fbc395506b86ae0eba834c4e701c1419e18e82aca0cb13cc2f0472781f21c9a831c0cf20114186033820b02ed417e15b905d819640a43c4505b8fda1e1a3bfc7eb0efd41663b8872d8fd61cb282bc181045141561ab836ca0a703741f3505187ce083c2bc504f8f1240e419547378fde1cda807d00f0655413602880aaa07f021c030823b207e0adc3be904b8fde1e22824c061207d411e3a087ed0e691e0e07e84bd0ef7014c0574727808e02aa392cb19130615fc5a2471d8f62032c393874a88b31dec3c1871d0e4a1ca43d78458a08b1d14065472181961d043a2871d0e421ca43d5845988b201ca821c7eb0f5541063c187d50f5d40fe11d8286a07b102c22f503b811e0ca439b90398fde1e4281bc4e101c11d6e3f5875a8f2f1c943cb44598012116281ac7ed0ead40ce02f803701da0604818c06f2017032c80587288ecf1f943b3502f862e0f9a80fd01f0ef540b63f6877a8ec71fbc3b147a78fda1e9a815c0cb0ec640a63f78742a04f1db41155025a0161db2811c0cb0e8a1c843ad816ea0431d5c80fc7ed0e5140763b7901b8fde1d3a80cc4750add405e3928782a02b1e0c06587250e91404e08e81c6a0230ca4807c0cb201b1e3c805c7ed0e81402602780aa87c3033c06883e687bf0f8406d83dea00f1b7422085bd0aad401636e86f4a007092412586d6a0030d242014fff81020ab27fec6bf0b253fee0d281d49ff3148c0704ff7863a0fb2379c6d90e1a1bca7facfbf005d3fce29585929fe308941f74fef8dba14bc2df81510ab13fb611083ee9fd711b42104fe9810212027f3c183071d3f9638886d907421bd27f1c6d90de50cee1a7833b01c13f862e0809f03d13f7e3628f989fbb0c4c1664fdb8b66125c260462b8db618aa7ecc3cf07193f5e121824107853f562b48561024d3f4e1bc811902c115de20b85769fa31b7c1ca837c9f9f04540b04afb95f62c0658086610cce2c0a580cb050cc62c0257dcaff15fa199457d46f98e1e1be27e6c32b1f971dec7e4c7ed0f1d3f1e06780d30bc13f163d6875d8fca1d727e1c35f06f93f0606c802e9f7f090c12286d69f7b1b8c3794fbb8d621ae41878fb989e603827dbc5b909893ed636586d10ae53ece38886f89f631b8437b4faf8b9217c23e7c7ed0f9d3eb608a81629f5716e42644fa98db21be27d3c7a71f4b1fb43dc4fa3861e1a522bbc4e9093d15c62bb86cd0ae117de2fb85f50e013e8623885709f3b10447ce4f9f89ca17827cec4b304ff138424f426b84fe09ac0174f9b8b021bb27ccc5c10e013e5e12382cc9f2b16e43804f938ca63e127c8c11b024a079a7c7c50d0a4203827c6c12503813e2e2998535005d3e261ae8f87878e0eb27c2c24706220a3a7c1c32505b1) (q (ReplayFast.packedGroup 6 0x1af4312526d81fa02ba923c35506d9488e9119247118648f49119247118649a44678085011216dc91688daa4d717242f752698b6214c42ac52678112020c932c429095d498e298855ca4c30f2c1d8525f8106021c90a525d889a157292dc71506961aca458c8b1240a23d292cc44724af14bc2ad52478dda491c2bf8810a4ab111c2af525384ea0e12928c57f0dd9493e3898700a49b02040d0524b8e26147c30152498b8a1c12923d223010206840cc839f073205b4450886f248b0d541e7838ea47b14bc2ac523388864692911d233119e04a40428089010647e42cb81d911861afc9118834a46714dc91988db025248f2921c2c5078548f62d780850106076441a923b110e48f40da87090b8a169a920c6670dd548fe3058674a47b0f142d781b5077e1b243808717079e228291dc08520d948e638b83fea46f16cc24b85a4a46748cc46192358af61bb2919c129010a020c91981d9106948ce0a88f9b102148c6223862aa45f0214044922d8b921652915c081090548a6042808923f1489e38a834b0805489618983e2a44705741b7886ea443056c2ae50bd8c1e42f290fc1b5243b14dc2d350cd866a433290dc4ad116148660ae8382a42f213c90ac32505b5484e09b81d8a40f021404485af0b6e481a908c39f0805483e1628676a41b182c316520b858a0ef2904d2051161481e46191f9119d48160448083240713ec2565201810a020c8ffc22103ad47f627285258a4a03828fdc15d0ab147e62958596a0e30c4c1dc9070a3ef01843d79043202e41140078286a3eb022426c87e0a3e716cc2d551f18e6e1ea28f7c40b23db117c8f5d0db00e547a60e8808ea3cf00e48f2c0ef00e5478e3088674a3c303a4253803f0125477e2dd81eca3bb436c03851db808e02b28ecc5dd0a6e16928ebc205023a06fa7c6c59f1f19475606986112299474e34c86390d1118062cc85f50bc117ee30086fd0bf5460e047918304554746091835f037d473e0c98176a39b0fac0fa806ea39714dc2d785d30b4947260d08176a38f03ac01f84a9012547160df81c3024a1692827c2d10472413a8e1c30f0fdd45de8bb8694a227186488946498c92193c36b51c18b7e1c028dfc30d06a146f620d84190dad417604382ff0756417280fd01f050d46ee2978556a37304540c88176a36f082c1f251b589a21f828d9c067041603828d8c071235f420c04851ad8e661f0c28151ab80aa04541bd91a9832605828d3c20d02ed409e81a9026a34b182c31551a38d5e1c028d0c6070c49467e072803300e146761809044a33716f4380519987560bfc3b0905b2332004c15d5199875607ec0d3519787b603828cac30d041e43b28c9c20f1f7146460b1816b02320df28c7c6950c2219ea8c6c52f200d462e2f584fea313101c22b51878d1a03828c2c79b0f09446610580672231460e39b876ea30300cc0e6806ea2ff0a1c00b845ea2fb13cc8a6517b85ee18ec34d86889f730c6c7dc51798c1619ea8bbc6110cb945d684f90ad09fd45ce2f58f73a13e41641154f719ee6137c7b85171895202428b7c5bd0ab135966af863d1ac945b6038916b8e5245a681a9130a2cf17ac115516582de00663ae8018a1c3438403a516386ae0eb28b0c0fd03c612fc056515f87ea1c028aec35d075d456e0048456a0fb179c115907d02dd3f3617b863b0d363f34143515988ea15c28abc7e1204d45560148280a2a7051c131802ea2a3152409e514f873e0f928a6c31b0d29452e107911ca29305bc84781a8a28f19ec30586190501451616780aea2871ca484f51418476416c15d83a907b944fe1d483e6a27b3efc140513b806e01ca89cc6df0db20e9a89bc0ef213d44d682a813aa223144c8885133822a05da898c1f9022205ba897c5150d71413e17a904f056d44b63ae816ea25700a408f837f05013f7e2218fdf0c5544a61d483e907b9449e0f881cb006a01ba892c729206a1fb2891c75b02dd1e1e04382d104721e1a890c72d00e5105620a84130dad447e0fe87e0a23b0c6c1f250f187860f7a870c729206a05ba86ac70d1f5140ee074803d05ae40ea85ec60d005d42ee820845e80ef017403b478785ea1e1a81dc0832075411e0419046a02b018480a50b181ee4382854c089217511660318458a06707cc81942b5810e0ad284ac0f109fd424e2689092a10b0be484a503f811243527dec08321091fbe03590f08fdb07cc85847eb810642f23f4c2fd207d01ce02e807280eb017403a407180ba01c20d3c085034d024e0418092856f021c15b41a9810a06a20d5c0850355116e031845a811f020c047448b8112122a22bc06308ad117e031845e88bb018c22e416f80be05ba244c089091102460418090812b020c04a47e789f612aa15dc08705751236044848c8573021c15c47e58db23ef23edc7eb0fb51f263f587c88ea31fac3a847e18fda42a238dc7ed0e351f7e3f687e08f671fb43d9479b8f361fa23eec79b0fbd1f5e3cd87d68f9b1e6c3e647c38f361f0a3d2c79b0f491f563ea87e68fa71f543ee47cb8fca1f4a3cfc7e50f951dce3f287728e3f1fbc38f47798fde1e7a391c7ef0ef1006639180188e3f1c7c00c471b8e360062037c0ed00ba01ba88ac1f12229401637190048df31b6437c4fb18db23ec27e9c0551fa53ece36c8fb28c5b1b6c31643818dbe0e021c1c6df0705) (ReplayFast.packedGroup 6 0x40529d8c25906e54ebe31d935aa0930bf482453ad8e461e429d5c18303e608c29d4c2d305ae327a9d3c5bd23754496892909aa74b1eb4821875d208a00340b753a38c1218b29d0c6d10d9615d29cfc6e526f9197e38a87008cb7197c365865aa73b16f491e539b806640c29ccc01108bd497629785bd24b94e5e24b8674a72b02a42645393846e4d729c8c3cb0e114e3e2058488991b14ac2a54c6390aa21e412c88ee98c3318463181cf191931860e881cb18c14e3612c8626a3db005c00391eca71700e40389389885e1de4395537380ce01949b953878e521e9c22b51f1a3e202429c2c1330aa14e0e035806509014e06851832aa6ff4a9c371937981b20354035806726f217829bec06b00ce14bc2ba537b8d021c129bcc5370ae94dde65f818319014dce9b8937318e6019c032937582f632029b9c06726e201946495371a6e206040c38d72a6e335fc0be8dd2990b32140bd8c76a6df0f3c384536d8b6a06d40f3536b863a0aa2414c181030e35d240fc81f10514da62da8700a6cf01ac03493658c1219729b1c72f0f5a4d8622b800900e14d7e33886730cad4d7617b901488b31164143535b846e4d661828286a6af059c0b093558b7e155a890c4ff22421ef23c6c6910c22195a3b4c4b90e7b104424f459f8216073c0d442b58b3e071a0d3c3ab05a60ad40d3800500261cf215ac7690ece1e3439d82b5000e023a9a9c58d03551cf617a873ca6a314e420f86d6a69f03342088057005d4d362d08576a69707e408881cb02f64522755ceab0d114d2633686d6a68f17e49538f8ea68b08641f7534383460eba42fc85f2686242409989c8a68704bc09b896490bf24bc4cf813114c920a63f88803026e1fda40fc85f103e04cc414485f826204bc42f53418e2e1c0299fc6bd06e14cf62dd85fea6771aec2a38624a67307a40f3804f015d4cde24b84c6a66b182431553338c0e1882998c60b057e19da997c6fd09221312996c36302960e0a995c5c90b214ca605482eca64f10e4225802ea20700748815325879e0fba991c05301654c860948370a63f09b41c2501fa03e01ca6fccdf91d8a0e2c781531d81020aba98dc2d71a614c6630386c0a30307c48c0531789f617b298ac081033d4c4e2148620a62310a42a5530f8b821312986c34b0d714c2e18e82daa61319fc383530781024c16234847ea6071a2c3594d7b9afe35ec0e68ce2a60304dc1b752ff86aa4bf6097836ea5f70d541b750f98dca43e297cc5b724793aae3ea87489a7b0b541688d3c9a4f349c1698eaaa5ef15f495852f58a5615f4099854ca5e714c42d552f1874a3ea2977c03323df13548f750798dfa41e2971d2e31c6d4bb636f8700a5d717242c952e9806601c484187eaa5cf0c7435252e58e221bd2971cd47039a39ca970c6fb25bf093412786d6a5bb135420592db88be434424652d98206149a96bc4d925ab102c320845ea5a7190422e52d18112135c3f052cf8606080c82252cd81d203cc63152cb846e096a964c397258f054c1c252c5809e4b0e07d82e3015d4b0610383b9037d4afe90e849ea57b0c2417092bb84820b3295cc6670c4d4ade33286ea883714e42b3841b0dad4a9e03392a6a3f714bc8fd52b59f0a0aa2959c6d10cb94ac6295854ca55f0c941f652ada3ba115a955ccef030a3352954c5870f9a1cca953c06b0ae14a9626791eb08b94a8e1689080a54300cc25280908e7b0b4c39e529f80aa059a39ec08f0e7a420294ec653051d45b601980e522d945460219150a5370c4c070529981de01c294bc72f00e14a562a485828e9f15243a78070a5270edc1ef52918212044466b474f8e9e04f2947c123038d4a368d68070a5171c7c3955289806a01c2811c05f20454a1e0fc91230eca069a942c059005d4a0e37192818e1e3f8a93fc34301420bb23c4c2f506521e24840527985ea08e416882b6a4ef137431c845ea4eb1a741975223840e0ee4912521b87723f7290bc08d096148261e282b10779481e07d80ae91f3170405481ec91b7236c20148f58b6e49da46dd1950c05233e303862291870e847d948a1829e0dfa437c26d06f9213e0ab839706fd20d62db8700902316dc2ab416b822e06fa0b2c16b003a05921ced22311f22044387839d11b520460448083073a236c903860309ee144c90d439d810a020c427883503b204a4044839d245a230c93488ce873b213c41a922311f2021404181d903ae04a409b813124f221bc40886cf073a0dfa427c84f11b6488c47c870f24e9213e0448085109e48b446748878aae1b44315484fa44623e42da86d90e021c44450920911ea020c0439217244623e42da86d90e021c444508085010e213c44348b18a62401a427c1b5244623e42da86d90e021c3c46d884f010a020c04388b1058a341293ec31307c949ce2988556a41316d493e484f8b6a488c47c86d9109e49cc47a484f8b6a488c47c86d9010a021c3808711109e22840f581b5110f4984443484fa44623e438788db24fe213c0549208a4ff488c47c871124be2282458c5b503ba22c293ed22311f2389e36c92729163488c47c86d924e6021404480871162125c2d585a91c4e1b4433a831509e61a5293dc0fd0a4d49e691188f92402086c45088110e220e8c37a52778c0617f4201919507fd49d637192231fc623e2939c70d0e0149c612c82dca4df))) (q (ReplayFast.packedGroup 6 0x55a6a8d8a1eaacf013c07d80aaaacb2cac59b948715c155862de9560aac72934a438a74aac3029422784c8aabf1b742de865ea6571afc995555d8da60ef2aadc52f2a99556609492faaaaf183c132862caaab183c134862ca3ff02348ff55538dca1b5aaa8c28b0c2a0942aa7c0f32725553697d81290ab1552e2d8853100b201542ae551faa3e0fb2aa4c41d0add551e3ea87aea4df49bc1b6554586a60ef2aa1c51527295506214854eaa7f1b0c36286568bf316e42fc553d8d9e1b4c32b553b8a3e17eaa9cc7d30f5d54de1a686b8aa6b15ec53b4ff7878a3fda1fec34b07f954be38a952ea113422435c553384a618b2a98c5a30dad54be1a5912eaa5b0d34070552b84b2519a2fcc5190bf143961a690e4aa531b94234856eaa4f088410c892caa4b14dc2b7552384b24682a90c3551fb1547e18e86b4aa3b19fc9de551b84b2491aa1ac5b52869546638687e4aa2f4e8c32d82910d69545638686b08deb1bd414b86b2aa27147c35855118b6a06d438086c70b4d543e2f28550aa1b14a42a6550b811a0b72a84c08d095d541e02880acaa0b0d54a7a55038cfe0c74359550184424c92a7fc34105d553f618e82eaa9f7198c37454f986825392a7bc42929d153d6129836ca9e70abca78d1db05e153be29f81bd0b4d53b604582f0a9d713dc35c54e9826e512ea25854ea9cf147c23c54e584e20baaa32c41128c9538e1e194e1877a081c0e054df87ca0ef2a6ec0a705d9536e042808324255366110821912e9535e7c585570ab210440a4802ea9ab086c2f954d38b921c22a2dd45b136d534606e83e4a1ff155c2ac841121fd533e1298626a44316f42279220a99b045c0b054cb8626081c1f154c982523f22a63c02b0042059aa62c1a303d1530e1aa8370a98313dc35354bf8db21c3c38054bd8a7200baa5dc31d07e152e6094836ea96f06b40f454b5834a0ecaa59c1371f91529e20f94a6849f093c120862ca96314ec01754af878a1c1aa56c443266952ae10294a9823a0702a53c4110c55529633386a2a9470f140d183bea94304dca4fc22103b5527630386610c41526e295854ea9331b8c2b754979f0a0a9aa4ac2ad05c20aaaa49c6e10cad524637186d6a91f05dc2bc548d805e0d9ca45c53b0dad522609b81331205521e2e4936ea90b14ac995548381ee42e2a40c6fd0d7141de0989076a8ff1c4c2ff52eb8a564baaa3ec34305e151ee1e58ab0a8f30cf4178547780b21322a3ac13725f551ce228827d0c5d51c622284c8a8df27b409b8b1ca8db1a04383546b868a502aa34c25306e5519e09b8372a8cb09c43175463844251861e583eea8bf09c4318545d84e218b2a2dc21b129d5166234865aa8af08840ea5455844a2402a29c0810331514608b8168a89f08845734c5598aa17942f58bd6a89b1534a25c6bf06dd31565ea85e918a951262bd857d12694fd611085f2a24303c489041a785f2069a8c1c0e72305472610691c8a2a709cc8a9507d83ee41f28b9c0f122e541760fd905c80ef03c403b512b822a44aa9b1c4db27e934f607893629a4f34f4693527581ee49d2967c061259d445e0769116a54b03c49524601841218028e9c4dd23a542c626990b0a79700f49e5535383fa4d4a99bc5b3266d4b2e01b92caa5a71374969517181d645c2943c111250d47a601d91e8a1bb1c4c86e5127830e449a849c0f5212542160799084a88f136424654378b6a50daa04c4cd2811500e1049402a88b08249f553f781f64fda9f3d2f927cd4f5601d93d4a72b17049ca502f841640ba966c0ef2599510e33088cea53b0c6494e521f8b6a487a929c39524a51fae07287eaa8830d7c1de42b584120ad21d1c3a31f653e361048f8ca2c3013c8b04f9786223e5aa1fc051050150f615186b4a877190422c54398bd212b2a1bc1b50b5150d60da94338b4e1b541e15431810a021c1d9542f89e650b618a80e0a85704a41b954298ba617e2a13c6e11fc91d163a2800300224ab2a12c6d30cb9508e0c38035239950861af83bea3db101c22d514585a240e222cd1ed08b10cb63de869d05f641142818501042e12848a2832ca83f13cca0ec20f0bc1506e02a8168a83316dc2ac5417963610a45814fbd80663ef215ac12505693ee603280f91f71476e07c91daa82b012408a819102c5504e29885a6a82308240b5540f8c2a00baa06c57b0dd1502e38a86b6a81310242518488a80f0f0c1f35405824a168c0e3540389d616842f05401823a41829ffc617092a19d29fec5bb249d4a6601a9298a39f04548e753fb8dca195a9fcc23f051d423e16282ea8357423c0d54fa58d3e3e929fbc2e321654fd6042806303fa1c748c453f386aa1b02403c8070af64dfc40c53598c824d629f8c5c103d94fbe2de855ca7db04a497c53eb8b4207029f4c6c70d8615e29f2c1f327c94f9e033806b0ae2036406a92690bc14ace9598574a7cb03cc81153e383e64f86084816ea7bf08040b753dd864a0fc29edc54102794f660f9806ea7af16cc26253d583a2039c04853d38b7e48f29e8c4a701214d7631e82f701e647dc22f8011002e4d729e7c06b00d24f36372865ca7970b5c04953c987f21c029e3c74b278b1f5c2e853c380d6019c36893c18d9615e29dfc681277b0f3c38353bb8daa1b3c2bc53b98b8a4a9a9dbc0ef05ee4ed63f090230e52001403853b38476) (q (ReplayFast.packedGroup 6 0x133c69e527585f649d2300c4e50c014f8e0bd93e2ac9b02a4b26562b8b6a58aa883c5bd220d4cf638b933c9f73083c7dc53cb81d24f2a8f4c0e723d14dd62d79374a8cb16d4a3252738b6249ca196c7930659448e0bf912291eb1c5c47a514185fa45029d2c05f274942ee8f584568f03190485d9358800f1e043978071000e0a1a956c1811a7a1d743f68015000a4ab2b6dc04b1fe955c6ab883f0adb30d0413682aeadaf0d0c19980e0adab09c49d156d38c56555c99356d18a5604c42a656cf866e0feaa3ec09d28f95b3618c86b2ad971b343678126ad930ce434786b4ad8f027c26256afab0e00bc0a081b10a765abab62c0f9015d1836306843f0c55069e07481a6ad7f16d4b5f56c38ec61caab60c6510dad0f8e10783e2ad7f59242d591d904120382b5ec10105595aee0b9819ead73489410381e8ad6f07b40f48117253d5ad602b8166ad6700bc0d88f5ead6314e421056af82e2049ab56c68f2d3a1adab55c68f0ced4dd62e9921c9ddf3acc6a982d51ddd4dc69b88c9326ea31cab54c2d107d95a9e3458676a9171b94a45531b9f2e58ca751cedf26363a8ab52ceeb1e120b4c6a756a3838e07a2b50c14f03d93ab62f094031d4b083c1df4d299a523b8c6a082d51d5934a669482d105ae34da694cd2905a63a921d7c3cb075d5a7e2e2921ca8cb06cca32569d86120c3c33b569b86120b32b4cc0590c555626ac48e6ca2e300fc8b8569786be0dfab4ac205023a05dab49c207038d56e61af95b8ad2310440174c87990e361463c81811aed5a3e0b7800d0fc15a3630586770cf61a34b45d4a7093d5a261a282f09bb315ec49c4c879932321c0c38dd8993305ec0be8c98ad0f107424f5685a6f24a9ab41c6d30d964e84450837f0ade08340a381769c6707740d04e219c660fac71056818c1648fc33d82412ce5124e24984c0acff06bc2d3567d806e4a92b34c3cf2cd159ee1858658acf3103cb375677ace648fab3ac62d0da60df2b39c67b0d1e0b32b38c147005d59be1b08363005d59b629b9648a76f01849db566b831a45cab34c3d31529599e0bb8570accb15ac0cc4f4d9e9a1c0c793566388e63ce2b30c5bf1f1600bc0a48558acbf05cc108565d81524c3ab2dc14f0709596665d8da7030e39ca3a2c0630e89595e1e98a8aacab2b4c2e48adaaca716eca5f56518232046c36b564f823e1b5ab26c5c1098d592e37e81e6ac9316d42d256478c165172aecd5d91c4e16d424f5645822e07a2b21c11f0ae9417611d905ca8cb14fc2d3543387a628d29b3c60b058a19dc9b39465036a16d4a19914b07815196a3282c5015209c41775641a0b61db2b1ec09d05d94d9e30582c50cee19ec27686db2c7658f43679641036a16d4a1983c10cbe464c9b3917cac83519436d82c50c1619ec33b84ed2c7658f4367947326521254af6958726ce3e8aa32c2c50c1619ec33b84ed28ca127a8cbc3d9232d58fe2dd9340ac7b0f0c1de81ad036a0f640708027093e3f7c1fb9328ac7702741a182ecac73006c013806500d6114c23f563787421be2b1ac5130bf558ce3728658ac63118c240562f8aea469c2b7562d8cc6199c541562b836a16aab14c0d1019e0f92b13ca3104b22a12292c5110a4958961ca9226ac471c5c2dd909cac430c341f2561fabf60df2b0ec53926a21082b0dc5d3243d58665198259150d585e38b96158b76180ab09cd6b05ae3afab08c2530c49583e37092808a370f3c95745098a361424070560d8b7e1562b05c58112c93fae21d8feaab4352e491e540f8dca1b5c309c613281d441e22091068c2b1854ad0560988761572b03c1a31ff9581691a8a6087fb1c541fe56038a5e57faafec1b52bfa487ab00c5bf2bff0964ae7c37306da04a435e95cf0ab957f62ef927cabf7098c139802eabf3184c232865cabef0e7c91355f588d211e2af9c17b03061532af8c5390c26554aaf7c5c912e557b638a8f98a6d70e341f6828326d557ae83d84feabd3020423f55e7869a148c35a55e585620b62af1c0a527e1578612c9442abbf171438455dd8346079aaedc05522a957662e08e26abaf0894992544d8afa04cca2655d582660dcaae9c6e32ba30e9437b55cf88461892ae6c351055156062209580ab97007c0148166a17f141c85f50e980d643a2ae4c25906d94bce2df81b525e5571e4a595c582664beaae1c5730aea13bc2f055c183ce07a4adfc04f02cd56f606e8526ab7714e42318420ab730e5c45055b7a0361ea2adac5c92b67068c7f955b180a607aaad7d3270c5518d631a93f2a4fb0f0c93e83beab5b0c9435155ab889618baad4c6810d45569e18483bcab4b1824acd50918dca4242ad1c46909015686145865cab3f1974acec29508fd566e23493faab3319fc9245597873e0682acac22507e1564e13b8630ab230d541c64f7d9eea3a5c2f48f7cab1f561c1de558d87fe0a74200558b888e55f27afd587077d3a26ac58f5f0bd63a22ac5c5e70bca3a12ac4c5e91e313d867438f5d0bd23d82ac3c36506ce00baac2c3bd0cde1b5aac1c13d203a08aaac0c5bf02a2157aabfd2e708015516aa2836caafb16fc8dd5469825251a2abdc2950cb555e635e836ca36f0efc1e18313236d55de33f86a2aaeb13ec04684acaae71824317557185ae0dcaab7c5c926f54ae612c92b883ab086c0ea556d889a18aaab5c3cf15a5) (ReplayFast.packedGroup 6 0x3cb2ac2c3bb1f1a5612bc9c11728895e461e38f8907da53f615894fca3831b748e0578faca200babc6d1f32f1750442d2578985820f0abc3c04f01655e1612c9054af0716f42268556a86f125ca1b571b854e0aa404083a69d4b082475256c58a6e5a1ab53c5b30b494eb607782f5047200dc1688329275a096aac1c5e9045d54c602e80ef05ea1d1a81dc3eb05f240ea851d0a32135278e33389e2a6c71b742d88700a6bb04240f99582a3db16bc2dd81c0a08316fcb8d4f53808e5b1279ec05124d93cd6297923d0aae015c8d44f0da5f216dc785c0570aad3c1e1e9835d07593986a9883c29c371844b534d099cc2386c6844f05896e013c9364f03822e046c2d34ee78b7e157276fc68b23c539860e88d0884473c8c31e8ec88097064408a91a70096064423a82a1052a0a7c23b82229c7f0bdc71cc63d2e99088e08a80672d2a05dc06d81ef1e1638e41118e7f1cc2396473a8e770c7a5c048209048844738bcb9c82231e1a3cf479b8ed71c7e03cc17b9362844738e41118e231d923b347628ecb01e60be49b1422384463c8c79a8f029c730904017853926ae09b4a1082cc84470f041114e2f8dca1854afc802e84470fec1118f450c7a38e47738f390756179c54a8a8d0cca147c549422386060fac7178f051e0e3b7c31e93630756088c4a04f4587a62a4279ac4db26b93c2e08a817703de39f476a8f531e763cd431e91ed0f5e405c785863d20923bb49ae84dd09aa3d543388f44a8771374a1d53898072102425393891c3f03940394d1d83ea03d43a54bb98b921c125b7cb6f177207445b64b6f839e072c5b74d0d9a1a073c0e58d1c9a1b34340e88e1e9a1334640e58d088f0308ec26e87809c37073c70d578186f6100abbfc22f2efb1dcc3ca5377a6ee06340c08e02aef71c5c2db86dd0e015de60148160aeef00cc04757718c165dc2bbad65102c15dce08881a8aee35a74876576fa5be0b32bb6c4eb0b421cf28e2c20707724712bb5c4eb0e795da62c581c0a147428c194576785f240926e6c1f51b9946a608a91a8aecb102c26a845eaec71c5c2db8602aec30234490575f8f2e4212baec087010a3412065c2fb01951e2611c82d10f115d6e6708cdb0f0e337abacc02d00560da420a575782f6338a808c08705ea0b4480857559d9a0e2c79157538f4a1cfa4dcc9dd121608944dc4f9f841a3e7a8b3c0f522cd3d867448f609f9f01247e757518092059aba7cb33162615ec5a0535b8c764d6c3c287dd0cd15d368fb845f00225d2e00b9014aa8f551c344572d89be134c2f6401987225cb402f8018ae931d6c9f043fd873e0ff2ba3c49723e55d160ab8384ae8703bc9c08072ae830c649fc50fd80b243f414056438a76590c36b573f899a1402b9ec56f0aea0834070852300fe1202b9dc05905015ce637186f6ae6f59bc017814306fd51661489458ae6b11a432b57338b6e147ca3f57318102568ab97c1570ab55cb61c6839103fe05bab95c5b51c4d5ca6275849eae4b1b54367857292335c9448c857b12295c9e50b8a270afa2482b92c5810afe2842b91c3d315495c863088658ae373e2c2ab52e58562458a777c33d211d26d624e85a4931f263c4da49c784060f54b8b498fae36263c4e38eef13be4b944f086eb256e199c4ee93a313b54b96a1383a125ca277436786cb1fa218b44ce89db04b219847594eef938e48344ed834b0e2a5c6c3598eef11862784331868b13b93bbe4c786eb13c20e84b8c82af0e4e3bba4e3c253138e277446189e120de276c13a92471339271e431942713c21bac376971d13be199c4ed9335088e10e41328277138e00bc2bf890702e211a4372971f8a7615d2b8ec71506964c0ab8dc33d2c8e276cb8d89e10dd641bc33389dd13be1c54981571b87421c442015719a84e0e84a4b571781ee13448085715868a5c4e38a8400ae230164b48527b896e49eab87c0671ebe0474017570d8c8218ec79e570b877e1b247cc57098ace158496f570783ba0702b82c0f7065614043e18798ad8700d408581cb01da06a4b618070ae0708049f0570189b64622b7fc4cf23115bf60808065041e43aab7dc4d50816115ab7cc10b03e206a28d8c4a723615bde2f381f7222d5bd608e94448e9f00d43a756f3880e5bc62a4842caddf182c33b56ed89f617c2a09c5b128255bae769838b1e515ba607291ee90cf01ac034865a90b7184490740d5add6035443196e90af65b9c42d886711215ba606a96e8add7035437696e9adce1b8c453563984a60aa29e1c5a726870d749a1537f89ba08dc3c048e3890a19d2089c1130212153246fd06f10152366320870481ab1b8c46c80d510f2219e1aa94b927cd035646c86e510ce036406a92a70bc216c4366954c90cf036406a886d254e1784939844720de219a46cc86311b2237c033806511c6067c91a880291c748d41cf880291bf218c7cd88d98dc6218c0338065118e236446f88190afa321a46fc06700ca066246cc06700ca008c00d816711330e7c0cf4863a6fe238c43188df27864adc46c486380d601a403296e90902226428a82a92a0a218c13a837b27ce58e2b74c06900ca0ab444cc34b11325b9e95396dd8b8a4dba9e1d3cf27861714b6e56e582fa05ec64d528ba51601cab71c35d078e0e32b70c715068a1acab6fd20f058a5572b6ec06b00d2196c33f87049a7b)))) (q (q (ReplayFast.packedGroup 6 0x42c09d86ff03da5f3c2a48ff917024e347de4ff98db61b647fc89e6af9f00d403a872f0f3e025c3758584a3e303acb7d84a523e15f2636d86d90dbe2a0409b89e6854b0a3c15257c38dfe1b6c36e84110e7a114c2d095b0af7703c484b57ab8d861b1c2b757a98dfe1bec2ed85fcad571b14b5557a78d861b1c2b957a393c204dc588573d82f2025c0408b65006a01d439887972f5654dc34b81290df606645ec80672e7a038419c8c130d66421418d8c30ae7b04a4bd7536b8df61ac4844952d0d861b1c7dd80e109e215ba146c3d30e11025e36d86d90dbe025c09c9347051a582c9b597a2ac171b6c36c86dd2f790a3614686fb2f750a36a968139268e1bfc36186d90dbe1b1c1468bfd2f8654dcb0580dd2e7a5ea42b991b3040a5e9c90e83a71846305c1e79654af531b6436f8569041e5e9c1d38ba917e60e2c60b57a78df6429ab05d52d2f4e03825fed52d0dfe1bec2fe86030bb63e3a146c139268e0a345fe828ea68f1b6cb05857f2f925ea49a397cd92fa5f2e332897eaf9315fc2bd97c50cc625d2b05c6db0dba5ed4bd489670cc6582c5854967961a16044b34bfd85061b6436e86df17fa29ac4b5835502fe0e425fec6db0db21b7c2a497a317fa5ea49b5d36b150219845434bfd847e091c36d86fb0db21b7436f97c317fa11c423986b906820a5cb938b5717be062cbe3c93504b226025fec6d90dba2ff45f197c706960bac60382d12e4d5f1e36c86df074e3062be2c57b0afe25dabe1c6db0db21b74bde86d90dbe4daca248a7aaf83273c09989a4a68f5ed43338663268d0a3609c86c30d8e15d42b7820d05195efe2bd857f12f15ef658b8b1d0cc22c6a9b5c6db0db25e8c09989870cc226029a3c57f13050a360bb8029051d04e6a9686db0d8a1b0c36e86c708d2195c32e85750ade0c6410684f302ee007401580e100fe120423f90bf08a5025e36286c3012e04e4234828d0cb904e6094809701021b6436f8139268e2a14acb8ae506aa0f3c923825326d54d1e09480810dfe1b6c37d86d90dba4d1cbda857b2f7a5d3cacb96cf15b95ef609486ff0df6199c59c959715c65b3eb6e85fca68f020437d86dd0dbe5ea419c86b306320aa41299347248e299a9a3c57b248e29da09cc097268e020404b81390cc21bec36c86df2d9e2a1cbddc3392f5b1a3c35956cf82520204acb80970272198430397bb2f5a2d4431d96cf16cd5eb60bc803500ea1cbc3cf85850a8a5eb2bddc6fb0db21b7418c830b0d662c742a293f2af5b0d540408097263204e2b67c6d90dbe0c3ca82971a82731b6c36c86dd0dbe2c5c54081392f5a1a04b678706af7305b40ce56cf8db61b641e283cf15c20e7cb6757ad82f21b6c36486fb0db22d0c33583390fba1acc3998315063601d41de8b5907a62ac29a3c12901021b6c36186c70cc61994bd6857b268e15bc2e297b92f520684384839f079e2b7abdcc6db0d921bec59a83390d660c5418d83bd2e461c22bd6c6db0d921bec36e86df2f6a299419c86b3062a0c6c18c83bd05522a6cbcec25320a94d1e09480810db61b2437d85490af64d1c59a9089067211c43598315063630a41de9722a68f1bfc37d81990ad217f204bc081186a04a404b97ad08d20204bd78c352a5a1b6c070979d2a6e5ed42bd97b9166a198c9a357b98db61b6436e86650cce5d3abdac6db0dba5ed4bdbc6650cce2c4abdac6db0dba5ece58a866316315ebe0b98198aa6f1beca9b534788d2020461a952d0dfe1b0c37d86c72f7215cc0b980e1268e2ce4a9bc5232a6d5eb60408c352a5a04a436186dd0d8e15d42b7848102e65eb4b9e8f8f03420e7cbd786672f66277c2bd89ccaf67171436f97b30af604dc53c57b38dba4dbc56357af8b8a1b6c36e8ff92f5e4dbc56157af8db61b7c2bd813714e93fe636d86dd139215ec4ed4c358d861b1c233856f09ca120204bc0812a5a04a437f86db0db21b7436f8c35162e2a0409b89e703da06640b997ad01c2118c07e809f012e114c2414c35810204a47fc81992f5e119c23184692a5a05cc2b48c3501c2579cbda57af810254b409486c50d861b6436385750ade12040b984e52f5a4fecb9e97b69ff354b4bd78ff8aa5b1b0c363806700d615d27fcc6c30df61b1cbd984f108c65eec2b98173186a5ed47fc952d0d7130d636186c70ae605cc09486ff0db230d433080e12f7a03f429181ed13d95ef6040848301c25ef437f86d903da04141a689ecaf7b1b6c37d86d90dba014c07d84530d72027c4f64c358d861b1c2b9817302521bfc36d86fb0db21b7458d89eb0a9203849a381ed012e027c59d8c5501fa114c61a57bbaf66020409497b98ad20662bdbd7b12f6b1b6436e86df2f6a198458e8137150d5ed636c86dd0dbe2c6c09b8a84af67020436186c70ade120427286c70d865cf434a57b193d619844f657af810204a436286c30d8e4f3c23495a30aea15bc27381732f5a5ebc09486d90dbe5ec4bd981372b2e294abd9d59713795ec637d86d90dba2b248769210af5f11a436386c32dba15babd6c6ff03da5e7c07057ab8df6143c35884f109015ea637f924aaf4f1b0c37d86c701a6119c2878fbb0add5e9629186b8af471b6436f97a1930a04cc542579f81fa03e4240579d8dfe1becbcdc5210c055bce02196f2819703dc065579987a61c1abcbc6110ced5e5676b8e050716) (q (ReplayFast.packedGroup 6 0xf2c54d4d278ca6105c33f8069253a007cac7870719ff59a465f906f19f30f3c1e98a8e997f0f3c7a249ff879e27fa65ec5610ace400a65ad3f9055d01066488041231a4d8c2bb4caf9bae17946ed4c659cf6324c0c28dd280830c643298041003e0a3a020c3190ca6324420b866d17420104034966f27f231941be4ca3acd232061e796570af631fe1e98a8c98cb194c18c806909e23244336841717420104a2093f92cde3f4494e80290dbe546414d8399052e437435c912f2fd611c42bb96c524da177c36b8cb30ada058c10881a318ca24646438921123641bc48e4c659a52319463c8c8107a6349c1d84c6598ca31fa640c93f128241bc4a24c79830a062c0c68d7097434fe43164b6b97420b545b54c7381da415a280c50105aa0b4467e450199f20b4c6f140419922010410685df0ac2159c2bb8515225e0a5c14c819f09064a7401490032d6a0ba65c68ff91841010664884f10ca60c64a8c80cf0d2e140402090dd0d7244bc23a84710aee5b14659929d27f2007c014823502d202b417482050ada169c37f900285d30abc65981ef03320ba247fcac9137a04dc52942e985d20e9c1f488ff1312246648c972691ff0ba447f885f18f231cc64093a918cd32060c580ef25321ca439890350f2e4f8419782f91be531e617488ff18ca349c01a818b05fe01d4394905b07a60aea639cea11dca187c77049899312366c66f82d71b1126266c58c6519c203bcbad4041853232443568483052e0a4433681ef253a007c0148249307a128425c96bb02ce26240208c6b8aca1fae2b686d6808301046d58ce318e636346ce8d7301e20b540c292e8808301046988ee91dda32bc01d85e5295101063f58cbd1976328c6408c6b19820bfc020805f05aa03ac26890468fd700d40c580750e521cac81a873727c233fc6f282d50fd526267fc8b8c8a03324432983190d2e26242bb8515225e0a4414b82990942120c25c828f00521404b5d96b48a03353c77585011b59262e0b9819c8a0300ec65f80e51c3e1cac39987370f86024c16a8ebb1d7a134428049898ca60c640678537246e32cc4c48341253a4fe400f80ad05d12626329853719660c6491b80cf0d2e02c465a86b908ea4a749fc801f005205a4bd789159a5223fc6d08c791b26369467780e5209d23fe47f8915131604cc4c44915825e04c44f848ff922a23fc09b8910996b14dc91b86ad05220a6494e801f307a120a659c5b52cfd32c62e084c0995b32b46dd84a719d932b625484a319d5327e1d582ba9923194c18c867b04960a3a63fccb7193e32cc6488cb118fe32b465a861f07d6060c4a7583d805a092c3168452b0772fa404b8b86b073101c93b5837899e17ac281583580b2114ac19c0e525d160c60278168af87014c36d86dd2f855cfe251973f305f1eec3da848ab05b015c0b457c388225f0ab9fc4a32e7d60ae1828740a25b07e4896528d81e24a32c14cc41012e2e4ac13c0971691609683d8500b04706eca1058218dc25c863459720b03f408c9d2981d802a115ac0dc3c3040e0ef2485c90b139604cc4d058198da619bca0358178682094c8475815824606fa630c18b18c1604eb4e97acb0230894a304381abf60e02c07c52f2aa559d613a9674b01b11c4315580b8dfa1312c04c61d0d81601e2e081e8b00b16ec92552558b6e4952c01c4472375362e16a82d31b15600638997fb86821aca6ffd18f0cf1333e73981811bfd328631e8cce98d35fec632cca118ca0b446344ca185a60b5465054258d9e5092bffccdb0c3e339abfec1cd04555fee6338c9f05ae32b2bfcc14502e20672bfbc2e3061a0f0c10380e0afeb00bc0de8f5eafe7182c01582c506ce483c8bc83c309da06f424f57f1858a423cbf7c2ef2fdb03ec05657eb84da0baa1adc35b02560dbabf4c6ff0df6180abf3c69f17b15f9618d8676afc713b48a657d9afb229aabf0c5c5246d5f7e37d86b8afbb198c4c157dbac5a29f43328a7eafb310a452f57d781e203bc60657d5a18a1962be9c4eb09e619d2be8c40f08a52dbe3d387c48273551c22e4097afa6025c5b785492fa204cc37586d90db6260409c933313095f4636d86d90dbe5f44540813926662a12be8c6df0db615fcbe8892eafa72dbc04b86d90dba5f4c375896aafa7062404b8bd8afa31b7c36c8935027241bc49857cf846e5cf617b82869ff3025c6124b6f9ff22dba86dd0db00e9313e62a8c4f17a552a62689120989f179c2f58c4e9ff3020409481992e7a025c37f86db0df61b743638bd91ff207240e58bc1040a52a461a979f0ad2118c2fe85a524f6120c02997c38972114abcfc47f09025e7c8b9c4bd21913fe60bc809701022d9401a80750e5e1dcc39487a702520664be78c350ad2311423f84812f3e5bec25e8c492f8643225b7c08102f2025c5b2803500ea2dbc394872b0f4e1cdc5ec8b81189203b49ea81d12df646c42528c45187631425b7c081025206640bc8097006a01d4395872f20361dcc7fc97d116de2f040859151188a2f6461d81f122e63142be8c1290dfe07b4b7a8bd917020744be7cc5b2dee2f6261dc47118753fe624281290dfe07b404081990d861b1c22a8ff92dea15ba7fcc179006a01d4395901b0e6e1bfc04b86fb16de2f040858ff922a2180c27b8b8101ca12ac0484ff996de05e401a80750e56406c04b81291782) (ReplayFast.packedGroup 6 0x60bc3a387e10f961ee427f84a10aee162c2ef85d119e160be206985519b95c9e64f8ced19d632b4204954fb05e13fa969d2d3081a0a1466e52d3ae4e61640019850a4eb021c0448cdf0ce233aa855cc9f19da133c8558cd5040a335c04281ef081a33740308cd901ea082c6728303208a410c1068cf101ba036c857869708ba4b4c319869519e90e1e1c3954f19e942ae64f8ced19b203d4267840d19ba01840f7985719ca081c66b808530ba42ac2068cdd05ee338464f8ced19b2133c07a92ad24e9617620693a919b9615e20698498716337264fd84919c2327c93ad27518bd61266798c9f18be33642068cdd03de0bdc079847519d218f4c24974c993f33cc64f947b81da336264fcc9f081a33740f7985719d218f4ba6830319ca616ca3d9021213d616e10592aab0b3103466e984530b233c2c2bd85719d602242068cdd308a33c464f972730b3427c394872d206a4b3ca3d8ce4b0af103466e8c9f03de11c46738039309e33d4c28985585fa614e3388cdeb0a35c9c2068cdd00c207bc8189841810a335c10282073081613e1828de4b09718443388658993f612c67a80bb193e1ca4c26d727213d6116206984519b9612e2068cdd09be611ac24c40d19ba136cc23ccf1308b0834107984199aa60f61c58ce4993f40d482d840d19ba60f46728c9f19e208346d5583d8416081c66c8cd525221fb264fc0c9081a337426b8ceb1b56081466b867119be08ec64f440db08a5c9c206501181e63362206cce3053640442068cf2a023404481a947b83de082c1038cd5252205ba808c7292022611280ac2fb3079404689b98428f1f1d7c3d8845c881b610466c438799de5c9c62f81ef19b2060c66a8ce3040a0a6c15182a119ae33746798ce119b602140308303046e0fac079947b202a40443a187770f1e18dc1c38cdf0f6a421434f866106de19c4360825f19d6103402284b10915553e66c8ce3031a317c1028cd7010a083467881ef09be33cc14d82a3054233746708cdb0c76553ab93d72719dd61167e58c5eb08760fc6705841b07e610467a8ce12147317c67283eb05f203b46cd8cdb006e428c1688cdf1f263e1467486330ce247bc675584198be03b4672983f19c21a6c84287931b361cb484d8cdab07f0a5c671583d8d360cba3cdc06b01c24a6c18b830d19be33743cd8ce08b9b0c1426584ef09c613a46788ced19d603c46f185cd0a05436e31c90db08b960ae07890a4a177032405c82f3081660ac31993f919b600dc85d582b817247bc01b967cafff13ec11883cd07d94756204848aa1e3339c20390f0a3a70a648ea8ce09f970a6c6714ee98d3a03dc17983170626337466f8ee919b641247e591d2a9071a74a4157ebaefe08c2819c65319d233cc07180d3019e03448198c5f0202438c6768cd919c21a7c17a82d106561e643e1983719dd40ce071803700e61ca482d903324f23382819c10319da40cc26784d319d2194c67a5033820633b401b863320664a94674503399b2038c02e80870ca633d418090330fc233540fb8ea0af5f0fcc8a5577f82f206040bb8cd4a2530bd416890a322524202b93c18d19b142be26890aead1f038c67681012cff336462f8cef031a427ab3ecce30526336ab12c63b19e554e67708cdaa9531ef43dc875b2d1d438e03290e2a8f707d417c87e0a7c3021c17f9044a1a70bdc17e8ce121a6337a942c41525094ece22f93a98c7a33ca9b0c03725d303c4039529999c249d61518ce2a01b03dc80651dd8c7a0a1a8eac3d119e5474e168832aa30b137422e50f18c725ffc93b95390cd1415e04393b29ff3337c9118cd69dd33fe477450478c821374821877f08be407e00b93589ff303dc7a2c30528751e6e31d90490f0a1e6c776c3c522f6137c3844de58c763794c154ee998be3b861508ce29d7b3354750c56919e137ce66c810503ea464c6724de58006003c80f4de3811213343a04ddb8ad233526d5c38b19a936768c282868fab1e2c67143d19b3a0f4493a47af87d633921e8c63905f6133c1e8845f0f5e1f548e943d18d3a0bec07b8639099e018c008845d20861ef4822850307a217343844d9d8c72133c3c9904308b9364e6c98d9b8526338a6c9ccf30c7259f466d478b99b207bc0f881f703ea335c6788ce52d2a05e40ca856918be33a43c090430e5a4d823c0d07119be5a543c587930f02337418b8293052e0e7c66d8ce107ba08e416883a921011e062b4907119be33a4b4a819518be05e42b1856b00ce2da43c08cf50636464c8a583e707d20fcc1db8ce10dae0cbc34b91d48f031e04969800923b936369ac8ce89b17190420384dd08bd362681c83eb03ea5dfa6bdc2e70f05092e04e81ec8083010410795192a76092a693c905120e15ec4874d0d888a342603c848298c301540b14ba18afe16045854989953e15f4555491586825faa485cad50af62b0a125c4f10ca60c6494e824b049200a400f93f90082081c10780cf0cfe1a5c33d920d17421ab423a84710a2a15dcb629273196602b41e182eb07be0fa4afb962526ae245448c898910be242c2a48d0918c25e6449c4d09931e24142c089ce921734344c7890b20de273c2be890e97430104103929d04922e8435c834b21e132466848d7a97431c5487840418ca60c6464895190cda2e8402087151a4d35ce1f58e649ae351ec5704d319586))) (q (ReplayFast.packedGroup 6 0x47c7ea87208cab047466b821f091a33841868ce50612337c1d5830b19ba08ec1ee92da891b123462f805d023a335c808833b010a0f7432a90450f131cb4c26448d823a335c10f848d19ba0c5c672831119be0eac6728cd907d640443c4829519b51236808833b023a335c042848d19e2137c3c88c5f2c4a40449c995388f230cec326d84f19e5123632a90110676018408e8cd7010a0f748228569208e33a219dc11d091a335a10fccd9067633d432a811d19ae07c43268cdd067633d4b12864d19ba0f740118387043e038407187b719d21e446758121023e2da482b8cdf0ce61faa3dbc33b19ea008c1c3821f01c2038c3268cdd023a335c04283dd0c82137466c81f123ee5b023c8c33b19ea13640118387043e0384071905d19ca193466e8061023a335c042811f07ba041c3c88ce91faa0f9c67883a903fa40ac9a94791867633d43268cdd0c821eda19dc38720ba339408e8121023e2da419d98190dad0cee10f90170d2a1a5c1c3811d023e417467287d519d6008c07080e319ae0f7408383e707ca0ea41f4833b19c20cbc3c8876326a615ac678501796d20e1c08e811f0242417467287d519d618cc32487b719d11f5633894068f6f008c1c3821f01c2038c3268cdd023a335c1ee84d52e9a12360f88cd8843f087c246474ba0865bea10fc64d023a0484969974b19da139427085ad043d1436a3d8c5e843f335c9698ced09c233ac2728cf10b1a138c67a81e50cb6336466e92d319da138c674864113aa087c2868b20891b132c1ee87d50996193466e8061023a335c04283dd0e9241143a5901720861edc81f8cf5091a13a46748641203e132c22f448d823a335c04283dd0996193466e80610e961edc81f8ceb19ea132c04283dd00c21d2c3db90450e5a410c246858d19e213bc96a8ce8b08f102c22f448d89961234205840919d2339c239967ea07f132c27884f309da33a46788ceb0b1a40fab47c77d25b7412c15d505da5b65a3cba5811d19ae193466e811f0242611c0308b690ad61b5c337905cad1f4b6cba5811d19ae02141ee81fb0c9a3374030811f0242611c3a587b72d1e1d9c0838b6919e26164675858d26a60eac66f866f0dae1234205856d19d1616666b80610ce2417682e8cdeb08f2da4c238cf109b6135c6748ceb30af19b43f5584796d215a4674984709aa33aac23c66d0ad61b5ab47d2db2e96047466b81fb0c9a3374030808507ba008c1c3872f0e8e132c070984719e25a3c267856919d15a3e96d872f023a335c0fd808507ba193466e80612e961d1c011838709965a3c07058558d2a18cc8249852b08f1344b47574b80460e1c07192d301c2139c67652db80460e1c67a92db01c64b4c0708ced09ca1c8296dccf5023a335c0fd864d19ba018404283dd0caa411482192db19d21904b60d74b08bd4b6e2b487218e0633c232ac11f023a137c26e8cf11faa33a2326c121023e00a45b4828f0e4233a432686550dad1c865b48121023e00a414793b319ea18cc08e8cd707ba5b0439084dd25a633b427084e519d633c4205858d25b51c867e5872118bd5b065b48121023e00a414793b319ea008c1c380e12d82317c8e9810119d95b06011838701c2038c090811f00520a3c08e8cd707ba1c865b493b319ea137431980850faa1c821eec02916d20bcc1ee96c119ea0a3cc238cd5023e04849d9584785e6008c1c396c119ea00a41ee828f0d2203840628107308e01fc62f816f30a3060466c584785e600a41ee828f0c66611c67480c90f1d611e1ee98472d8233d2c23c02925395b061ee82fb30854f1614793b38c965b021eeccdd05fa337c1818ce507ba0ee40158023003a561c1828cf500522da433793b319e214eca46856b024d4ece66e82fd19be0c1467a867119d60c0c67283dd0772335c1d4802319b2434c67680c9018a041c2f4858d26a64f143b543dd99ba0bdc670838705e64ecc1818ce50046038417e8cdf00523f741a183dca76733741818ce505e60e1c1f3830519ea13b467584f119d2102c2798cf105fa337c1818ce50192041c1d483b919ae4d4c3b290432765434e1828cf5070e139c8695845818a1e2ac20c1f7215d173631d8305050e1e143e185cca757134c26e8ced0fde33a26f9c4d3060e41126edc5eb25a61e5467884d103ee32b627f84a1305e15da3cac5eb19e64034269879519e91ebe96984f719d632b426684fe8f2b13dc035831d0f2a37cc3d7479599e601ac3ca8ce500fe464a3cac69f0bd64b4c1f590850f2a1dcc9d58dda8f5f13dc18e8c5f020a06348c987af00ed438e2788387061e438ac17c58b0ba14e961879068a15703b40c68070993f0c0415b4741a74a115a206c4d303e6017c96985eb0d3252a42814387881a337464f8ced070e1344c234387993e33b4969840d19ba07bc66c90ab070e3394105820719aa4a44b939023060a1c1a1c3cc9f19da4b4c3a08c5f215633642068cdd00c207bc18187470ee6615c66a820d19e217a4c178387046160be1f59298870f0e1c6775727830633ba855c40d308233723a0c40d19ba610466c8c9f19da4b4c855840d19ba07bcc22874119e20c0c17b85e919ca616c84f872f0ee60fb411852d381ea3362855d0ab19d2327c676840d19ba4b4c62f8cd908e633cc6738cef0c7617ac67a9275215633a464f8ced081a337403081ef2e4e) (q (ReplayFast.packedGroup 6 0x52a48064741899e07cc0c187410022607a3a0c1830e811f7e83883fa8f5f33642f58cee8e8307cc3a0479199c21a7c808828f047e091c66d904f19bd1926c1f84ef00d201741c38ce10ad2335495587910e5a1ebc32480e08f5f4b4c18b83110632339466f8cf503fe021c6f946498f5e04841c38ce119c619243eac72920b61f54672829319b61cc43cb8f8519be451466c47d581a20a4c66d80e3070e0a3c7c282352252337a3d7d67d006e1e2e07180728f1309241474781a05a1e9c9ac801724ed193680887888c9305e40bb92aa8677403467941ab88e2339c62f805d00d60e1c66e90d3035633ac19d8cf5024a33848f387290c92339466c901100ba12347508daa8c930e1c035812519c24044271831b01c23364291848d19e211a48be448d83ee4b4219dc1ab19d601ac66e90d318be11c4673803909c60e1c26c833b01c21fbc07182ad00e6193466c872d03ea07dc0f981f119ca33c466a878119ad0cee6798cdd0c7613642048c5f00720e1c068879b19ca0cec66f830919c20ab4808864d03fe1e2c66a433b870e08ec824877d205a412c3da87290576511c03a83a90756162c955901319ad06ae0358cdd21a6317c2388ce7007233bc67981ab19ea18ec19d848d19c20c2466f9049205a1ca48558cd8891b33cc66e863b18be0c7480891e70d360aa4394873104a640b43cb904905ba0caa19dc47119ce00e467984e300d60e1c07087ef01c633840398cd90d361ca439887df0f2e3bb48428ce4835701ac2388ce718be138c1c3812519c2479c394902d0356038429198548357317c2388ce7070e01ac0928ce123ce1cb4808831b062a339466f8087071633542b48cf1259e317c05d847119ce00e4039872f0ee6031c677806b02420e1c26f8cf5024a33840d58d9b19ba0cec18d8ce51b5605dc66c817907bb179c1f5823086770e1c03584df19ea049467084d719d602ec2388ce7007201cc39787730e52031c6778cd9031a179c338823119be0fa41f5914119c906ae035812509c60aa418c865301c2148c34a412582064e92003ccd918be04941c38007061e43b2092c125030202ec0638121070e01a40358cdd19d20e2c26a8ce519d6427c8a5872f07d20cec1f387732522335c1d497eb0bc606aa003ccd918be33840038cdd091a336462f800719ba04945b483dd0c92500c67584d519d2194c65e828e8c930e1c092929119ae44fc0d543dd82da132c1c3850923fa45f4329865119d2135467596c50ae9001e09281810176031c0648121070e0e2c6718ce522960f9c1f483f507520f749488cd70356178c8fe97eb22fa1dcc31980068357031ca0f858b03561fb21eec38702422da41db833b19d6135467483dd283e166438043dda3fa477c8be8f8d0c910ceea0191df2889049618c831b307a3372090c02b067633a43d78cd70242132c26d84d5099e33c46758ced0b42127c28994028243362c3ea8cf10fd6049466e833b19d2048466a83dd19b207cc3db4d8b824a337419d8ce9024233546c98ddb19ea19041c58ce5061a0c4c6708cdf1dd2412467687850f624b5c6c58ceb1f3a339a6edc12519ba04846ed8cd49b27049466e812119aa364c67a8ddb863660f26c9c7af19ae1f5467885a119d6162c0928cdd067633a432092dc824b04941888cdf010e0f741858ce12022048466a805f062e33940ff90450eb6041c66c90230fda5d5c14d8c5e824b1ebc66b8125024600a45b48d93278a33d26c9cddb1f96317c19d8d9319d13f2e19d91d319d1376e3ea8cf10fd6048466a8023070e33b42728cd901c207cc0808c5f03020cec67483dd0e891fae011838701c64b4c07084e519d91f563f58cdd02423354100833b19d20f74c1f8ce119c6404414d829318be336c01b80730e661f5485287b10c664e623f5ccd90fd6338419d8ce91f9633d4320812119aa0f746718fd501da376a7eac2012e993f2e93a8cd90fd63384187974b0242335410083dd020e408c0c097571bb70a8c62f4d8d8c825d323f5d01102423354100833b19d20f743dbd3a92e991ebe09081a32d960cecb8f472186160a3a246cc5f0302428a206cfcb19b90cee0908cd5020e1034676847518be4aac19d80c7017605bc810872086771034676847518be11c4673803902424aac66a8107067633c410090e08677103467687b7024233540118387067633848ca810319ca4314c24433b881a33b423a8c5f024233548088655067510360908cd50caa04842068c5f25564b4c66a81070ead1036677812119aa0f740838473091a33646798ce703e617ac206816f19ea1d7c87187c30fae33846ed87ae8677048466a83dd020e1fac0b7833b20451fae09092aa8fab0f747c28cdf010e42923dbc12119aa0f7408384cb09de13a42718cf119d633b4100808925a6408c2468cd48f23404484f472188e24aac84b8ce68cab07cc66c448dae4e336219dc75d00064a5a10fd83f19b904861ee810716d2047408f812119ae021410f833b091a33d4187831b062a0c646708ce519be337480883ab00c21954674856919e2615c675935309ae40aa32ac21f091a33d418c8cdd062a337c11d83dd0caa4ea41434655843e123467a831919ba047466b831b19ca0c5466f83ab04760f74b47448d8caa1df410f848d19c20c2c66e830919be08ec6c6821f091a338408e830d19ca) (ReplayFast.packedGroup 6 0x65462f92ab002e335419d80e3032a317c02e83dd07d2116c394872f0ee633640f98c730fc2116604281d887bb00c400b8cd507ba195422c445b8676038c0ca909f18bd116622c8ce1002e33540ca93b718bd11660188ce307e6087c1eec087010a3fe210fc01719aa0cec66c81f301c6065462f805d276900c600b8cd519ca6124c21801719aa3394c24801719aa33940ff819518be017419d80e307ba1f84394845919ce087c018803719b608fc19d80d1019a065462f8121051e18cc0179691081e33ac8548ce8843f005c66a8ce503fe065462f805d0676038c1ee87e10e52087a22cc19518be00e410f43dd99ca005c66a83dd19b60e2c6cd8cdc87bb33640ca8c5f001a005c66a833b01c60604892421f832a317c3c5833a802f065462f8121070e3364bbf8017043e0e1c09081770676005c66c810319da03440ca8c5f07ba33a42b48cef034233c40fb839f07ca01dc1e78ce487bb0f743d3833b002e040c67684cf275211721eec72907b9005e0ca8c5f19c219343b8801719d215a46788cef19c2065462f833b01c633640c681f70bce08c41f483eb07a358a4672401799c20f4466e82f707ba1ca43d3902d27520a1c00b845a87bb065462f833b01c604841c3817702f2427a1e8c121070e05dc19d80d1032a0e1c5b483d119d215942b68569200633c494e8cf50e0633948a781a087a305e419d80e3032a317c8a1817919c20cec071819518be1e9c67182932df6336c675909b0faa18cc22e84dd19ea40ccc29433b8a1a404422c8ce907ba0f4419d84ef08de33c219dc7c119ca0f4422c8ce900d60e1c19d8cd5040233c48c9879b19e90cee3db8ced07ba1164674850d032a317c2b48cef19e2179432687bd06751f061e884590f8233a21e8ccbd19be0f7422c8ce900d614341e88cdd05ee065462f901100ba0e1c3f79045011233ac27480e1062a33d423483d119ba58941ce4cbd87ba14341e88cdd05ee065462f901100ba021c82287ef832a317c326850c8fd700e497447b787ba1164674806b0a1a0f4466e82f7032a317c808805d070e138c3db80e1062a337c04387eb208a1cb48f3847119cd1fae3db845919d201ac271838701c20c6c67287c183fe080c75e47b799ea0f7422c8ce90a1a0f4466e82f7032a317c80887b719ca33cc6d58de50ad2080c67847b788b233a427183870f371e6c67943dd88b233a4035850d07a233740ca8c5f20220e1c26583dd1b564aac672929b19be1edc67687c119ea11c4673803900e21ca4679902d0c7641223dbc7b719e20f4466e83dd1b56339422c8ce900d6134c8c98cf48f831edc67883d119ba0f746d58ce508b233a403591928f6f0f4466e83dd1b56339422c8ce900d60e1c26884df09ae33b467a8ceb063640da1eec121070e05dc063845919d2065462f850d202205e42b48cef19e2134426f8ced19ea44643268ce50ee20f7466c445988b2031c3db4459832a317c286901107a2337417b84588f6f1fac03387b709aa1f0467547b78a1a0f4466e82f720221eda3e0c7c119da0e1c81b850d07a2337417b819518be4044a1d8cf519e60c5431e8cdf20921e1481687b10e52116c00491e48fd714341e88cdd05ee40443f58cf509ba36323f5c50d07a2337417b819518be4044679863d215233ac3388cdf209240b439492ab213d1f0628683d119ba0bdc0ca8c5f2022133c22cd3a908b116662cc81c08f2300dc039872920b649e21e8c3d10622337c18c8cf50a1a4044679869b1b36413c66d43d180d20e1c1e88ced206e33ac3e0879119d11f061e88ced00d20e1c877479187a233b403483870f2243ac678479187a233b40348cf309aa1434808819518be0e1c07084e719ea18e417d90a908df1f0467143d180d2143418e838719e603843c88cf307a211bc67443d18a1a0f443488cf48f8361141008cd48a1b33842868cf28f5f17948d692e88a1b087c28683870c7618f467a8ce90f2b0c3c874450d832a317c286806900d651ec66e8ce919c60a7466d8237006e01cc39487a7205a0a1c064845c8a1b143410f45cd8f4e1172286c7af19ea06541c385cd219e337c2869049205a1ca43ca45cd860a065462f838701be132c3e0845919d21fbc27784e919da33c467586991bc617340fe82030476335c6728cdf07724af411b8cda8f83065428647af832a317c1c38125061e33b407092d309e213b46748ceb207a1ec43998795832a59fa206c2fb2089065694c8ee10f5e33d4032819519da04041c3879509c6038466d840d19e61a6c179901119b218ec11b82871f9a1dfc168879319be42141898ce48f5f01940ca8ced02020e1c3ca84e301c2404418e8cd9062a0c6c67283eb1dc25d6a3cac19519da040466c8065070e33a43ca87af19ea139c0708319062a0c6c66e8cdf19ca41243bf8793228a54e23d7cce9032a33b4679869b1dc211dc8784795820233cc03283870c7a18e466e8cf5063241a20cac40d19e61a7c66c879519aa1ebc3e08ce9032a1e643e190931d41065666c8121210a3394671819520c11f0617b84cf0c7a40343de90430efe45fa3cac2f7202233cc66c81f30f2a33a42678e388f2b1ebc67787eb19b207cc17b806119e61a7c8088065215e33c403f8cbd09a633d48c9879519ca5d7c3e04cbd85ee01847d247eb99b207cc17b8061202233cc0618cef0306))))) (q (q (q (ReplayFast.packedGroup 6 0x58260a28155005d4f660f893d8a03f07c480f55f980723e92aeec0f5306d56ae36e980eaa63021ca9841a783f6069a9c7c4d5271d564e38b9296a5a31c5c96855798a4217eaaa4c71526c554e61d28fb0870f040c1c3552d8b7a58227e7c1911f9d5396bda960aa9c70d141754e1f8066387aa6ec6e52bf149ee270927aa9af05fcb8154cf83965be2a60c0832eb93c362978f0ca0270814809517381fa45ca196c0f3065952f603296daa24704248914ead89d63ab2a3dc5372d7d511e20b9548a85b16fca6b541f81de47ba03bc18d00ed44ae00e912a993305fc64c44938b66124a84ec5b921394fbe33a867b09e250b265accb505593fd602a8ff4a7b3039cbfe53c582c2059402b9272a76f0bdc8ee53b58b7213029d9c2d32eed4eae02a802f02c24a7c140843f20814ea603382051f1d4e96103929a8b33082408b81df0b310fde1fb8700a0fb060c83e45f98e2617e29cdc5ed0b2213dc2428cb0a7330c74a60537787765374ac3530d8e2a4c329acc715069f0d3cbd253538db61c02978c4ef1fd14ba60aa84490ab5236e38b85bb11b648e296ec4370aad4b6e09495dca5af5adc17852d588d21b94297856ea5a715fc37452d18b7617f2967c6810d414ab61d286f8a5575b8c3f48f889a8b09946a2529986320ab294bc5b70bf920d636e8834a523108c90b5275867a53928fed0ef1f0a0ef2667cccf1975381e7408e07030233128fbc08300ba03949cd51eb8dca15d28e9d6bf093603848dac5df196546b604682dea30f047c1b4517f888618aa8a7c4972f1a14fc0b18057009e4cda8a4c67b0cea450618a8694a0bf1c5c9764cd98d0233626f0c5bd0aad33ee043905e8a0337842808cfaa27f15d408a962ea2530b2c128512587be3ca2890ce591bd6060465350f19d820eac76450ef862e0a3a875c3df1ce543a63039312a1c7053c0d050e187a628022a1c5430d81435e29b9236a1a71c2437690bb8bce0fba857c03f085a5d4c04850a9aaf2188a851c60520e34c2433b50698f361b44ba3471d80c61c723a0cec91da239647668ec51bd60be43a05057a22619ea81dc6512766400c1b443e7a0ae464c18d820f207607a48a583e7036a507c38b979aa0af40ec0f4820f0636415c83281b507cd415e0358067207654b49d093cf20ad41763729176a0af493c8be503f899e4ab281ec1f3045540ee2da85bb283d40ce0c093d8a0571aac38050238312459a810c18922a1407e0c396c2936304bc09989b0a03b1c34bfd5017888618c280ac06b2cf137c60df81c50412169226cc4d923a9378604585011bc20b5c6f8501181160b4c7514ff9803e00a40b14fd586f64a7a7e5c5830f8a1f243d3877108ae031c05d822a96df136c2f3845716de160a7d5c57704fe11ea7d2d6f720b242aa7cac18922ce40748a84f2182161d3a78dd2e9099e4e1a776c1e9009e079a774c05500a207aa772d1eb2df53b8608d94bc9d7b17642fd84e30ae10e061cc85b702ae156436a85330a6a0e02757c2c52fe64d9ca714ea7af164432750c117038138e602780ac9be71bf49864de58a7e14f41354de38dbe59bc36b4ddb8cf60bbc27687689b574efc5814d9b8bae32ca6c9c02d059a0c549ff4d8d8c321e6a38ed83909ba1c726c5c70d25e1351685e862e9a730b141774d2b89f61a8267ac7131f2920d6389883499e73b7c70d857726bd33c6b699557217a4c9cac94cef8d16216a676c715068a1ae2675c68f230d113e22793ee99d31824ad54ce785620eb2672c53908da15d2671cce3026204cc4d14ce3939a04bc5344ce19466289c27d8a0c92cf5f144b3445b88b6351469582d11a71337e2898faa99bb33747bc869b1e35337634c869d1e41336e10481c692af255c4ac857b12bd336633086a098cb4ddc6324cd78a5e5e0a66ac3992db132f633f96ee98e70d54a7a920c98bf04448a44b698846533a3f7c14703cd1f56162867a8f830fd41f247b782be552c10f479b892e19ea3c5c27902be0e0a32ac6fd0982435c263464d81aa5a12324c1172e0d1036079840c8a1b0f3c1e9893688df074481d445b88b63b9416a8eae88b70b5c1698ea687bb1bf40f643d1840e07921c3c30f0d5a0d4219dc0f52369092e029969083571a54276867a832b12dc0584121814a5aca018c49123c5005e25c877a800f005c66e983f002e33740ca8c5f000e338417d82f5006233d466f8ce91f0a42ec328935f19d5005e6718007060633941828cf5067603348698ced05ee338400b8cd5032a317c66c818101920314071812119b600dc84d872f0e661dcc3e197af19e217a484997ff2241048600382f7053a3382018c00705ea337c17d8cf505ee3e4c66e400780620654125833b020a33640038ce9035659f400b8cd5032a317c0c0824b19c20cec07180d1070e426c394873120b61e5c1e88cdf228a048467243d18e621e5c1258ce10062001c674833b01c63e4c67a8cf30d36405484283e907a1092e018801719aa0cec068838702064eac6768cf509a2092c6788cdd19c65ebcc1e424b800e33a40ca8c5f09a2134c6788cf50ca61922003c01719aa065426784dd09b633b467a800719e100c600b8cd5032a317cc288030843f0d7c1c14121847244a2018c03107ba337410f833b02420e1c0438089010a337c6758cd7048e0ee4960921b038e166c12543dd802e) (q (ReplayFast.packedGroup 6 0x2f2a40fc01b0dbe17d43fe833d004a1b6c14087f103920fa40348065178a2d445ed80372065016e035806900ce019402d8bb1173e2e0c5d78b4b1756022426a80ed006a061c0fa903106062e8a407c7fd0bea0d2c06c8fa281ab1fc42df91bb0ffa203c1ca87f101aa4b442e285f5067a006c0668441015e16fc0f685530696111c9cf886d103e20e483795ff109920e647493b911cd207e2fa87fd067a0d2c63188ee901f110422385f50ffa0cf403480650036009491c85f50ffa0cf400d80cd015e1fc42df815d03d9200647988192706228a3f8c8f30fe2200440c47f18ffa1fc41ca880127064a9c2e288a70e1120063fe87f1072a61a23f8c8450036008c4798161019a17d43fe833d01561fc440c883910f204bc003808d116e4634ae288c68fe3215447987f1101e03523f8c85511e617d43fe833d0fee1fc4422801b0046058406680ab1006207c91a800711b2218c04683f9213a200242ac01b004623cc0b0885525f2035242ac01b004623cc0b0806700ca207cc379340908b006c01188f302c217d43fe833d10aa1fcc9a0857f27ce211247bc5f50ffa0d2c47d946d11ed50ee182943aa70723cc2fa87fd0696204c1ca806900ca199c155827510154d060338065190d48e614082aa91e71ff403380651131193613a87fd069623cc326980311e7198c33388f2872f0e5c91c464d8ffa0d2c13a88e88beb61fc9c1864d00d6019423f80270036144cc4084530db64d042fa92a6a6834d043fe58818dba16dcc40505f8b72417ac41c7150d7162063fe93410c9961fe3fe806900ca0e54156587d8e2e100a439c15d24321b54773486d90e64dec4364233b0f60e0a116c18102f62d2205bc233016e08b2c37cc7918de61bac3dc6d5283161e60ae8ee6a4c716c49314c6998d234a40c28500a6a71c4c9a95877899e115ac3ac58b093d61ce2c581a8b0e309b490c4e8784ea4832705ce0b19920604743586f80ce019463c8c7d02fe31c29dcd3b926f55aa61e396a91f1161b6035806508fd61ae099944a91df23ec477944311ed600e33288e6adcf02a417848df84ea0aaa407c5b7273e600c46f880e8ffb5b9c3fe53cf9032201c3764da983ee08aa46cd2a70b8a01ac03393a106d61504032819f00d601a4011801b02ce36a46ca93cf11b2203ab75d6eb1c0559f636a967cb0d3019cc33c06518c9618e0ae8ee72eab1b541bf56f9aeaa38229bcc06900ca0aaa453c3c5114701a40339794913f111c8d24891a72e1b4491b47fd8ffa01ac03392a7274217149e7937b113d1ff64519519114e5be443192a726f21bb42bd858111221ff40ab93e6adf3019428f96f8aedf0b2c1e155b180ae56c2b97c2c524860f04369820f223a483a800c6d707765dba427c39f200106760ab8397109e0194033819c909f213c36a839730c65cbac32c6750cf60c54bb7572fa5d25cdc21b972eb0c70d8442750b58a1642d2c30c253202d221e2238fe30dfa221ac2fc6cb2461617636e96510aa63fd2c2dc6fb0d61616634c869f1e3d069e0e681a68197134c065507b8e2e17f27bccb2b0b922cda74dce9b0bd63de271ec08d000d34961688d248b3b167427596868f1f1e3c0b74d519cfa35440e68e3c865b134c1964093899a129427f907b0125157e2db855eb0af3e2c2ae4dd1885212c267ec4652a7933de67e8dd101d233da67ec0f301ce33f2c2ac54916dd614eb04855ab0a315240218430b09f0724a22572f9f165cbac26c6d7308b14fcc2254b1a1f214e4a5858498b76079ac22c53d005d610e0f99166b07f182cc1ed5af229160de3ea84ed241d5afe4c38ab72d7e2b9a17ec23b05fa0ada72fc4cf1c7d387630c82c30ced1d5e0c287569b9b061474c4dc9830a397a0fdc1fb03f207cc0ff8e1c83f737240f881fb1ba937266e68dc8b03f3e1433b5815858a0bb2c07c1bd2fff14fc093511f810a447a8eec23723b95ff610383b730294e06077938123cd50ee072943aaff7185c30c9608afd71b748cd57c5af8a3a4c2f28f7caf1f0194024978eaf8b179c7be57c18372177c90e57b5809a114ab86c5370ae536967ab970d1dad36860038da105a63692bd7ca3328da28c2bcdcce3121a04dc499548389a6520abc6cf770d363c62bc5c3df2b0e49f2bc1ca3114661984516577f893616a42d591930da219f2249c43509253f167e29130aefb00d4076818700e15a862da96a0aeef021c17a9044a1a34e3c86896faaebb1c4c2dc85190d72131407d84c0aeb70b14b7750b38daa14cc29a95fb2431130626290b309815d5e276873caea70b0c128574d892e478aad0c3572b415b462be96d0ae9713b424f5727834a41b2b83c69b07d95c0e242867898df060c63755af8d26478aaaad5552b5d5b2eb658770adf301ac24056db8aee5a1c2ba49a787a6269ab6cc26104de00bab69c0f306525df411856cb8eb644c2761c239046e3b0ab62c52f10215b0e3768934ad835b04be08131025e29aab60c96b121e04dc49a4e95878e45726c3cd872dca3772738ce711cd61a6c74a4e718d3e1a6473856bf84325182b47cb3d0afa2c72b42ca75133e088452645f98ba617e29bec30305fe3b0206ac0d526f925e64bc895304422432a27cb3d289e27b2b3fcf85051e0c64b77567d8d9e15d2b3cc1cb28c14de606a9378ac4b174c2fe560b879641aa6f8cdf10b55) (ReplayFast.packedGroup 6 0x626e0b28006b13316bc6f85897b0360bac17686c927fa541aacecde1043d050e1cc86df06be3f0cb4b826304e6050c3099552a9e353c4154407b867e01ec1575365ab3a4d92c4ad65102c5028605084c4b127014402a81ec9ae73bcc6b98ee2b123259c33297beb11f25443328952b11b111cc46525d84a618c2306c5bf24ba18c40a4860cb11b204431885330a6a6222bdfd7bf161e16044b4588ba7466226aab8277005d621e1ff85fd11ee180ac42c11b2d695fd606880df0a4d17fe2eb85fe8c1b183436d862b0da21b2cbfa58819cca34841698e6cb0ff1a3439e460f888e183a4dcc9b9043208844bb586faa0e0bb2307c60d0c561b443079340b0db24244ad808d12354c8e9918f53090561a61a0908eb0cf25d42bd8964b0bb10dc7c7585786820b1499458538b5e1c02c26c01d015d61162da81af267146d629b91b4b00f1c5435958038a1e148c0704cbd9e1632f2b88c15f2e215fee2d993d70b4a026c9b94f0b9e161562bfbc6fd0d655fd67fa855caf170d0486e577f841e0382bb8c437005d5cde47380e108ce3fa2b88c14b005d5b662d786030bfa175c47356d787de06241b756b38baa126c2d256af81020544acb5691829200bab38cf9b125d59be192907eacc30e54b4b835f1fa2098c13986df0c22554e7709552a32714e48c9561f822e058ab04c42309f6485aafec39f11b557ee7dd90ceab1f0e7cc3e48f5873e23d2ac3c21926494d760bd935caabb1844ad55559aab24be2aaac35f2bf9544e1e994d28a331c4c28c85b90c0552e633f9632a3f716fc8fd54b1a722179ca305343a6864872a46c5b5243951ee0549806a85f602482a540f87a61c242e2940f22b950b69b78e950b8a503e0d19412a7df52e497c53e78e2e10029e7d3750ba6475cb8648db91b64b429e2c5bb03ce404c0cd53b98d221a4c070478d8d221e3427491e29e830d9cb174f339e064f12798c331067e03826a6c1ad219935266a68f31094a128c6a44f319e6212a46a54d4d9a9a3d042538f32a67b007c16642b5856a4cf29d5d26d0c054e669cc9394a74b5a540f35299861e4a629cfc20703cd4e6e7fc8382a1cf0d24873401b803661729c1c01b30ad4de600d942ea16b006c85a5377803661329b9c01b30894d0600d9852a64f006ca5852f380365fea7fac01b1fe942ce00d90b2a573006cb6c52a78036582294dc01b2efd4a1600d978aa4a7006c9f75239803655528e9c01b23a5471600d93a491b7006c46d519780364dda8cac01b2755439600d90e4a0af006c82b438180360e026f2c01b1bc93b8600d8ee08c27006c30951938036503a6f1c01b1bc533ae00d8cea8243006c0905037803640da125c01b0495454e00d9284a227006cb88412580360492887c01b2fed440600d97f4a17b006c85e50ff80365232873c01b21cd43b600d9770a083006c8204e2f803638ba867c01b2b1d433600d96d6a17f006cb9b4cf1803633c2854c01b2d65417600d96aea067006ca3d503180365a427ddc01b232d3e3e00d96609f17006cb37450980361422292c01b0a493d7e00d90be9bc3006cafd4dd18036561a6a2c01b1ebd32f600d90fe98c7006ca164bb180364c9a5d7c01b219d2e8e00d929a91eb006c47a4b83803643324dac01b22a523ee00d919291ef006c8ca48f380364402477c01b21d923a600d8fba84d7006c13540e180360382473c01b1f1d00be00d802e91bf006c7c548d989ee3742463c35f073221ba45bd2fb025223e2453c0d9241d228e0978fc890f33234211939a90db068c15883b290cf1b7c67a4863856219da42ac2592151213605482ee908b047c83048398852527240fc6d3229619da40cc01b2e8e06ec24b8fdb0a3a42d467582c90cf1204e00d9747037a48dc24b83b920ae19e48c9851d01364f5a407c2c52aba1f52405c01b036a4bcc24e8f5e900f02cc99180510c61200eb4e880181f60d423fec3991f851fce3f983b92e8d1fde279910e8fe7125c3cd86790c2245f23f8d237286e1b442d984970f3647142d4464d803661144da802e8beb036436b422d86ce0d7c0b040d98036444a06bc5af0bf903560a180cd8036587a035c5b30e0101a61588cbc80cf0c741cf83fa80cb006c6a2405b88763782013c3b90385009600d81592ce1008e389951280371ff400d83a100363ecc3fe401b8ffa01ac0338065004e008c00d88f301aa61b40128167072a0334229805b18ca12044018513100d016e02d87fd003623cc06a8023004a059c1ca806730ce200202dc01b01aa17d44798025078a01a4433822d0046059c02d88f680d317d43fe834b01b2035c035806920ba203a116c01b01aa1ff44798023004a059c1ca9378819b1ff400d88f301aa008c0128167072a01a403288de804b61b406a85f5004e006c066829d004a48342294025819a00943fe87f10bea17049e440cd845a61b421187fd0bea0cf41a588f326e6206440987f30fee033495c880a819b03544799373100661b43f885f50ffa0cf4066801b088602bc8ef93ce845b0094c3680d50ffa1fc42fa802700360e54929937308a617041fb880080b71934374402580361b7c2fa87fd067a009436d828100d2019402d83f30555016e06685f50ffa0cf4c3686ff0fe207b400b86db0dbe108c1a588f300ca016c40f8839045a206440987f310164ae43fb48398716))) (q (ReplayFast.packedGroup 6 0x660ec5b829f04e600ac0b19981886e118c23f58b7872a660403c98b6b3030e54c5c82aeb2f7139c96c58b9872a0cdcc5e997ab16f652c1be4279b172099c13c98b6b2ff12548bc597d93ce2cacb938ab09c033804793838b1da165ee1be82ab06c20a3acbcc395055d65de82983fab2eb00e478d597382221d5acb8d69503d1361e01b8ee49af3361c0c381811af165be3088cb9a916464c0174cb78e7a4522652cca519720b4465b56e5adca3222cb6d2bb0cf565ae15690ef07f565a68268402b2c33e2ccb05755aeaa156a79fc495324932ae76981851bd532a6654863b0c7a3cfa654cecd0c723b62650cca1195218e465559678ce21254bf75965835619da7e0c31505993a5e70a8fa30356185c7e04e1581b219da668ce9719a2060470a4ca18c76328268cc0e501da3462812c0e72049658e74f8d2d05aa3b02bc6c02b0042058a8c8d19107093dd607682309e3b5e347bf8f1d0d3a3dd2cb0d71106fd414e06f90529f5b0df41bf80551f59318623486e5317615d41be837f0a763182ca0d941070918862a586bb0c41539e40897330ac2539acafc9e5034a2ca24a4c9490b0215fc5605679ac1659e47e447af806613443d745438a861ba2caec51f2455656e1e9946cb2b317142fd454f8d76153acabc4e50ae105ae8e8816ab2ab145491547fd84ea1ff2ca8d0a932a200ba66ac08119a9157e1e1981b1d4108ce2af941904ce08ca4a4c9490af62532ca9c9290af624b2af2c2532bc9522610c94d892bb25dc27d895c936352244d88948a17b056c0a490bcb2a306c49cf9284af374e54818965ca7335b54138949705d5338e9cc96e692d35e6c6718968b29f41d4922594d8d9e62eaca5c6cf3176118c7c55949b0061ae2c3cc0f526b9549e36f93fca16742ccc3c5455aa4e5152ca1d45b1cf553664dd822513bd516eca194d928b62b528d8c0e5236164ae36a992a81ab0d7c06a45ff8b5e17fab12c5af2c494ece07293b2a31703d48c5558381ea560a81fc0ed207d62162a99884804f081c01359478bb617eaa96c5332a5956161dc95849bb7376c33b573f899a5cfa945c05d2515453e2d9914eb0330c6cc0c512d822244b2a54c05f2951436e26e90da8f5f03c43d7548385f6520a8d8c03f23615a0e3689682a3a714dc8e95945806e4732808c31d20213c860c58f209d4f14dc753433b83ee0cea6c4c0f31b11462e267918aab0707dcac1474f83161d3aa23c6e3288d650e4db8909044a276aa2ad4551339650602b9190b27f06c46f0593d886a57a2a6fd81b29bd64ee23696b0b273015c22959378dca11a4297962eb26b0e6491352c784e64b1ac99c3cf1e5964c6a0c8810acaf0f3cb2b592f84e6015c1c2592dae2237841c258bf805611b4c5f592b86c25c442278f8ab17b11a43728615317964961cc8f8b324903361ca86d50a6a14cc0665419889210dcb8888df2831616623486e50a5e44fc92b578db0b25e32b22c5bb2c8a477ac38c71725a258542ed85d90a42239c7dd833727cd5dc603682aa90e761c4439932d06c21124bb8592987324932c5ed8bb072a3f441bf8273317961160679844b24f41cc34d93bca02b0e64040922b1fd258c480a9925a17e00a4066592384ea634c1cc837c8f57083c3d5520785ce481ac90cadf0cc62b8ac8fc5b731896476297991cafbb5f744bf591d8dca11a489f98bb06fd03561cc80d52d2d646e4ed923513914b2613992c8b2330e6419e826d2639642e928893293c7642c33289e299d309dc67459178a6e174ca9459158e2e4272c89ca65246a29d2c88c0810846120ac87d1db2569643659a86631671642e4f4866313c964260949262b20f49741b65905aa6a1bb2c81ca69246a29e2c80c39f31612bf657e89e5242e28aa512c9931412540451258ff867a563ac7ec6e508d257a430a8435088a00bc0b89326b1f729e42bd8a68b1f3068408a819eb1ef0f3c4a758f58dda5efc3339866b1e710dc8dd58f185ee5d0ac77c207223963b61ef8210a5bb237c96e8161005e10dc9c152dd8ab24b7495358eb8cc632fac74c4691c5d5106a109441035a0b2407057d19fd25f4491558e7949a198c5274e3794ea15ec5324da79c6e3c9465d8f2b1ce6369c2c6901eaaf711d4abd58e58902120c2328452b1c70d0448a8f8504da53c2c70c1bb31be16a436a8ea4b1bf06ec2d558b38a2a62cac6ec3670a7605d40db8126b1b711a487d86d531b305cc7528570b1af0e9c65a58d582e2514ac69c6d306c20d8c5d8862ab1a33e6c49858cf92ce198cc3358cd93720fbac65c5b112dd54d6a9a8a66b01f0d9cc0758679742619a9fcc081073e0d2c15782ad27f20c64c03416b82d60dfac64c5bf1fde6312c63c449086e3e2ac62c6e508d214bc89f923cb187175c872548f8b8a523ac60d8b904e6098cc5b548fa36a14dca32948ea1c702041cc90e2b17f14e4b1758bd9dc244fac5dc6d506c658bac5cc37d070a05647c558b7804a3e2c1bf58b5841e082c2b858b3886a119423e50fb8dca11a487d539b86c24e6a959c6e508d24acac58c0810dca14bc23497f925d257a430a9770b15f0e7c98e58ad89ee5cc2c55c3c5261162a6c0186b4a647436499158a7a1761bb2306c44d0c1961bec3782eab14b2c64c51d235167142ee9b783cf217555b6304956cb143176c94b589f81fa541ac4ed2a72479) (q (ReplayFast.packedGroup 6 0x324606683df283209d41368c9120f244ac7029661199d369eca58fac9923506413680cd07be09cc131846931e60dfc9b883632a7a5a548e481771f161a4406783950156149c648847d0822369ab6dc967130956be28695ae992332444d35419a00e0df49cd9941232201e4a0c82af05560cc4982828eace751b4cc255af87be59caa0cc0790da6033415782ab06160a3c23493fb070e11f2152d4190bc23f1c06f82a4a833036c06782a4a00f50641318273200e520646f9930a00f50641398263019a401cad7829f29020dfc0a596db0f565c4446f84370aae49cc37e87fd0d723a948ac56dba832401c13195af053e52041bf814b325a14bc06683df053e10dc231855708f25fdc025867f249215c2b39d45b1ce5598667c98eb2cd1520636a83792eaa156423b9480ab5f56bc1bf99812e21401e066941904e6098cb30807f2b5e0dfc0a590072e22237c02d843724e659cc3fe50078a5e401c06683df28325984ad7837f0296098cc96807f086e118c23c804b32ae149ab30d41904e609b413180cd2b5e0dfc0a596612e22237c02d843724e61ff4067967381ba149ccb45661ae22237c21b805b323a118c23d97f5059a3f42ad7c379318e5d52ac6c97b04422552a0cc37d070a057cca5531b99d63852964c30b06a1463e1af969722fb587c93e512ba25605da83cc0db11de32d282fd87b06fd405633d95af05993f760668fad22660de447782ae872b0d7c7c58d9307293d7e06983511969354670d86110d164c6a57ec02b0c2e058c1bf96970d9e25e420b98ba943b0d3465a4979ace619d2477c0db019e0d423fec1c124f91eaeb4a908b077d0e5e1ef850d1d1625e4a3689b912a10a961a882a4872b1b4cb338f8a819b03341ca87ab30fa0e5c19b8081033e082c96488e720291eae1ca92270f56033406a8617005a0e54b4b92c90102598477087fd093a23bc7e883b90b5a45f433a47fd8f5603341af80d508c6636436f861725920e54b4b802d1dc21b5cb308fc304a600ac3fe95b9118e07041e183bf05620c4c7af83c5118602cc7ee802b0382118c4618081196a58c4af4831d09ee108c0cf856b15fa2bec4f18a1d1aa12bf6353862715f92bde57b857b15d523be1af80d508c66364016966123fa0e54b4b84630c2e1274b5892c9005a3b840158081072a0ab4b1888ef1f4241e43264f5f886a3cfc7af4fddaf5e5e04cc54a1da42e2874332866714512876c8685c914393f4630b96670cf6659420b84112fea11ea3d5c0cd326a1eac1ca924d019923be964833711de40523d5c7ab06f20334964992500561b7c8c9846304da033496499250c2e00b40408fdd1e7e104482f847a8f570334c8c8fd10d9e1b5406692c9324a185c04086df30ca3cfc20b8411093a12643d5505fafea3c0e16699648f571b3c36a96db0ade3e7c23d40cd872a489c1ca80cd070a65b41bf44bb893a6262066c4bb019a1b7cb1f40cd897662541ca8717019a0a7c20140cdb12a09d425d8263019a0de43d5905f04e6058c08b83c30592463c473910309051eae25d839530fa625413984bb04c603340b18395257a62f43d58f0328311eae38b87ab2b195066015871707fe621c2fd9053229a16e413f86789e0716bc78140cd8b6e50640668556b12b12ec36f8fd10daa1b3c3698361326258fcc4a807932f21b7c7e886d309761b541b099310d9e58fcc4a8079317112ee1ca84bb06fe62dccb6c273329565ae93d847ca0a340bc18b9050b2d3118c23c5667892a19ea25dc395244e12ea7eec6172ccd12eec5b82631fba00941398ee1097665a424e962ab2d33f7425d98b706f2098c0128617028e26d40bb84630ae25f4e8328ead0ce912ee7ee8147097646d40bb98b704c600942319987072a5a0c2b885dd093a452225dd8b704c63f74012846309760e541fd908b20a650742b856678cea19ec18a996cab3f098c13986df32dd55ee23284152b3d3d7e32a8f5f32d2130aa10c07f277255ea7eec4bb316e0de41318273072a3f74b30966702c63eb408b83c32842463c189996b00fe038423393a12fa615c2cc7c985163615f459d568fad1e261acc6d86720de259a8ecc49b23b1662e59894d316795e06a368b032a1627aab33d8b704c6599c37e97809fbb62dc139826309760de4136839508061bf4b3381631f5a31847ee8f03072a0feccc4c3c52bbd65debdf89869fbb058c01584030dfa65dccb58727331617842b883fb08ea11cc8a68fdd09926622cc5c0db25761a54cc4998d08ea662acc6c727099211cccc5d3a132c9662624f8678b30f62dc131827331e71b7c1bc996eaccf0e540a598f3325926d60d6918e897762dc25d89b5028e0d2414f846308fe120421a852701ba1394b335985965e4ac458d5983a1d22c12702ccc31cfe060470244bb897662dccc18de1022e046c1ca826d04ea44ac131827332c20a441a48337053e094cb9c846908ce03848c799870ace083c2ef8c651bc61814cc496eb319e66142838980b3133d3c31198671301661ec5b99831bc2045c19b83490976119c070918f257a11a47d1839504da09d48958fb50ced463e1ed94208a0f198433389eb165e5c9c55a44bbb16e660c6f08117072a09b413a912b04c609cccb08337053e1b7c23f848108a612cc25d850707ee508495e918f274219dacc2c9ed163a2cc44c396d11679) (ReplayFast.packedGroup 6 0x32dc33a84f30add118623d85f70add104e20b8461229101ee06681b7016621bc1369745258e649403d808107be18cc98e8cfd08ca5fb4cb38d4719763ac47918f25007a5ba203dc35319f201ecb30854280f71b5467e807b21f64ee2152d7ef05d5054e05981b719aa06dc96380b302a6649443784350da61b5479f842108c211948a44153816609b40a9816b868253ca0a9c1b7258e02ccc92826d2e8a21bc36986d5019a1c6497685c3093a19d40a9914901ba13cc0b585ac82a7020433a8691263a4b64b1840b3acea02cc15286df19ea06dc96382a5082602cc28f97d0816706dc05992c71e7e054cc9282630c2e3242059c1b732460a9437c81b7258e0a940599925005a12ea059c0cd07be06dc96380b30a0e33e42e6997d0dd62bec4f18d47011a28aca368a288a0f17340db92c7054a104c37c8a2504a6098c28384bbb24a4dcc01584ba8a0f1c842838afb15ee10a4312860715fb27a4559972716592bdebd98b1c8e43189c4678720944b06dc04085cd06fa0d841cb47218dd6505a2a1d669197e595c3038543266517360db82a5258e104c04098e5019a14842e687210c221b7c372957b08a64c1a390c37932511736040931d25920aaa209c15720bd0a96b9c82a4872f0abc39082aa82a70e141be81530daa1b3c3698afc854b0e5c0db8d0905490e5e1528397036e09d4139826304a603342e690bf010200ac30b8fdd2cd202046d3841332fa662c28386272886505a2e6c1b7054a09cc13190bf036e0204152827304c600ac30b8fdd072e0a94131827504e606dc04080cd07be430457b8da70b9a02040bc84630a723e7c664974f0dd62bec4f186651a8e02345124cc99ab233243748f590066436c3834da78c2e12746d38fd10cea0c5478145cd872e0a94131827504e606dc04080cd07be430457b85cd200e104e232847f08263e7a803c6eb0cce648485d990c9f3f0204c7293271f3e54a22e6cd59199253ec70f84630e121ca47ac84db0b992bde1cb81b701020a9413a827304c6094c06689a7217e27fc015861715ee3f764bc90311f57105c23f4af799f22bdc65f9661119d2bde23298e508fe13dc21192170c4e189433386bb15ee152c5754da78c22127480a4d0984e6098c79f8c910c2e42fa648c67b1f8219d2152c397036e0e141be815306c2020415282af05560ce41478c91316642fa648c37d06c2020415582af06720a3c369862d0d9e0e140a998e50d5a5cd2152c397036e0df436986cf0daa0e140a98afd19220334c91808106fa0d8436786d5070a054c6848453081e15bc2ba8f9f2e620a92684c08106fa0d8436786d5070a054c0669307054a649467fc4630add324636f9865093a649257ec6df1e7e61921cbc1b702ae5d141bf826306c664b421b9754836f033480381b7072e0d7c7e1969704e6058cbc6918f1d4a318457e8fc32d2e09cc131835f0f561b7c2fd851304fe65bc4ab4afd86be21bc7e1827515f931862d794ee923b2ca458a907713c90e5e0db90070df20e5c1369941263e46440278cdf00f25e34437978b0da61b3cc5d846908ce45249e78faa872f0e5c0db9007123a09d480381b7072e2bf648e827304c6147c38986df15fa1ae467a8453123f0a7c241491d8a3e65046849190872f0334803839704ea09cc648850d1b4e318448e891f199f261ca368984923f247c37592af311d247ebee86ea923b2474a36891e9923401c1cb827504e6098c06681b71b4e318467f83df199e1c9c6308c9126ea16bc2e9816b2f821932648c3df199e577c2b8895708e6337c2bb49578ae23ed4233914889eb41bc65f4397819a0e5c286900706fa464403c83851fba577cb924397a00e464403c83851fba31920dbd739283209cc13a826d04c6094c80380cd0dbe06dc1cb835f2d2e463c0b1961f03de046c1df83c3078a0ac427a996f19222464693998d12f6534ca8589731026255a648c3c50dda248440b8955121e25ec40d950b27ea0b64a41870689eb0e5c1af9007283209ccb4b961f077e0f140db80cd231e3a943d58c65053e31942b8847520f10e5ea0c8275200e09cc06683df072e32442868da70e12171427a82952dd650842b8897b08ea3a2227ac0cd200e50640db83971922143438485c504e6369c95f816b04e609d413684f52e4a0dfaa10d8cf3266252295fc0cd200e50641398c911b4e1434ca5837f2c3e577cc7644f582c65e3427a82ad196a3e5c06f96c906321454bfb92bf0cf113d619c834d21ca600c675846709ea11f4248910299230e5ca0c80cd07be06dc13a900704e65e04648829f1b4e3eb483cd3090d693eb623a95df0ae132466678fad06f259621cbc1b7283209b41318e1b059a3e5c95e80db2d92508415641b7a83209cc13a826d200e03341cb835f2d2e463c3d5816301b603740db8ea520c623bc1df83c52b3e41e434a8c912b5e65dca3696daab5f15c423a8f1d0dda261a648c57108ea3244bd7896728da5efa648cf4f1e3a3244a27cae7289e4c92acfc39706be567ca0c553d8436086456d4c919922199cca14c919cf6353c71d81cd29b10e5ea0c8275019a3244ad7953d072e61ec4c298958cc2261ac3dc6672fb93246a0c80cd07be09d4803827319220a54a9e8da72f023cb4b7598912f5f663ca36968eaf0359a4b2b857f2cd25984374553da83209cc8038da718c1)))) (q (q (ReplayFast.packedGroup 6 0x39c44dc8ae49b37366cb478919331e4abc33086812caa3e026d5c6ed31221baa41cc83933062d1241cc8391b56153e214854f262520e657288391579375602b804f19bd369e24b8fdb31c2015c8be4d9bace6662a2cccea50b3249f266ad45b264a2b82648c08d05b52286450818d0306320a450cc95030a3752437cd9b01c119f620d87188cb726bc4a293451529192e3728469317655720aec15d0c22012c1cc86e508d262ec32e8293070509d6308959a84a3040c13a415d80961b7c1bd83770c9605640ae8cd532dd0576450864b00960ddc1bd86111922094414d815d08ea4f320aec14702b2057436f886f2be909460a3815902ba1b7cc7282510516196c23f84530cfa105232dc4650049094606682a90cb6040c232825100493246325815900960ddc1bd86110dbe3244aa948a18c96051c0ac804b0736033436f85c10e021c6420d8025051663a2325c04b06ee1844ad5804b114201e432548a1809622846d342518c220a2c12882c72b993ab621b9710992318446484da7a60a015c025864b86ee18441cc86df0c95364e2a88d79939e2b24ac3896a9a1358a48df4cfd879e2af266ac61105165d4a667c103237e569c1a84cc995c20c945164a89945a2a2465ac3cf15c13246145912898f70a5cc254a8996864abc5704a2b93ce4d14570465b8cb60aa233ec61105163e5c32890310cf9196e1c3865a944b261c9578954943b563448749799af25b9463d491fa8b60fbc57048c7ae225672450c3772ab921be8c984528e430ce45d786ad206e19e21cbc01f072d192e7fc9552870b057ca404275ad3a0d420efd351005d06ae96c82ae829f06ac144825080f70f4c1e78a888097077c7e1807b0096053c1af826323fa5a5c45087ab3182118c2b88ebd04e90dfe66783cf12a909d675285c504ea01fc07082c9077a0f14384427584ea0b241de830d055909d6473848083bf012c37c807b3182033403d81df06fe05741be827304ea2284437814f009616ec231841b070a65c42b885c50e121736b3496612cae4b4c28643958ba619321c2d207015e3d4c1c243638d0226120efc07b3182008436786d5009616ec0ef83632cb617321b1c37904da0d8c0f6839503ce02bc06781c68c4f01fc9dc441b886a12542898cb0829f01ec36f814f06be106a0a7c6df029e0df4131827332dd053e372804b00f61b540ef814f0b9b01ecc6080213295077e8e585d33182105c2b7414f829e4f12025c04b06be01ecc6088a12d2e1eac30b81df0cea150c75684170ae1150e0da85b50a7a12742d5450788c615c2230c0df29a1077eb9c804b00f60d7cc6081df0d161a3c2308ceb035a0f0c33885070b824422283c04b06be21bc7e1807b03be1a2c347846119d606b41e186710d1a5104c608273015e07a437e8507081e62d2283c68f0c2e141c3568cb508ea5ac2283c91f0d7112ee9de8ac888c301fc50e41df80f6012cb4b835f019a1b7c38c81df01660d7c36f841bb182185c7e1827304c632e20efc3bf03be1c02059d14d06365342025c07b3182012c03d80b32bce0084015802d27fe185c33a8e15093a106c437826d06820afc67e828f054d106e05782cd2d36036cbfb96a28167012c9ff846301650e160688cb48167012c30b867508221264059847882030404293404b80f66304231804a81ab154499d854a809701ec06a804b070a5934c6086171b26599a1c2c43531810356b9c80d482d70344069869481ab01ec87180d502d506de240997b055d05ae03d91fb009605ac0db807908c20e1413182750836114a230c07b00965a0cb5898c08837185c4bc41b7819a01ec8fd86df08fe1204c978387055a0abc18c8275196a114c32898bb082905ae066807b23f6012c33f816b00f23d4c0db842308ee0e141298275052a114c20d8ca30e0d106e06683df29ba106c7ad8f5d1ec643cc6ac441bacc2106a1c2c07b070a0df40a386d50d9e58ba20cc30f06a106de20c847882d703340258481036e0e1cbfa816b055e4aec325867a8837189c67c441989ce02ca0dbd2991ebe1a52025c07b0096630420895e882a7500c2bc404b80960356ca6886e80971b7c336807b318265349a8837f06fa09d420880d50dca054c23c80cd070e63042089863005a0f7c347828f196a012cb758ca31f59054e276869501b6127489590650ae1050eb34870681ab10440a940b38a4e01fc23f407b80f606dc06a80b327fe118403d81b701aa0d7c36f841b00f606dc06a84610832050c05996a7019a06dc03d88c7028602cc06a8461081e1b7c963835f2d2e00ac32a91bd0c9e12ec26184f10ffa036c28a86948977418c03587fc88c302cc03d81b7327a03521b0c705277a59520a1c0b3036e4b1c79f40b380f606dc06a8463036e02cc03d92c7028505ae32d83870559050e04080d5005600b41af80cd02861ff48e5903108fd02ce0db807b01aa118c05981b7010201ec06a802d06be120423f850f08223b7c8fe82ad028643920a9c6e32c3902ce03d81b701aa00b41af80b323fa231c06681532fea0204156810306a1054e03d81b701aa0204b18414388c66362059c1b7028601ee059886f0da65174059886f0d9e1bdc0db92c702a601ecc9280810a2610d4231847a80f702cc136816b036e054c04080b310de0d8436986cf0daa4b1c36f9925097601ec20984610822) (q (ReplayFast.packedGroup 6 0xe340a583ef07da03cc827870702bb18ec311414b82ba1c1c31d8e8a8287053c0a196610dd5050e1ef86ed2646050c3758663319a2b5c7cd89508287516c68d986d0b0228844ed808d15e9049e03c80cd0166012c1cd8399024e463428a821f0286124c0a5914f1fb6051c21184450c0e3e2cb0883828287012c1cd81270166463410f80cd073201e42e6851502861c2433f951f2ca9087e093804b073246341c2415faa7a057411289e08297057c29b97e0828f2c644c241278166354403cc1270dbe01e405993fd019a5554025839906be1eac0a581470c2e118c2b88ea52fa5051e03c814707a1056659b89812bae2b820a5c35f016603340a5868f29be0b2c33880b3019a14542e08cb1088a10d40a3995082974ffc2e08147043e64fc0f340799d0e098c059868f00f203341af94df059602cc025814b043e0a8414e923d33021bf446386b931ba600a03cc079043e09cc059804b053a437412980cd02b20e641cd839484e7012c1cd80cd016601e410f829d21ba09cc129826306be1a3ca6f8671059619fc0ac83990a2a44bc37e86550982108c21a962922020dfccc6836086ff1bb425d80d52ac901e6059804b07325e3403c886721ba147c1519939090501e602583992f1a0e6c066835f0166098c34794df05961a3433f860106fe5e1c3838361078a608c8808ceb3006439403c810486ff012c066837b0166098c1af868f29be19c40ac8f850cfe0e6428a837f2ace130c02b961f295e0efa300c04b073205641c2437f85521ae4393980a846708cc4c042639d0e0564066804b073202cc1cd802306fe094c1bd826304e60a74bfb86b50a2a0e5446f8558872b0e146bc8cd50c0210a406a91a1331d0dfe02580cd01660d7c1cc821f02960e5403c943d2c3e11d493e98b5077d052e066804b07320d7c3d5814b06fd180667e8600872b087c0ac835f00960e649cd91fd05520c74bc680b3073603341ca99390166008c066804b07360e641af8159043e4e6c8fe82a9063a0e54af387ab0dbe120c27b850f0e42468c75285c31f6a608c33a83c5090a0e146bc891f0c0210a4255460195f2270c7f68abc872b008c28a8d0d0d62587c37e83bf1b4e0f141c283ed2caa1c221c2d98d0dd908ce65a8a2a82bf4dbc570415d92aa54f44de41598166053e345827481673a1c0ae80cd00960e6c1cc80b3072a057c0ac826d10e6053c119944e829f09b4996814e846708ccbc889452b0e26ba119cae532b62a520afc39501660574066860104da21cc33e414f84660ddc0af838501b23874161814e8cfb19f43fe87b720de2abca16995f1d291ff64f48ab315c650b474a81a5165919f695b867d24825e44556467da4822b72300c15d072a02cc066804b073219f430087b7079e41bc4bf91fb268a27923dbd9210dd519f6066804b0732057405992b70c0332fc300898315662b8c1f786ed06ba3f9a300d2410f6d0e56059815d019a012c1cd860104da0e5433e966928da2b9cbc88ab68cfb2b94bc88ab4872b0574025839b07320e541cd83990cfa1baa1cad2b7072a1baa300c04b073602cc0ae80cd0c020566b348a8902b21c1ca368a3315ce2adcb7196a90c76233a1cac3950cfb1ff4bee43958cce333a059c35f024e02cc1ca90b3243210dc22482631f1d0e5609380cd123a012c1cd839906be1eac0ae8a8910720564330898715ce4c941e78707072a18ec10f83930542060c6434395819a012c1cd81270166555448e8a29151220e40ae81590cc22cc429586df0252051c33e954115f505665728b450a3628c20a3c35f009603341bd8159028e009406c839490730334025839b024e24741cc835f0f5605745148839043e0a844bc4839819a012c1cd812701662474544835f02ba1b7c094837b02b2051c06c8395004a19f441c4a29942e2c7428d8ac88cfb19f47cc491d824e1806066804b073605741cc86eb0c0261ec33387fda4a22bda300c6010f6e199492897dc8f6f28a459f851b15b9180657b8b13277e2b0a1e8c21f04e6098c1af80cd1bc242a40d8962924fa02bc1e8412786be033413682c5211e0cc4a6f40b38166049c0a5c0cd00960e641af87ab0296087c931980f086e37820a5c7b70b620d7c02580cd06f6052c06c91bb1d5a0e5689482cb0512537a093c0b300960e6c066815d07320d7c3d5837f043e09cc13194810e321b7c8cd88df0542156c2ac99811bc2637409395c30d9632dc23385710c0212021bfc35f02961ff4752981b0596141cb8840b3819a012c1cc835f0f5605741cd80b3043e0a846308395123a0dfc5448979163219844f6958715cd2c66572958713d525e64bc837e872b087c1398263019a012c1cc835f0f5616bcc078394923b1bac48e906f30f6199c9288b18923b342448e97dc9a131994667c97d24a22c4a630cdab06fe25e4544944f0cc22cec5728957aa0227aa3d5d695236d02ce1af815d00960e64066837b0f565e340598d09199e01e40b1961f24fa03747528c61093e255a667cff923fa333c1544d0980960d7c1cc80cd0a263754b0f927d1d4a17ea059c04b019a0d7c1cc80b30546333e6678d09077e587c02b848281670334025839b0dbe1c641cc815d025236ac5448d7906be3fe48fe837b055201e403f961f24fa0efc06e8ea5078a02cc6cd806b0a4e20e457d84291d625a3c6c94eb18cc2) (ReplayFast.packedGroup 6 0x246e1cf804b241a62c4bed490992e227946bc85812f9a256c48d89092c1261626cdc6ed072e483449c86a700963f7492d867f0a5e25c46bc85810e0a55342e498ca9af325d497f89da92e324bc2c08a74927325c43538939073e28bc7ac49718dda1bac3538971320228be29790f9326e047caae49718cc6199c025920d12e25f6c4c7d51b145d25c6025839707d23f7492d867f0e0a17146ea898f0b022ee44b8498f8096263c4bb92ff14ed262e12c86228d4f012c1cb920d0dce3ed41cf8fe70d4e1bac3768e371b36020433282af25f65d3c09495a304ea262c0924939867a53ca353cfe71f6a0e7c35386eb0cce0204157833d2a3624e2374c39f067a4c72353cfe71f6a0e7c025920d0d4e5f6c333931d14d2297419e8429315a3d7a353cfe7072e3ed41cf86e9009635e498e831d294a1a9c34084f72e6254d27f3cfb51fbb0e7c1a5931c9f6b0e5c9068fb531ea1baa7e8d7bf0dd93ed61cb920d0dd6496c34598cf0dd93eb634e9704872f012c1cb8fad0e2e0e7cbb1959309ca020415582af3142431a7d6cf3f241a1bac1cb8f9f8b6e48f4c8f812925f65f6a1cbc3971f3e3cfc90686eb10be4bec4978a652fb6267c372907714da11a42e995249f3f3e7c1cbc39f072e2526040924d12924c1a7cfcf3f0dd6199c4b492fb1f03199cc858a6880cf0f140334f5f9346297490b89fa93cb25fc4f292ff14fd3d6619e9479321e0baa1cbc04b0102565cc7c839702d13cfe1a590dc9e674bec5324065803e0192684c7131a1117fe38b85fe9e4b185cb33405b8a66016a443d85f110d3c0e025903a9d7b012cb8d4eb1819e625a756c04b22793a2e37e8402937303d4c20481f88125cfa409c3e913711fce1da881e8fe3204c3f987f09d0f037cc1f4de181a64a6a6edc5c52f891e4607787909bb303ec8874dd58b623ccc9344d9b9b362cd26a6d08f1a7251f40518d4d1f7660dc36980d90362490a437c5bb2d6621ba6d5c2b12e0509b616297f1119e09b400e802124c6369c36994e12485369e3ea9837093d366e91a8b149a9b0b1440783c12dbe13b46a64d93858a483cc0d93b932c935e653c940d14d131fe13a869325a2176c63f4d278e2a4702596cae71f762cb2686c52100fa0412684c51f0b5e50a267ec1b119e1339e2dd80cf035a1dec0f4409381d6024a471c67f11c533562979340999f182c33d987f2ddd32d6bab96ee990b1b4485e8ee698ff239cb0b4c6182d2068259cc5bf02b607b2596d693163361345444ae78b764ce2236ccb9005e1b542368578951316ecb2296a294570b2c8804a29867a4e62225c44b087242a24f4c2cb1f1d25e68da947d0b6a47648e990cd057e0baa4a4d8f9305924e650a9475132522660b98898923f0694538491d858a376a48ac2f907d65b4a467d7f100a634e2463c20901c121ce37290fe90cf1c5cc2948398b5e169a414c68b0045206eb77923f059a037c39e47fd819e56f23dbc2c31bb51e2e2b4847a8e431244070467d8b6a06cc3f7465b80a2481a32ac5811bb1192e2bf893c8c030ac42429178897f034419a831330de0bb425f86b68b9b239c301437d8da219d2133c78b06fa099ccb0450db00651aa284cb3713ce0884570410188f211fc270810089eb2c442148af8898714247db44bb858a157a1e8d351098d077e0ef8654875b0c74a76436386c6261a1cdc4470c610e662119256872b285c576808d139d0e164148c8487070b0c152437f962e15f459b43618cee19e430b849e84e700bc77081150ae509b6bf8804f1a71098e6758676844f00bc24e9056828f13cc8a441438d0256b2093c40732e9033674a81431f1102cec9086670cca2b7203cc5811671012e743804b01665e2c093404b819a012c03c8147073659a467c80b31aa213d20a3c0b3024e051c10fc71307da540c383414780f202cc025839b019a051c54a835d043e339c48a421f824e02cca938147019a012c1cd89bd15c201e454a80b3024e3544572972715a616bc1ae87092632171429493c2828f02cc093978b019a02cc03c81271aa2051c011815d8cfe5e620a3ca8f20de2a42093c04b0736033403c8399028e02cc09389150562012c1cd80cd00f2057410f8aab1f122b6a10fc0cd00f202cc09389150562057410f86ed1f12089a119c18307dd089e09380790166012c1cc893d0afe089c54c421f9e0e2a320aec04b073601e40ae80b3024e245415880cd0732087c7c48232844f053c8fd918d31c5087e7838a9482bb049c0598915068209b4178804b0736033403c839902ba1bb485d80b300960e64066894923f6192cc71415d868202a437685810af6145435a8671220e252469394631271049e025839b019a01e41cc8127028f051c0acc3cf18fd051eb348f9b0a19049e093804b0736033403c80b30732051c11391fb123205640a7998f043e2aac0ae8ada843f42ec10f422780960e6c0a380cd00f2049c05983991aa2089c5558adb166e2cec513815d8c0e1c1cb7196a902b9089e10f823306ba0fbc38383ed044a089c10b972d05f6206c40b8747071e44b48ae42339fe2251210fca9529a62b4c38485b50b8a4d0a0a5c5c1092e5b1c8e94147824e012c03c80b30732354437691fb3319050e15881a320d1049e025839b019a01e41ef80b30d2e0e6409381432cd208cc32d835d075a0ac470d81470c0e))) (q (ReplayFast.packedGroup 6 0x8760d292ea842704dc1b840b380961bac22288290166087c2fc821d042654144e642138cc6199c418951b10a2214c1094831aa36264a10ec5f90dd6199c2228663043917e637584450166198c3338829043e2944571951b1412033616289cd019a163a222c14f0889124e12c82d8888b02cc37586631052087c2fc84450a32124c1e790d30cc60e7433388d70425124e4ea948713b9111628a85b3092e1a4c2498fdb0982111406896291ba228aca6f45f98cc6087c52785152d92546c50382c5139a2644066cf2513b502ce47a891f0dd620a4333821f0bf202cc30880cd12d2198c33388891116084a066ca932e4e0f4c56892e50f3502ce41488f50dd6198c333821f0c3602cc55980cd106123d60a78829043e1bac30d85f9123e198c3739661134223d428c898f0cc65c9c8698b20931f2a84a698aa691eb198c24b910711ea033454e9235154d23d64c788f49343198c5489727159e125c8838ac52a5648d4503978b15ad17e648f86eb0c36199c10f85f913c626b44b4c66731fa46344b48fc88bf3198c2fc8519029e27544d5951313b917e633184971dbe441c4e586ed0af617e44ee491f843e20a437586670cc6268448f861b13be198c28c814f0dce598453794d314ed277e3318667123e125c76f91070dda17e4a9a49a19346053c4d049db86ce4ae248fca511482033448f8e94939b0b148478d391e4a029c6e890cf08c237624e4c35304a6256a4dfc2c51e4a5b7c90583c12056465a4c8c2c529bd263e38980a093170b2c86749498a5245ba47ac4972eb920a6025821f231a20a2418c6670cc62bf2414c21f0dd620a4418991511ea199c10f86ed31fa5efa47ac6630cce6292418c715068a44ba414c21f106246343758667043e20a47e898fd10d7198c333898f2c5920c6c8a821e905354bc10f40a18b66125c03586c70d8a16948f9939704121a3c67590b501411fc63d990f68d27125c3ea880f0da21fc230ec2c5241660dc93f8fba843f186c10f458f858a216c34994de890f1a2cb70421f8096087a1cbcf9d08fd0d6e1b683730d7a04a41cc8624843f0064a82835b07d21bac10f898b0c39087e1ad86eb0cce41bc10f821d843a268a10fc019043e26841ce886b0425087e389821e86b70d6c1c1d50500310d6e37586630cce0d6c5288a4f1052262a1adc6eb06b6198c33383832c5a29e437689090af60e7cc588a6887075c7453b93f931a10d6e3758f3f2c5a0d6c47a839f12910d6e7cf8f80843f4c0c345945883af015409ad15502c1008e36e852f33025fe43728fbf25d200ba00cc04b003248340118a5b072e48340118019157204d457a923515d24bec9b781290b9249a4578413580960064906802314b648340118019137e4bec094813725f22ba2095c485056219ea00cc04b0256075c10f801906b609b4011920d072e0e0c67c8fed02690d6e00c8023241a0e0c1ad950114410d6e37690bb06b6235497f932520e649149b793bd063e3d621c1d8a713b504d697f826d004648345528975026a5c9c58f421f83ae00640118397241a5a1499241d782560064aac920d03ae1baa095c12b241a008c00c821f32260d54376930121762c2a10fc12b241a008cc8d412ba41a008c00c86eb0256075c10f9475162a19946bc8b1283af087c6bc97da8257267c4e4812b1af2278a095c83110661a5cbc589910dda0f3c923932525f60fb438385490e120bec16b89b90961006602589df139a0e5c906802313ca2b5400c826d151e04ac09ac26d0a5e16c493492731d4e3c2c0a28383206104aea898acc80334834011839713ca2b544ef89b7149a273450286eb25f629341aa808d02f2227409481350256495c9348423159a1bb4a849217090e13ec2f5924715be075c12a814f0b1e006431b8adc93cb48341cb8023149a55644e649df872e483401189b7149a4bfc4a749cd809648341cb8023136e2b0c4e0d475149926ee78592dc92b7482c7fb908e91bb19d4459c58b0aed095e1588f86843f0f3c10f4023872e095c01186eb0cce198c55d89c1116a22cc1094023872e008c12b804b0dd618744ad88dd1376546ca808667132609b4bc889ac93770e5c4e6861c91bb199c33188dd11c2084c4ef495b872e012c333920d0c3a02cc56c89bb0c220d5491a92fd158e254c4ad85b125aa14bcacd90fb20c9187633186671c6d095e3758397004648344c583550dda546c97d8129248e187412b93f30a8a27941e790731fb24ef41f780f31f992796a8d8663029e1b9c5628ad7140e49a4c348acf2cc2534a4c5c66300961a5c376898b2176267443088650425262e0a78a4e8047008c02589e50dd6199c52e8667138251d44c58aea93cb279402586eb072e366c2db895b0cce0e5c3198e379346294410ec87510e2084e99283cf07da084c10e87070e120bec26f8eaa9b37199c6cd89cd8cce1bb471b8ac7139a2314839936f25fe49149de835b264a0bec7acc4df27c938de214944b0a8a4fcc30e92469b3729446bcd51d04e92796025920d0dce1bac33397db13c651d457b898b8b6e256e1aa954d0a52602492340238a3e008c33f99590e0924e61e294d29237036c1898262921328bcbdf46a78c0e262a1cbc39728f23d648ed84692f3d0e5e37586ed072e483449c86a70096366c484839f12360204155828306aa4bec1c881292f71) (q (ReplayFast.packedGroup 6 0x79673482c90cfa346402a805103c90f762878d1a83cb0f740f281ad300665241a68d1a9cd339a433e8d1900aa01441ee467d8482469474084710cfa0b2422598b530052ec60c18185193519f67408f3d048246945d8958b1cd25a0437e8f9d0cfa1754b5b4e81a34a0904740844b257a3a3435a4e8184820f1490d93090d621ad437e865b03d139e67648cbb1e46351ca1d8f2e9cef3ba468c4e6984820b3495e97ac9a3309040258280940b490c36987d484af1af412b90a291eb16d424b88f5286e638436386d10bee2812649d1791d0e4aea439c34505da538ca358679096e627a3ecd53305b11e0623486e5227d0c162e985af20f50a562b385611f7d002690691a50c363a0414a80091ced0a5691f91a508224834b7782411d020164305861b1cfe2f2414a963310e651747cb42959f0a11c472c8e79060a18ec34c84d30d1219a43ed87e28013137473f800919260a5472c829f1cd245ec82387e2801318e400486690d361a647348e79052235ec72c8d191e89002631c84dd0fb21f743d3873308be00243c08e59052a0a4464991e51cd1397626684a32129326601a91ee990f03dc80790b9059e12847a94c7d876e4a3a63cd0350f4e136cc0e93de98e300e403897bb01da397225ac4b50e0131be6438c7918de32640c48c7c98df31e46378c709c170f3c4a648a19142382a6ebc2bf05dd31a663489fe992f4d4424f417d9b06325c0be8dd69e37139c34a4cc1998239f476a8f551e7603b47a24ee7af8e248274ec029003a0a02749cecd09b63b52738ce711d263a7434e8e6e9d57139c8a445cd8b6e173271ece3d12413a9e211925c9c7b257c0b296c1016238f44874e978c1665926f8c5b3092e37c2746c66f0ce259da43cc52b10f13a262e485ec9d0713a49294e5b949a08944974e37ad3a3a5a6cdc49d028e148268dcceb0d61336e242867a992b2c6c09b89ea9903285c09b89949673185c0d880d92572028c69c4b2d932a04bc49041a5834a29ca58cc1a520d52c4e2058f1a95fb2bac4e54af18b7e056cad88ee695d7056c2248ee688430cf40574413882612542104ae9a4423e3a571ca870cc22a1256acc951a36396c741943b1d192b3e37e83fe84ff15dc13f8fe8957701541404ab98892495a559c2c30a412a860518b38953b33ac2864a918daa3c2a4e5d85d208117560d989ca8297175428a814a93cb1a3ca6f49df892a10d4658486b8b8221aa0a5c0b30baa60148c6814a887710ec24a8cb09357186433b498fa15a427a0a5c14b0baa186c37586ed029e633a0a5c0810dda1bac2418435090202cc32686270baa5b24331814f13be052c017898f0cfe26ac6e88a90935719346408706931f193406c85d530b638544b482b12e1232041ef898f1d123e2456b49a18b820294a3b45d5816617544d080b30baa26ac4f2851300964e544c5c0a90b8223e44c581e893cb26ac05985d5123e111647c8141088917568c689ab0a261752313c5c1014a51c22eac9ab0baa1bb42fd86eb0bb62794308862693cb199c373861b30f615fc57b4627ab36189cad145d59356144c059864d135617ec48f85d50096170430d841b01022a7406c802f13ca09045158677245612e48a581e9219e336a4f2c9ab0c9a02cc48f841b0b8217ec2ea8081153a00bc06c922b1fd213bc55081e90412071cb9889e49543200c25c82a90516051a54ec14113aa066480981e69343016c47c89a102923e3c95c8a9985862132222c0d90a264e54b2e979b092e1112548c2cb29bd28ae1408241228d28869dc8274940b3edc33a867b013e4de22ebc1b10785175624b85d50bae3edc04f80e1307a1b4406c81b32e8d279606c8969229a20c24efc14131a9051e0a3867493571bac33389df1409264e24a802e92cf420c70f4909836238523fbc8f50da21fda435c91f13aa25a23dbd64d092a09e2326c04b00f114862da94650c9906de24a84350c2e56ea03cc07901661bac0db963f0d8e16ecc7f833d27ce61f43db86ed21f24d1a0dbc0b300f2279438b92d12c2e13942908ae7041226ac2e98b2c80f31bac33180b3036e01e438a91c12dc21a2c4c9886a80f306dc37586630cce186c3768079067a1ba41cf808104c209bc0cf98f907f60ab406c90ef205e5cc43ea927b302906de3758663016606dc38a95f72e3a4704435c9670dd906de37586630cce186c0db86ed00f3242403c97dc836f1bac30d89e501663fbc1cf808131f206840a680d910d611a4acd930721fa06da4f2c0b32c4654bc4f286eb0cce2816376918d2f7d2796c8a95f713bf02cc37586630cce186cac098fd31465eca4eed33f0c4527560d889cb8282079a4d6d6950ae526ae87384008827119420949a182b6578a28bc07f0a2d264e19e92109317045cb5a4969a7fe19dc165802e8e434ee4390491f829a578a263c6190c2e048485484c700ae4fc2263c6190c2e1b4c2e083bd024219cc26348f5892e58aa28bc09f0692145c08248d7b2a615fc2c08a628e4319dc33a82c90e411fde2e08497272e50dc0da98e10fed1956b1d8fba8c9719543258a9891133f2496d906a90df14842fc48518b7e14bcabe8f0b086e20c64c590a8901716fc0da880b02b656c49314829b18a24c23dbd11b2802079a15acae7056a17e410492d0856b2b9cc22886f11ce0ad22fccae71632071a222c2610f6d) (ReplayFast.packedGroup 6 0x89a642cc85165e012c5428cc5130a544c59d977b2b8a2c6a662cc85165e3294a8998ff16753216642940f163532165418cc50b6a321496d906c990b0d746428ca4998b15041ae8ca5192a32161b88c851e0d330e64a92fa9983108cb62941699771b6cb1f48e38b9252144718704994b28c40258a851946012c6398a8490c719fc4318f069947546c5a04c8585622a46129833d05d52a0e0258a84939753240f349bbae0e1c1a4b8d669029633e2409c3190c8f3e14cb243f58b425ca21cdc4e52efd0a264978cd912650196032864705120e6c1d28ca307e91afe53c866114e90fd60258ca507ea293cc938a8287eb012c14183f48c5f29343308a5087eb0fd43308a5114d23f641e783ef0d7e57cc1c9439b80ca012c323897114a62a149df8a868513012c323897105260e6c31780651f0a204c2df828913962a448fe48139f0a012c409828985120924a6f48138dc63f8c37e91fd0daa0d9c4dd462f8c8e25c40328293009618bc64283a5110e4a0c6528cbb149e204c9924cbb9976294467993249977198467c946c990b012c1cdc39b15c518be32389710526012c65d8ae3088e32143174cbb853616fc36e86e30a5e660491e900315d65a42652c92f126219844994647aa32191a634cc691141191e4b88065052e0a6c141804b150a328c5408607194a32ec66086b5090219fc22a86469983012c4d28a530a3e540453d4cbb80963fbc1d34ca5809625c414b8ca52222145453d86b50cfe012c38285c50b92435c5394ca5809625c46518a8114be5f64025897100ca294c14b93bd0cfe1ad427b84ab090a3e1433c4ca38526483264dd2af12212b8e5718a8095ab293c498822514ed25c602586e700ca0a5c14986eb241a5f6c1d3897114fa02ccc028fef320925c6025920d31ce5f6c33190dd14ea25c4a8e86b492e3145400c8fef246a29921faca4d277e29fa032c29300ca1934906897080cb0a4c14b83a10096019456a83f49907007cbbc4ad5ae262b8c9068a8087eb012c1d083f513fa01941cf89351f0a0fa414b829b0526329456a8c9b19464eb477b8c831bed328e7888c831bf9326e75a8de919070f4cb4a83c114850fd67c2829705260baa032c3c505060e4c1cf90ef0052418400f83a1009624d414d83f500ca111c0b38c6e87eb012c1d0839f126a0fd418b83c51f0a0a5c14d8293050625c41c6804b00f20fa41ae8a4307b60bac4fe8ad532922b8a56acad5030232924b8c3a100962a04375804b0c9a0e7c14b97db21ba25c43764ad59936395c73793ad1ccd27fe373864d074d2476043919c919f03b484390a087cf3ee41f347ef88aa1fbc14c829f19523acc76b937f1ead1fbe662863919851ebe205848a8e8332044fe46ab8cfa18b2325c1470b49077e017841503bd130e9eb84c31f8d18761078ba28647137c17d81f70646455a228c4510c6107ee3059473058a483c3ea997f219e3744bf1861d0b1d07963059367058a18c448e879b119d069e129920c80f71c343594009858e320ca53807b0aee5ca424f91a5241a034c06e84ed00b2333c68d86b5049e4af4170829f2586079438a82911a8a5c3c14e8ea126e2065c0048e791982382c2f48f4c80f70b1c35586b50cda18b4345807b047e59fa03dc2c70d561ad4336862b088e0b1c64186ab31061ad433f94a70ce21ae4386866d0c5613b4345862d00b2433c34787af034e07ec21186fd090a5174132988926e617542d385c50e1627fc03d89a683f70e9c0fd8f29197e3d3c769863d2cc60ab20fdc64b0e0d069e316862b00b2433c35c870d0dfa379413d8de331a609ac3f785a721825f042b5856701c21204bff80e300fa0dec0fd81a70e8237e432596f91c02397cbca41a79e123ca47758d4f1cf6069c71d47af858e1aac35a94a70cda320ca0187af28ca06e456a8cea80f7542403d4ad58c5a517403f90c102091ebec44862c8d574834355859b0f5e4af436d902b2ddd1ebe90686ab0b36320ca0194a70f5d26264808911235a249a3d7d4ef31111aae305862d0c160b1c36d8cc7205637cc355464b87a6192c4c48ad48d570b1c66386ab294e1b6c9b48ca30c5601646a2865b04a60c74a2e829f053a1ebc4ff89a7235a01ea3d7c69719763cac6a38f270f5e3ca2663d4a70c16469433b80591a8a4af2651c5df09d64392641c2c70e261ae435884ed0cda18ac316873d00b2320c2d785a128fd320ec61883904ca4dca163c4e10c1648348d2873d082201646418cc7058e469490680590c16328a663cde51bc5328e6518dd11941328e36d826526ed32861219186858f469464182c709c25c3439e4c838c16469490682c704ca11c436684e10e7a444c64185a70dfa604cc0181750ae1320e08e857095ab0f4c4a242c79d1a43b427091a50e7a1684906860b0b3a171427b86db08e211dc918851f0a46600c67582630622604c16393310592546438a911303ca4c8c56a856b2c9d2b5608381fb15aa056465185ec95ab228456a8f651e26333470692cd0ead2b5656a8c8302de1d7c3ae87b10e5e42846638ccb19424612641cc831c1237b467b8f449d1b13848d285df0e793a1607880ed1d093a1e08a84151fe93a060f681e9022e5d42734c5750ae214dc7e34cf3a9b2086ca448ad89343386c3729721048e26840a58cf2934314c457e467d83ca14544d092331a31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b442f590ab031a1cac39787330e6e1dcc3e193d91c461674765876b09421294666476b95063b4407180cf27aa024427f8d95099a2cea2cec04d194e3b4c01990ab0e661f0c395873715063b442f58027019e12a48b88e5d27aa2d02026ced3004e2a0c76880e3019e03e46968e590bd6167476584a9009a07240e881cd1b2a388c5728ea11d9e162c26687f12811013607c8d2d15063b442ce8ecb095201347668ed31cb217ac01380e322e21cec39f87730f8613fc063916703061d9e2b48dea8b3b0134117c4731d99013607c8d2d0106396407f8ec51da6009c5418ed101c62fcc67b8ecb009a351c25084a51d9e10442ce976b07ea162c71181cd03e208bc0d48107022217d42b58dea845f133c03185eb0ed61d9c3b087c30e8e1db4aee8321045d351e5418ed1099e3964769802723161ef43dd90430f6a1cdc8ad8ccb81f234b472c93d51b2a038c0678091199607240e6858b1a8b3a847114cf79cb203e46968a831da212a467b918a9a3713fc67bcfa72dfd33ce7118ccdaeda3b3a665c0e3019e4f54048938f16812d163d396fe804f009c5418ed11daa17a472c46838e961ce2013ced5004e3b345a28d2d1cb2020c0318a831da2134407181f70d0626e48228cc3194e03fc76287d18d3e3b5a341c68315063b4426887d1194e03fc76282f51d822e6c3de90430ce25bec76747d183ee2a0c76884d101c6034c66187bd0fa213fc25084a509523b3c765982f0e79330e03680cf0e5a467c4f5c17913d532b620584a52a9d1a0e76c8e5900c62a0c7688cad0d06424c3de868720864612656ce591db2020c5418ed11372325634c8ed6968b03ec07c82ac804f3b5464a80271d9e2d1469680fb19592d1676a8c95004e3b3c5a28ca701fe32b676282fb05ea2ace5598ed8968b009c76780c515063b4426880e3168a1ca439987cf0f8632b2652c1cd1c452d166528e58804f2a0c76884d1168a1ef43dd872d0f6a1cdc0138ec501f603fc6968e59194e329601990ab1da5009e5418ed105f20bd47648ec1194a34b40138ecb1c3e33062398ca6804f50248b8858b0b1a07240138e22994b03e46538e59226e5df40bc9121211636525a2ca831da2038c27f84a51a5a03ec5a28ec4992b2a0c7688ed509a22cbc69680f901f63b145a28ca71cb22a0c76880e3192a328e0c68ed2992b01743de87b90e5a0cec001807097372a0c5a28ed0965f2cbc72c4b45a01a3b5a597ced503ee020c5418ed109a2038c5a287e1278e1ee42c584ff094212945974b4580ba01fc6534b419b2a2cee5728ece965f15dc7674b0383a2409c9f14ae583920734711811727d52ad61698ab38ce23b02542c5e71da92a0e08196bc93d739646539121030e44cc6ca486d97361c02286c0a9266e27ac24b93971c3a19e436886d30d8a1b2c15f97470a1a454c17841eb90da07aa532c1b5058a2c0a518c04b14c927ae0d9853f2e8d255e130852091e70bc417580a315651576a378a868a1b1704b2e88f30b490eb611083f1075a527a199c04b150a0ccc2868cc286670ccc66b89568667255c2de8ca50666157455a8a311399255e4f58b3b06662b94286895693d73294bc585b70a1a157455a826d058a28c44f5860b01a25a74c374a3184a632945a0804b150a573c29988b78a6a4ae23ecd44b1d4e519a286c55d156a22dc1998ae50a1a2d1451883250fb22d040258a852c4e124c1f682b1078a551245bc8b715052c0eb979434950732545818a8308462cba541c8b7150632545818b2f8a1a2d1459d855d156a2cbc3ea8b3914092cbe24287e695071f645a0957d282d1f662868b450666325459d855d156a2b949b38a31064a1f64b77867f15062c0c27d86a49507143464a83330e323f7a3ecc2b10aba2ad41998ae50a1a2d149b38a31064a182c3ec450d95063304518850d0cfa4834651450d998228c464a8b3b0a1a2cbc2e48cc716820964382867f0cf20db4242932a998f48ccb46450d86d6157455a8333036a331c518972f0a19331e2ae8ab5036a16d4a8d8b41241a094c662d42b03cd33062ae8ab5196f5414c3448b7916e2a0a64aca83192a0ccc1e78ae4992b0dac64a8cb7168233045a2978b2c4e0db435e8625106a505a660c33315ca325465b8b4107da0c749578a310aba2ad466082c5211e428cb084cb786662b942dd855d156a4d4c5a292af26ce28c264ac33315ca60145a292af14620fb418e88f928d25b9a642c5bb11112c6e82a825307da53f48b14a91a99223e22aeca8320aa0ccc57283cb22c6094c2ae831d05620b441758a308abb0ccc83f8ae48a1b2a142da833315ca487490f81a32c162ad2199c333190a2ad42ae83d907b6329428698ab0ab926161a28ced2dc2139c7dd80fd3029157665297150667321455a8ca5130a0ccc90582c52dbe203c79283c109da3e8c8cb4333994a321455a898506660b14b6f880f09da05ac7d1986e86672d144c28ca515220ccc9f38b3b190a2ad415e9329160613ec1e081b5165e037c0688527077a1b4c36a80db00960fec20085e10dfa172417681dd196e15746e0839f2f422c6a548c985190a2ad4652920b058a1b4ccb24985990a2ad465283d9130a2d044f5c2c51d2d26166428ab507b232941628a9132ca1b4430286d30c32185c1e18b3900962a141aa89eb0c4a108c97f8371130a4d0464a4227837a) (q (ReplayFast.packedGroup 6 0x3b4c768854101c600042398e2f1d9a1fec7678897236a126c07096c90aa625744c14897893e5ca406e91330ae11fee07196fb0f5a1fc63cf87bb0b051f467698ed101c63b2c93984790aee3b3c25189590f7717ac72c45538aa65f2c4c045538cc6625220fc553083e3b3c76584090a82038c8dd91611a5a00fc253842d0f3a1e943d387332df6467c3dccecd0f6b11d4653441f9da6463400084e10a4e154c2a09273093e5a1c2bb802d00560084202841f0aae318c8b08d2d0dfa3b3427080e31dae11fcc0981391cb22dbc76a94452dfa08347118ec91bd607341e992868aa74634000855308e211dc21b8ed70f6a3e74270852702721ee4a0982051f411ee60f78ca71da60fd4711820d1cb237ac076997282731a5c766800101c233ac1798ed91952137409c47b588ee329c8c6800108e23b3476985550a823b3c3da8ed509ca149c0718bf32df61ec4399913723463b123dac40b01c62dbc72c4757a262388a2cecca70acf102c26a9387233d038e0718e588ac305940b0811b0aad1086bdf968e876f03acc128090859b5bfc76640e381c6159a0dfcb450f39062625490ae81c705e4b4a80e31b2a062476940e382f204548d381791946329c000804900960454ba8816101c616fc76a81bf08ee1104c428ed10bf617a42b7908b0d9e3b241df815907f610840f441bf822a05e46518ca70092012c0b0957d2ea1038e239957c812b012c0b2404d894a13fa013c04b02cd000606780011a5a03e44f580011a5a03e4653805d01f63b140268ed51cb207dc5418ed10bd206fc268802701c6033c1168ec1012a0b3c85089150e521cbc3998ec90ee61f0c63e82312126388c190911e845b01740fb84d12eee1cb48504095800234b407c8ca700ba03ec762804d1daa39640fb8a831da217a426880270da61b3c36a80e301a22fcc12682cd20020ed47118ec9010a0facbb34001809a3b5472c8a831da217a426880e3010608b427f87bb0f721efc39b8773076e560c0488001007a00cc19d8e9f194e0a7c762831f01290ede1db8d951cb206fc06781c9039a3512116ca831da212a41168eca876f2a0c768804d1daa39642f484d101c600ec0e8856b1d9608b4af58090845b06fc5418ed101a61284252873d1d9d06fe2c583b7037e388c1168d2d039a3962116c04d004e1b542c581bf282616b471183b7039239640e58d950232013cc18849d1f1506fe1db81c915063b440268ed509a2009c06781232ffa06fc76483bb04063b041168d2d01f203ec6538ec51cb254c42f483eb0ee627ac7ba422d804e0edc0e497fd1d92048c06781bf07763b040268ed504062a0c76884d101c608b476280ff194e017466193e0845b009c1db81c90246033c0df83bb1d82021cbfe8ec926fa013476a820315063b44071859d194e39642f4856107d607441188d9502f20124116459d95063b440268ed509a200ccc1543b79cb22a0c768804d1daa134401380e3019e17a40fb83b71bd617443eb87750456060c769456b895257ac8b84561809a3b540fb8a831da217a404184d101c61db43ba87c309fe1c0c2528ed91d9e19c49be8b2f0fc2018c76643b7823e07dc0bb85d102f21f5c3ba822a83ff04446f54127a03e388a026c02715063b441db8ecb024e158465397bb0e521cbc39987a7206a1dcc3e196ff1d9a15a47698deb009a44c47648e2303fe048c72c85eb222e39740e494451d9d158609383b71d96009c5418ed101c6033c07f80f90ac23b146968e591d9a020c25485691da637ac2f5805f03e62c0ca418d951db201242b587390e761d6c3e487732262160c81e8e230a8207248e894508ad7009c3678a831da22fcc8b891c7039207341698e231d825614a084127824e39642b08ecd0ad2159e76981831bd515861db8ecb01f234b401f8a831da212a4b7f87a90f6a1cdc6654127876e3b2c5418ed1194e15840938ecc8ac315a465543b795063b441db80c7099e13347668ecf0ad23b4c6f58473194e32ac72c8ca715063b442f583cd0e521cbc81a87730fda44c488b8107309e388a1e6d0a1194d0ede76983cd194e0edc0c68e58879b009c36786d5079a11cc2ba43cd804e1b3c36a811f0ad201f4b1743b7879a009c5418ed1194e39642f585611bd6047c2b491c91d9a015c69e87730f3e160c2a0856703e2388c1db83e08acf459c0e48563809605a22b0ce59009a1d7439790a0809b39640f9802715063b4407187ed22620014711929307d201321e6ce591d920f3465380ff07f63b4c1e68ca701fe3b141f582f903ea15846968a831da2033c2f5856302f206240c18d95226637aa2b1c083204a225c68687fa879b07d42b08d2d01062a0c76880e300ba00cc769804d21561ca41e687e08ac32a0c76880f901f6329c7628e5907d607d403b8ed2809b17ac0c690c32155009e5418ed1004e01345f984d3099e133476c8ecd1d9e15842b39348809b16746968ed3009a329c72c818d15063b442f580fb1d8a158c3e8928c8ac71fc47658e59009a329c0138a831da22fcc0028035006e365474f87571d9a40fc6f5856b0ac63a1a3abce59009a329c769802701c615a46f581f30ead1fc6769804d194e16746968e59031a2a0c76885eb01f63b14638872f0e661dcc3e18b9b018e3dd41f483eb2c523b223b5c4cd1d9d167672c804d194e00cc76980271506) (ReplayFast.packedGroup 6 0x8acb7b81f51daa3b2427291c511ee3b049d98ec48e77022c00285bb2989159e72c873b1da200140268ecb0ace022c2dd81c90bc6038c2fd81e9041211cc76684cf032246e46f5419183e640f40c8876c8e77013438ec4771d95159e07581c188ee3b42026c71d009a3b4a088c22b0f1e1dc2026c423000a01346f5811108ae070465344579c4600142f180e3233e1cbc3b98151a7b23962088c04d1bd6108c0e4800517e639640888ecd080e05442548ed10382329cafc81f98bee3b520e0d6c5004d054601f80e3056642bc6538541004d044672c804d1bd600fc0e480050bc6038c08884a101221cec3b9822b03ee1362088ce59007e072400285e301c6044404887350e761ecc3b9822b018e07dc76a934d23aa3b3a088c4a9094e3b440a88ece809b001446d803f0392038c08887ad0e7601348b880911d9a3b4425084a71d9e15dc2c581511c4607e462f415183924d3476a8e592bf21ed2088c1c9000a178c0718773207a3962026c407007e178c07196ff08ae5bec76880c709ba3b3c76c8e5923060b3c1c38ab51d8900160718151009a070476580050ace072408884a1096e34b401f82b3194e11d40138ecd1bd61d6404887390e6a1d6c63c91311daa500c7114759809a044400284b71a5a1c760738e588567467c07291ae822339640e08ecb02a20134002856709c20004293871d0f163b3420380631a5a039c76b803f01060724071847f004e37ac0f985712806388c0889131250e45943ac875f0e6e1ec4047927705662aca3c5cd2d0392038c23a85771da6329c2c5919f2bf21ca476a8761269a388c0f897730ecd1c7634b8567009a00140e08ecb17e6458478281dd059e396438091a31c4607c476b86a91d8a021476c80f305f64e0438e87b88acf001402680010ace12dc71c456782a2159c6538095810202522b3cd2d01c6467c39490350ace1d5e08a81170fa1159e0a89771058f012ca0d40059da60b1c6968151000a107c0a88005004e070423f8ca71d96072472c95f909b315a476a441f822a012cc1842c79dae05440028027038211fc6538ecb1d9e102402680e32362467c07284a70e5260cc9c587b3059e186c30f8e9f00aa346472c8ec1039a0b4c26c8e231d8a3b6410291c284030bcc07040059d9e07047658ed71da60014027804900aa34b46538e9f0c3e4e22002cdeb1d9e0704765804d01c6080423a8ecd2df61ea43d687370eba44c471180050392077472c8d2d007e039c9e8400581c6013423a8ecd2df61eb43ae91311c4607047658e5903e605bc00282c70942129c8ed8d2c858f5bec3d6879f0f521de40e08ecb0812038c868842f0b1602cc750858704122a12100cdeb1d9e0704765815101c6329c01c8201052a1ca481a91311c46067cb0f4295994e038c03a420183823b2c01c80e3039246c469681dd1cb2388c8b590aa838301340a880e300ae11dc2388ca71d9a07046f582011d9e159cb7d8d2d0f5a45cc3ae81dd0ead08066538ecd083e3b5c000841109c2114c29382c7316a04e20e0c04d00ae05440008115038212cc20884e101b2149c22982c7123646ca0e0cecf009a11dc6538e5901da11c47668ca701c65bec3d88733213d01367688ed30f76054472c804d004e25646f541918f4e40d422b801502dd01367688e5901ea070476a81911d96015c0718ca704021e2c6968295233e0f540cf8733041a1f0c5728ecf099a01323c5c0f501c6000471c856b894212e476784cd22e908066538ed11cb2070476a81911d9607241ea82011a590f5607a80e30066467c395872f0e6e1dcc04892a127b2128467942018392329c7698ed103ba388c0f8966a83833b4c7688151038207241008deb004e329c72c81f72cd508060e081c91da23b4c07182010ad6329c1ea903502de39640028fa48ad705b42e281911d9611cc2b843d581c603c48a141c182a2070498a8094852b0544071961f194a241a0e0c1911d96054408a829483233b4c768815101c6064476a85e509a239640e08deb004e329cbdd95f90e6607243e187f1212907060fb80f509a21794071878b0ba2162c0e08e23022244c483e875f03921f0c3f884fe8383038c08b856b0fe2070427f820729520f54764456b839207742b58d2c8f1703d407187cb0fae1efc3ba84ff112e40f20c8ce590846054448a8deb0f16009e08a80490322009a48ac915194e256604081f31da63b440a880e300960594ba881c9022e459cb658e22922b05b47688ed30bd603d40a880e300da5eec0cf872f0ee640f40e48094912f07243f847fb9f8a5bfa3f8c001094212a471c8d2c8fa31d5c6f5478f8e5a425a1bcc379283516162f392a92155107e07184bd096634b42b38ece852b012cc1641519da6107c768854101c600043c78151231a5ce471c8d2d1fd2118c95382950f3e1cbc8cf8ca708e649cc72c85eb0c1e1f4214ac0e317e6160c2c285e500320a5476a47d1a3b615dc6a48af9043e2bd23c7c41f231a1f4421b84470aaa015c76b8ed31da2150407180012e72225c3f88ecd0902133c02581611f9e041c08b8deb0ae2388c0fc87fb0f1e3b3c65485532e525f0467547f18002432469680e308e6329c8cf87f10e5d225eb9c841f231a1f442238ed71da63b4407188972b4639642f5897512ee198c4bd489782925ce420f918d0fa210dc22380571dae))) (q (ReplayFast.packedGroup 6 0x591c2294295aeae206a135c0051b2a07442f483d484cf4f8c6f54169800a36540e5810b01c63b4c0b491510e3a329a0e2c001206e13840028d950eca44540e28ec5175e0c3487841c5800a365408581f10eca06a42c58001206e067c76c80e301e608ac7698f9d1d9600146ca810b01c605448a885e70e9a3b543d385691d9a13748c4419f81c60c3c18d8ec502363b220b4c0051b2a07c48118ed101da3c847658f9d0b16407a0a8c1f1000a36540858deb02a2329c07691231e421d9476581a90b163e720a8c0051bd6365408580e308ee3b2c8a891690e99046e07990de82235c04adb9150812b0004281900d0d323b143ca8ed880b700146ca80e3041a08246f58e591c46072c81e404daf7642b472e4005800a01340a88ecb02d23b3402d8deb012a3b44b629415194e044426884d8812b054400280952d8a016c6f581511d963b4c0269415194e07e472c40958e561de40b48ecd02a23b2c0268005000211d4289851f194e38e476b86f9007234b404a8405082e119476784a7160210ba04ac1691d9a11d402d8deb022a2fcc04a86d50d9e3fd4155409582d23b34000804d000a144c71c8d2d0e5e1dcc396805b1bd6178c0718e5927b2388c2b4805b1bd600149d482f3022a08148f6804d23ae00040b48ecd1cb211d465385131c7234b4072808300ba3b542fe81f70e2e411416484df077a63bc76c405b82a23b2c071805b022e388c04a8ca7007245ac14a409580b600140a8811b102202520b1c4751d99016e0b68151009a00140e28e2300b60b34653405b9cb205447658ed3009a00142f180e3000201b40fc819f0e5e1dcc9ec8d2d009e402471c816302c2016cc958266838b0b1c76a8ed302da0544765804d000a178c0718e59059a329c0cf803903f21614397879f0b0615041358163038a453c173c05500310b3602496c50ac50b1e0b68151009a00147c69411102209ac0cf80490ac509ae0b2816300aa3f0a0fcc039215505a6002816902a25b120b4c04d02d234b40fc841f1bd507e60b681691a5a11540a88ecb000a038c5f985710ba6176c32485f71c461fec768416983f200140b485131da107e60fc8ecf09aa00040268e391a5a054476584a7007e101c76980050bc6038c8c487a90f5a1de43cf842f0166161a0fcc001009a38e46968455000a178c071826b1bd607e47498e59058e5e4c71142c7ad964f62135c1511d9601340719415194e467c39487a72e023b54b7a845683f3013476981511d9600142f180e323121eb43ae879f2262161c7118019022e0b1a0b4c1511d96013400285e3099e1fc40758d1a82a3013407181511d9a07e476891731a5a05a4767859d03f207020b4c1f91da211dc6538411096601348b98d2d00ae038c8cf87290e5e40d43cf82cd0a82114c906875704d605a2166ced3000a178c071858283f3054427b848102a207e404ac04d012907e676684cf009a00142f1800103f2104402d8ecf219234b40758cac83f315047668ed3099e13dc00285e301c6160c3e287c90f4e1ef4b7d8ecf0bf6174c27597290ed2128469680eb09fd0546660815108e23b420a8c2cd1a5a00cc03681f9000a178c071919f0e661f0c0a884a1094a3b3c274857705ce4a3434b83cd192a3b621e6c4f7081e178c0008ed7201a3b1418780e10bfe106495c82aa85cf13442e98ed482a3038c8cf87330f861cbc3b980e5009a00142f184ff09a2133476a8ecf288a054471142cd809a038c8b98ed108e6329c078898f059907e602680050bc600040fc8d2d1c7245cc0ff8ed0859b01348b98ed1000238e400285e301e2159a0ffc0e308e6329c078856a83f304546f581171c46038c239916d194d044602680050bc6038c3f897bb215a4252026c005009a34b40ff80e3079a3b2c0888ed11cb2077471181f10bc6072407a822b0ee21cb4bdd8ca70eea1f0c821876d0bf60b9c16681f90aee13fc2518ece85cf038c1e68ecb02223b440268d2d1cb2077471181f1000a178c0e480f504561dc439697bb194e1dbc3b1858b24e65dcc0138dea83f3134c2668ed903f23b3a0ffc0e3079a3b2c0888ed1009a34b472c81dd1c4607c400285e3039203d411587710e5a5eec65387750f861db425085fb276a13fc2698ed903f33ee43388ec923323b02088c3cd1d9601346968e5903ba388c0f880050392178c07181f9194e03b408841f988ea00147668513079a3b2c2038ed300c601346968e5903ba388c0f88085009e072400280e300022fcc05781f905ce4b0c2fb8e9f1d823b5402282392e022dbc3d485410e3e009c0ff41f98bc6038c5f98ec501e608ac3b890432e0207e21e6c04d1a5a39640ee8e2303e2072400283cd08e21cec3acc477194d1cee2f180e301da08ac3b887730e5a1cec84d8e9e8e771e0c5f98d7b05ca17dc7628ec11d2654c21e6c04d1a5a39640ee8e2303e2072400285e301c63b4407a822b0ee21cb41e68ed10e763b34267804d1a5a39640ee8e2303e200142f180e3039203d411587710f923b4c0c88deb004e15042c1473b998201346968e5903ba388c0f880050bc6038c0e48ed101ea3dca2b3c4a109721dac27f404d800a07242f1804d1d96159c6538e590e763b441eac0e501c6467c1ea872f1daa1dcc6d4473b8e76388c72c8567194e001476980e50392178c0718001233e1cac39787370ee6) (q (ReplayFast.packedGroup 6 0x25471181511daa07f40028d95021604e46968ed301c615248a8874d0eaa1d843e681a90b16127c25b83d51da1049e09c8d2d033e011c0a88ed5012a388c76980051b2a038c00080ad096e12e47688ecb0bca15242c180051b2a042c07187c7203606248a84111827234b40cf80471da600146ca80011d9a044405684a1096e12e476881271d9504460a88ed51da63b340028d95012a388c08581391a5a038c0e48111058e3b2a0cfc1511daa12141354151800a365404a8e2302a206260e58e5882a304e46968189097205447654189800a365427580951c4604e469681890042011c24f8ca70b16407c72c4189833e3b2c09c8d2d000202b40e481519cb200146ca8ed3012a388c08580e322a21d440f88f951da206241068150833f04e41638d2c82d337441e14127837e5bca078c01d06ce490c0554095827234b400081691da2025476a84eb0b42082407082f301e20724a2281c3003a048c05680ab2416128416788fb061a3b6476284d31f5903c60b48ed11da604e469680951daa13ac2d087691d9600146ca8549008603c46f58e590bd661e2078c0951daa001408e91c9027234b404a8ed52dea39642d09013023a13ac3b48ecb0412000407081691da23b4c02380f10942049c164883111f63852093c0051b2a15240218405082e10b476687a10f7a462a078c1391a5a3b4c0b48ed1012a3b5472c85eb0b4213ac3b48ecb000a36542a480e32e524d342028fcb1d9902560b48ed1027234b47698485000a365407185e5012a03c472c81f7038a03d411587710eea1d6c3e487c329ae37ac102811d03723b2c25c9093024e00040cf80e0837303d42f280e303ee08ac3ba87c30ee21f243a8876d090a00146ca80012042424c005800d024e080419d40f1827234b424281691da2025476985e509a200146ca80e30392476c25084b91d96010c2a480f109fe1ef43d087c9086602cc2c440f182d23b4407a8e58812b329c078809482d304e4696848500022fcc25b81691daa06e40e491db04d7329c04a80ed1cb106e60dc85a317e6000409c8d2d02d23b5425b8ed304d632cc8ed91731cb2329cafc8eca84d706e42cd800524d22fcc00081391a5a05a476a84b709c23b4c2428d95206e09ac8ed91732a0e329c04a8ecb003203bc2a489cf1d8a52fc71392d884d706e45f98001027234b40b48ed5096e3b4c24294651cb207dc0e2819f194e03b404a419f85e6011c7a9802f059e0afc11a8e1d1d820adcb20819e838b179c0028d9501c6101420884171d963b342a48fca83732fcc00081391a5a05a476a84b709c23b4c0028d9501c61da42bb849f1d963b3420298551cb105a625b85a104120fd401580210c2e071c057920f0bee419209cced3000a3654045803b1cb2039c0e8813901d63b540b48e230b423e747658549037237ac9ae85e3280506e6b7a91df280505a672c81391daa00146ca81d101d63b4c08581f102a208340c48751204205a4765876f1f3a1d8cc3941898ee2071209cc485027200146ca8ed301c6039c0fb81d10bce03ac11584770ee23b2c821970102c504e665380e5012b3b4c76780051b2a329c01a80e302723b442f284d100e24a34397879f024e02540dc41278bca3b3c07184ed1db21a643758586812b3b4c09c8ed10bca329c26880e3000a365401a80710e661f0c27f84a10e7a162c6538ed31da200146ca80e3006a01c4394903529ae37ac09387330f8617942688481012a3b5a093c0051b2a08140938e588273171476980051b2a329c01a80e3000213840c4826b0a4e01c439487a7206a535c6f582b308e23b347498ed7027211740f7820b19521d14764867126f90ace76980051b2a038c76585492e023b342bb92691cb206842f3896284d700146ca803501c6128425b8d2d0566074472c41898bc63b4c0028d95194e00d407180710e521cbc81a87cf0f3e535c6f5818903734a5476541898bc6329c7ce858b0b8a00146ca803501c6000476b84711d9a3a4c86d85d11db2080c88c8ec8816f03ac3ac80eb000a365401d80e300da0acc8cf8fbd09421ca4395872f0f4e406c3b990671d8a0b3c0028d9501c6579405b8ed92dde11c47669277080a00549ed9834816f038c00084e70d5a106496c83e90bc602dc72c40eb8372329c0c480051b2a03ac0858e231da200ec07182b309421294767841107ea3b541358e58837300146ca80eb021237ac0858e23020e0814040817681d703ac24080051b2a00ec0718189076e03ac653919f0e56406c09d836b027a150439487611f7a0b3c15984a1082213a42bb82ab21fa18a4156858b000a3654000969d01c207bcc44859f0372388a075c18908e63b440c48ed3076e00146ca803b01c603ac25082cd027a1d343aa87610f9a0f3476a83d58bca160a1e6c411000a36541fa976b1c46162ca678e58859b3b441db8189082203ac25085411dae5ed4166869f1d8a0a7c90642cd9da23b340c48ed3059a0eda075ced11d9a3b4c07580051b2a00ec048873f0f86462c72c43b78312038c0028d9500763b4476784a50566329c8f8822e83133b4476580e3000a365476991710e721d44075854922a200540c442cd8822396426780051b2a00ec1db84a51d9e128407580e30bd657743df877304564f640fb8e2307ea3b52163c4b90002432400293d3000212e43bd80530822) (ReplayFast.packedGroup 6 0x63ec21191cb264a41cc9b78485063e26e425541a1ac8e01e20cfc60b0faa09a413e97f3093a00ba0c8c4232349062691980798dd629fcbed827500f219fc9de8a508037006c059889f14fd006e00d958b14fd006e00d8a791fde24cc2c086ef0c366324bed401b803629fc8c681891fde087a0c4d91f0311006e0c4920d0c125b1497c86e5087e006a0c4d88d0dce02e43754163809e045c0ee8160824f24944918929125a049ca8c8933027205469df92aa8273146c4994127a8925b0a088c85f06dd042e2e080a903d20e7c19e87df265103d6b2684950f6e0dec54c802481d7170405481eb1099038e0168021050102e6bed8ae2816f028c17640ab8b7252fa04ac0950156012c5318355012a02e405b8b0d079e54e41f7994f12c502e63f28094816f025438693bf161d025604a88bd117e2c4405b8b0b0c9a2b041e783ed0dd61c1c38483ef05f6137c07981f70cce403a05bc0952c8e2842055c8c3158102560258a632a3631cc585408f9b92323a038c5b90b760062031cddb1d363df2026c3332cd2013202dc4f109ce11e2026c2231e59010eb348e728017064c7ea400581a20c3cbea40019cb2002c0268ed10bd203d404a8ecf09ae00146ca80011d96010c20484a309fe1ef43d096f11da500060318ecd009a03ac696800b1da217a40fb80051b2a00042398ed3194e016c0ff90ca80c701340758d2d00163b442f480f503ee025476780e30002102c0318ecb1da661dc3d690430ee61ef405b916680c70254767840b0016013476885e901ea135c25184ff0f7a410cc3b404d9da602547678089009a3b2c00584d703ee018c0478ca7000a36542a4840901c611d45b78ecc80c702e40318ca7000a36540268ecb0086002c07180710e5e1e7c76985e72529018e04a8ecf009a3b2c204800b000a365407184751d9a6154769404d9da6013400581f7000a36542f3875900b700d48559059222d01360028d95039207448b98d2c8017025476780051b2a3b54769800b09aa3b340268ca7006a42ac39490350ad2099a026c0951d9e002c26a8ecd099a04e2005c00b1db2013476481f51da63b5404a8ecf011200146ca800100c6329c01a80ed21560544395872f05f24df439b87731d8a4de4093805b041234b42f58e2305c63b440e58f210f063b2a031c00b1db201347648ed31daa025476780051b2a0004088806301560be49be8ec526f20a7c1048e9f1c46042c0e5816308ee3b5c765861f08124084c2887a50ea9058e0028d951daa002c76c8001009a3b24088806301564df49bc82091c46072c085820d1bd607d476980e31da217ac7ca8191045e3b2a031ced500c63b3402f876682233b542798ed3000a36540718bf301ea03cc7688ec5024a1ab41068ed7053e066c23b85f71d3e18c476592d90c3e4e742a4896481573b540058ed909e6013476481f51da602547678089000a365400087430e921f8439b87970eda049c6968047022207240e580ab1c460b3c10480e1061e40e4762411183ea025476780890e861cdc3f0876d024e34b482287a101c6046c8b38ec51da211dc76b81111d95049e0fa80051b2a038c0e880eb23d2046c11482cf1d8a0fa41c3400b809a3b240fa8ed3012a3b3c04480051b2a0c1c0058ecb024e34b401d80e701d61d640a8c05d02a1049e0268ec9060e07d476980951d9e02240028d95024e329c02e803501da054680590aa824f002c765804d1d920c1c76984731d9a018c0e081f5012a3b3c04480e3000203d42f58d1d22ae1f0c05bc1c90ace4322005c04d1d920c1c0fa8ed3012a3b3c04480051b2a15240478ca7016e017c00580631bd63b3409384a3027311d47684127812a3b3c20480051b2a010c071842d0f3a1e8c3d98753091204f42c581c9039652ac71140b7812a3b3c0448ed3009a3b240fa8307011e329c05b80f501ce03cc7688d2d1d8a3b5c088879d0f4e60e40b14111812a3b3c20480051b2a15240219851085a187c250865b1d3d02de04a8ecf011207d4183808f194e10240028d950a92010c07190450e8647d43a887a120961db421684a1094e34b402391db1ea60724167811b22a23b1400992c3193e3b02047c05d01da402c0fc404d9da63b540028001041e01342728ba31d82023c76580b7194e068402e80ed03f21cb447d8ed9123a07c40f98e231bd604748d340b79daa000405b88fb1db102de0478ed5041e000402684e5174623dc7628ec106023b2c76b869b02c660e431c9546811f01343ac80ed000a365401a8ed5041e000402684e517463b4c855872b0e6e044469681d1011e658c05b8ed682231cac80d872920b600146ca8035041e00042728ba31d82038c3c1917311f60e6c47b82cf03923b641798ec5193e0ae493c8013226901367698ed5012a3b3c0028d9501c6000476880eb01ea17ac69688fb1db204446538035009a42ac9468ecb0e521ccc34e805320b61f0c7628567015e4b0c32d82cf1d823a7c11c8c9e822302547678ed51da203d476981111d9a102c036800111f63b6409387ef1dae5d9434c90430f7a5772093c0eb1a5a3b5476880f502223b340318047000223ec76c80951d9e0224762874b0659044600088fb1db2083c04a8ecf09de03841868ec50d3a207c09340eb800a36540e880ea812b067c0888095024f11cc7654095824e0724088841709d2)))) (q (q (ReplayFast.packedGroup 6 0x100c49f84098096101e63981268807251420186eb1289100e33186671282053c4a143278b921c2a16fc3cf20e60fbc19382de87eb48f437e900485731a2c15c42238e1e088a08dc1f50235065607e819486f304641bc43d591ea1fda1e6c071150d00c63488030876f1b9423643afad7e27b21d6d88708050e8e18d84be86ff2e841bf43a1a6ca55ca1aec0f305bd0cd631f838c865b48f437e87e484af0f2c12b432384a60eb2186d79d24190c0616286c92d56264216fc355277a4dbc9238fd909be07dc9c942b7879e2b5a144c2b314f60a2413e96470c9a29d2159c27d056629d4144833d24ea09c4b8c42b38512193415b4289856629dc525827d05be0ac4162828885bf5474bcb42cd84fa0acc53b8cef044e386c15ec2b11e0d0ace15982bd058e29ec16695190d7d0b36b23827c858f09f4332866314f20b1416342bd94960af49de42c7a9f229d215ec22706ba292c1e782b30c760e32159c2b30dd629ea159ca4b05664efc53c42b3949609f4a8e901c84fb09f453c82b314ee09ac9df8a4a84d709ac53d83a104d63ecc53d42b7918629ea159c26b14f60adc15982b98dc21c3437a982085670acc52589f50a3629e215bc2b30cfe4ef452542b384d6509c53d427d84d6546453d426b84fa29dc135906f14e909f64fa886110ca09ac53a80b30c9a072452583cf248229e44d080950dda1c24839870707de15fc191426ba34a108c4fa860b04d626742218a59241a094c095426b84d6110c52c426b894209f413596ef2eae19fc906805904ca4924290426b84fa1214906825313ea29643058423056209043558a7905b212ac34e826b05133c1c113427da41a182c8bc867504ca3f0433f826ba95e112a095d50b02565422134c52f15f908f69c883af24c2173c11e8cfa845f0cd415e986e8453096419282df06e607449ee41e58db6182c3559369198d067e0cf81e4844f012c51d8227012a09ac13482290dda2aac1d28159224908a6134822907461bb4555422984522a94113809504d2012c51d893d026606460c885508453089c04a804b14760a24555822f04d5089e44f8aa5044e0a245554227913e2a940258a3b045208bc113426985662aac1348aa5045e24f40258a3b06aa230c54681592dad08be13e822f15510ace0258a3b051231cc552428984fa4904554427d84d22a94a8c8aab029e41bc5534269a41a094c025826884d7571449e4269a48e28ea114caa70452012c46182690cc25464554426987be0564546893d14760d54b6b8f6284530e9486a88c3155205641144267938e1a8a117c3a3074a3ec47d48aa7044608a61ef86611e59089e49e92ff319226a2111c71102b1087eb6080b310bd07f64d8899683e3094c12c9017165507ae53992ff13b104e69238127824e08a44998139126a088c49781eb311a562c0fe4139824e08a44998887125e230c49283cf250624b411389271162534c4954127827224bc1118127126904e613381f1124e08a44998139043e09a490691a504a609c465d8423045e244210fc925045224cc1e78c9b124a08a449996d5277e24c209cc229126604e44988681043e2494ad696471221087e461821e84d324a449688c3289104e609c8925284e087a09cd6d5122208a409c4267ac8e2444b6182291266230c28d8924845f24044c4869f242d07c60f881278dc64a0409341f1894208a449981f1126908a6a8c8935044624bc0d48229113e235a114d5192d85049e49686e31fca249409383cf1fda240438485c50b92487c4954227844624d449684fb044e4a0c4964227844e24ac29785c926f624c4114960d029264da114c2271256172437182291fca2492114c5e328aa17c2113c61b0d2e16c414488288447490449986eb0cc6053c498421f8dd624d2100c43921fd07f68d28927125a13ec480842303fa199449896d5242e24420fec92d124e07f469541ff888e16dc92a80550ac107f633f95a50d0224c20f8c92703d71bac3328667126252b449741df86f6506a0e5d6990c5906a60d486db19e907164af9761121d06a686e81a9247e1a34356994721c906a686e81a9038a16bc9ba81bb23b243920e2c7132d16144434686b083830f6c20041a98c16483486e862b1a124af4667409b813614dc40c409b88821a4c0d487130fee1c5438686fb0096125c76f809b03820b2c0e282c90e4e014c9fb93732e8e06f4a2883bb03be5994c6b41c58b66125c04d98e1098a0b2485a41c3995236920e0c5b30352125c04d889131c20b2c35497fb19d506a60d4809a837f3eec1de409b8b66125c8348d8d0cf619e411381bb0da21a3c67590b50b4a026c26141a9892e16cc38085b30d8e637c2d281a9037e4f5a0d4c6c70b661694c6f81a9037f142c28e8baf26f21aca0d4c6c72c561a4c2d990b70981068623486e52e3e64da0c4d3b910b501e6b60989a80e306a403c8071034206249068c93234a48cc7ce976b0bf501c6038807904e20792038c07100f2006c53481a90b761bb42bf893303732754678407180f248340388a511346094c4fd807910e221d48d29233084629741e792172a1646b4992870905ea26e2038c1a9134627ec03c81890db61c5c380991500e22974129950b0562469465a91788353006cc81418983121bb400d830531f5062600d818914ba01e4438887514a206844fd86ed234a) (q (ReplayFast.packedGroup 6 0xccc049923d0252197c0b1409382ea018c02181590c9a0ccc01f8447089210dc21185b70b6208bc1298093005e090c2fb422f808605d401f8449231a0a947c2833d29e1024e01f85550b6216dc0ba8063008605643268333088e10dc2118101231a14bc129833d0bee0b146d398dd30de024c069836082eb010c6938043007e012c03181590c9a0ccc297960d0252108c0b1d3330cc2158a0acc043007e10dc8c6815904d217fc130897882b3010cbbd803f088e012c0318423020246340ac85b11baa5524288910d090a08bc59b8aff0fce2d0a0acc0432ef600fc2248437020246342978159058a369c86786d30d960f6c1e196952b850566021977b00c600fc223810102b225d4201951312dd056601f84470096010cbbd8063086e463429786dd02b20064117865f0e2a33b492d92b90aaa0d3c23b8ceb02ea31ba0accb3713ce086c54089e716562ac41708ffa823342341784043808604640b181588233010c0318163016604641994163906a4be4025803f089210dc080918d0292036413482c31c3a17fc33d84ed1f464dd40b182ec82334be40258101007e11240b08117016604642db84230dba493c921949d075d056602192f90096040401f844902c2045c08c844700c616dc8c686dd249e490c0ac822f8032094c3144159950226044f388a31561010e0318101074e00fc2248437088e46340ac8043087e516c25d8dd11322034411744bb99f243aa21fc03f089210dc8c6852f0dba16fcb0682690292157c8da85fe80870564031918d0ace010c31682688087018c0ac843f0ace00fc08083a7089210dc0af8e7b097615546bf804302be37441d387ab1ba605fc4aa90bb12f512ee08083a7009610fc01f8449247a058408c84bb00870f7c0214567887e00fc0258101074e112421b85b124d2159c6ea816102be14442ef8119250a49f40214567a4d216c401f84490dba09a40a491b50abf0b0c70e931b205658f221fd18d0dba02cc2df826905863874347862d205658f48e9415980c61b740ac843f016616fc38c8700887f0564031804b007e111c2118101066610fc99984c189864bea21fd49d079905660318101007e111c025852f02b22a044c0835506de0b86094812f2c1a279a0acc159166a4adc59941598dda160425186ea80c7012c01f8449086e111c080852f0dba230c37192830de61f9437e923d025244fc238847305c200a4641826125be0bbc17581dd063a168427f8159234e0f7c03192fb05120f3c7b04063a5f60a24527862f00c505661ef8503114233e465f81590cc2565497d8a5085c3040401f84370892012c46192830fca1bf491e86e30a5e44fc37b847308ce04a4379918d0dba3e3c01782732352045cb28972f087e44343368673054a094c14982e10b0910fe2f080db051e1a5427f82e187be140c4508cbf02b2269c10d8566811f18ec04740938d96570cb4a981920ca5c542b7816b08ce4334c37403f8096495c2978101098201549ab81152afa157c8dd86fd0fca0e9cb6282e11fa66164a2f803f22c20bb47c29495074e11d42b8859907be0134059945b19f239ca01fd45f0abe04048dd86fd0fca0e9cabe82e130b249cc8c682cf08f215dc24191db0d72352457d8d531cfe3d1c21f8f371e9600fc2f580928abf012ca2f88c324ae130412981292d8a49cc2af925b0cfe160c1b98289177229ca2c1c64d06e60a245dc8a6c8abf1304129925702520dcc92b852f0202130402a9357022a517c46182e130b246ec09380b91d160a8428142e1867a55f492b9273020213047e982e10abe0a7c02a825323761bf429787e5074e012c9ab811518ca1612260d1bb0dfa1f940809859231a55f42c196c50c1200640af83a71caa517c1a083a702be39d473f84a30c3e130402592ff1501182619e8583a37655f48c6925705e2476c2c14563a5f60f32080c1010682182492b918d24e618b49798cd52b76118c8dd8fef0c7e19c4176986f22c2158a31fc60902025fdc8dd462d805a17fa080c60924e6463429781010bfe4d02080c6092d8a4634231925725e60404add46298dd6491cbed4609a31a10dc30485b10bfe155429792e931aa00ba2ffc6190bfd182621b852f25d23fbc8c6989d0586098415245ff858616722fbd1a10b9f2cdc59585b9aa262ac22d0c02f1ba25e222cec6772e9619ea2c4c36d051116162169055024d160e8b084828ad711ccb8f4567811e18ec232415f82be2872281ccd11762140a2b1c0f908f5158636a8f408ab31934c334551971a1c022a0c6e5317d14769e998668487090c12094e11fad14467c68f0b299a1562285cfbb077d140e644818d1bb913fe0938fc9085913661e18845078110d602d9140882710d420944cf80960f32262c04b0511130e251804b017204cc25f812f0252130c9e989e289874f4c260d7b113cd12fe57b97b72f79128e2a9898312fa1226333833288db14bc89f408f811e373a232cc9d1b9a377a22bc0591d59112e0258a6684730bd411c92a2888306c479280d9219e63bc33b443f874e3d3a219c1f709be1032217c71503c910b6201842d126e3f943718402885b4dbc20186e31fc61bf421682270b8a172449d970d2d2a4872216d2830805107e20f89432a32100a20fc409127e198420189410096509c49b81270ff20b7a1d3c04b074d1066649920c8807) (ReplayFast.packedGroup 6 0x7c1a882b9073a12ec05ec4b724d901ee05e807b24f502f600780c3018202140418d031a2e3454683917b0c76367205ac0250ce6000c0428083016a343c72795150ac6200c3048e30816b00943398003017a15e405a86b10ac502f638685790ac602d627d80b524be223c2e49397112902d642193970b92211a012c085010e38b404280871c3215e42f38e2a8007009400180bc804b02d401282c5306e2ce4a604025b02a0b14a6081ad1e61000e532803f0096000c05a85b51c4e02240418087092e4cdc286930f1a6a0c5478d95391315004600888a4800716d471380b5010a020c04385f70ace000c68296b91a160044902863e80230f2c44540038112004405a8083035e021c69a92251aaa347c2da8e270bee0fac0d9803f016a000c008d4030231000e29b85b503da022404185a51a9634fc1518c6d0112020c68f80871a6a0afc81982c30b6a000c008802f004a053419f92d68023008430b993b1b35000e008800301860224041805701b200bc0a3840f0c66357c22f87b10e6642ac6b141198a6e1b8c0d981af007e16d471380b50db20724041966d093a04648e982791bae0afc99894bd1fea60d42648006823359b424e85b523b214dc05a81b3007e046411e82c3067e0b8211ec2ef049607b208cd649093a16d471386d903da05342908119058638747d1823d05dd09e60448083010e4ee413c8d350cde192a13cc49b0ce23e8c176424ba53e0dec13c423d8dc23fd20a9c885286221a205ac0a9010a022405a870d23825cac0a99367047a22bc91688ac847b08f404280890496232c8fc809484970224041922f24ca22ea11ec08511aa233497588c082a702d4b9580bd847a15e205ac085010e0b8c05a823d02a6226a05ac0bd05c602740518313015222bc04e80a3039202d40018085010e490c502862d26ce0b14369836706be092c46a8e1507823894c1b82b308520c6c8d98e1925f64d746e54313810a021c9218a05058a0d9c93d8e151c520f0447d8e190bd238b2171c0bd0b0616d42ff82e3114a02140438a650a690b8e0548085010e29942fb862f0c9238a472182e505c60c4c1f188f28c93021404384fb24c221fa317c0a90c5e13ec31fc3cb10fd18be0428089010e391471482e30ce238c472786098d3639322ffd27b221917de04285a1810e21f41d98599809621722c2d205111d160e53285799136159e042808702a7498411340bd82a602f40d781b3013a028c06c86750cf60b0c9bc85208a2302140439260817b0b3c288823d0179158e04280870ac508f60428087245e22549308882817b02d405e80bf0182021444d88cb047a089a288c153014606c424cc0d90fa9054e0a994030146255ca0180a90932500c80985770db21b8c9dd8579192e0374a024499815218b405181b1288e00ba0a9c5110e1a054c20ec09d014602a453281ad03620b1484781890c5a036471b41538a22028c2c1802b0c2e127424c841d082e071c2c282e30ce2524c2b3849d2026105c20e81528b0b036c38686d91c2a65943708f0322ed160e28894030e1a078405180a90b060bac2c28521005e15dc809859d1f224f022c2c09d015217fc70e81af09364ee47d1458383c2028c36c82c305c619cc0178f9102461b5c37085678de2525a2b1c8a50a6b4984445451183c21b6438044c9816a0034041808718ce34dc3a78d328977340c68b863b1a2911262249637097504c60988126897712ec2248717010a022438088670b6e132446944bb8dba232425d883b08921c5c04280890106484c8fc887b11a61b7cc2944bb8892021404385110a6a012c43d963f0d8a12ec2afd8370aab0b1432a453590ae112465d88f10096546c43d451188924f9c19e885708924f9c18e8083010e0b6a275d431098913268fc88c88893132422488c309b348bc46944c991862392224c8c30891113604480831aca34ba224c4491076239422683d51172132490288fc899306d42da80850112020c04387150cbe54443648bbb177e2db4275850b0ce203ec07e940a889b012c226887a88931124262c04b10f511260428083098a215c90988c903b21124c8444c5a9b6232447280890106552447e920311720214043869309770ecc446444da8622232224c4230112020c043927111e2542422688b8875f0b144078a0531de19e21a7c5350a6214cc3168aa1005d0ade1a7906f1af20adc1a7435db14e025215bc39d0c9a629c15b84c507da0d741f7434f8c9a02cc117834f007e63248378a06869f19341a783af087f490456343af8c9a0d3c1c2c14f20de2b121a7c64d20de48d456b814f24822b62170c5b511e6624c29042a58cce133a121c4bf0dd508be32682a504860b8402582a5045e546ca0783d30512534c52442e1aa36012c51a42a58166090c11786eb00961bb415282270b023fbc20f42a58dda51849c885e72f0a0a22121c0b3045e090c0168268848708bc121815b029237444f4883101b25f94a6f4243a7a608be1219241045d090e0a7804b2a361bac3319904845f012ca8d8070814b170465884c9014a264a0d2cdd10be906865408a6b2fb203520bec3d9080105d6b4a84d882c73e5c0204159a4022082049c9c3157a088457c4063870a05f2021c1a5148500fe0218101326e00a40d0811f007e112436e996e8087012c01f84230dba018c02181590c9a))) (q (ReplayFast.packedGroup 6 0x1ac01180030022020c32688ea8107069c02580230106491c43a4083810a0044986925b2c8e48348d2971d1f3a11c43c1839d2e821132012c04b10d1008e00180110c9a1bb43758665073a012c012808902b20e7c0408083109663fc46a857b1182008c37440838106021c9238253261662ba0acc003101a3e6c2bf88d5323e2302044c0030dd619941ce86db0c2233c437284692c8500960128868810b000c04280890022193447586db10ce23847cd86ed102a15ec30788c48113000c04492b70739022629b95292b3209d2012d20d04a609c4012883c810b0044035d52f0022000c326806b1e7e5c7446a93f91f362032035d6470c1610bc36d87150e0202140418087100e01aca5380890b3a166c682408980d619c492d406b885e201c906860b1dbe19d41ce9741089a6034986401d82ca1b74bba40118b320044639889c8023000c00892411149004600e81a9113a012c42e951b10820074025885d0e26004441285bb010a021c3808301076621f200ec003003a0adc44e401d8006226c00888252b160072008c0110392000c059923311390096041808705b9004600181c90022226c0d480b3113900460018011108200fc00ed2351125004600181c90032094c44780872a15000e001844900221ffc025885d010601ac09784588023012c001802500d600440428083074a076409483f48007007400180890247012c41e408980d60074001808924022122044c00300d60074042808301121fd410c812281134ab400840038106021c90a8011000602240ac8d8b11c10566900806a80070224035800324022022001c0890096000c0cd81590511066e0358219010a020c091c12f03a50226941801080d7000c0258821003a2074923825304b248344194025800611240428083104a009442e401d80d6022400e812303360254008808501060764094832c833748a44654089ac8e007404488cd003a004438786d90e0202ac2db88ad24ce22ea044c19b010a02240418595095a17140d9c4f70bf5066e042808923f2004438786d90e0202ac2db88aa82470074001882d010a02248fc803f105501ae00e8003010a0224035922d105901ae900801d08920214044922d112900969098892803b004436c80030892009403588a5033616cc34984970a6e443491b8df102461714014801d32de4dec1ce419b804a112403588a50b0a066a035c4490006009441280110db20214041870d26c601ac449888f24ce2274906827b24262172012c19b240200920d7c2c52486482c2cd83c5261219e2012c19b0006022404180250d26209c0d79203106d06bea8c80108337004436c84490336226c387985283370044001819b0d26067c0d288af11aa20bc0428089010612bc0ec8423085204a49318094834b16bca5f419b8022000c2888823044e1c3c2d792ed10b202140419213110207640bfc12924d101ee02582cc804b000c2248085010e208c930882480230094001883b010a020c0ec812924d20042012c0031076112445480850106234c90088e503b204a491492f91191004646492130989000e001802510ae004422488a90106021c90a88fd035223c493884c4804b01ec2248a6500060094469407b8006223400184ea804b000c042808923f200fc46440118006131400188e50022215c0019431111a112453284d88023000c923951b04a64834478400388924a0c001807b004a004436c817f03361b8c1d29229012a16fc297957d247a3c2c89f8149081e06920cdc02500f6000c917817f91960e94aeb8804800701ec01280031f6243541ce93bf11a1000e01280030106021c86a922f1092485447041198266025203dc01100060f54012972b00f6212428d88e080f75cac03d8843240a214a05ac1b50a8614c44058af1236a4a1203dd72b0112020c0439215116a0f3c384943926490096008889b004a22541ea888f2e5648144524025a45e226a008c011000602140448083010e0f7c2fb8025107e0f3c7208ef11aaa0784713888b064a3c3c1848800802302142d096dd010e004403d80b510fa0f7c1e78ef4816b021c03d801107be0f4c77a4025804a021404383b080f70094008808707be398c0438ef30bce15e2012c3cf07a621f2008c0252996000c338867300f602d4a8a85790232200c7b0801119ba39c478e85eb1ef50466338807b016a545401294cb0106356c6b78d6900221a646b640b580f619cc0018671004a02d40bf80831ade532c6ad8003002209446a1869b1ad901ee33980030ce23e5c03d81190336158c0d78681073906be37086588337000c338817f8e1a1acc270969b005a576208cc6712a2a046403d86730006009436c817f2d3623bc1269405292105fe2bc94cb010605fc2f28d411ab21a74008417f81061c0c6ab411980f619cc0018671004a02d4a8a8579100606cc08c83a503ba38cc0cd8f53272e404a08cc1dd023217946c18e6b035e05fcb4a8cae82333a4408c95888367179c2f483df0e063d720d7c7f50ffe0c9440a407b8ce6000c338857900f602d4a8a8803035e17a42f38f76835f39c42b1407b810615e43388d230ce2020c2f38d6a804b0094338802500060214041867300f6344c72980b51c9654544018e3502331a742b140b58ce649ec05e870d30264cf203dc02500063e5c0428083016a01ecb4d83090206) (q (ReplayFast.packedGroup 6 0x17a405f803b03a207dc0378fbd2efa039c397877304560fb42f496f707d21ca416780c9070e03ac18182971db503ae167838700ba039c2468f6f0ce23bfc16a829d1d75032609181f703a2039cbbe872f0ee61cac39b93d509425bdc394903520b600ec037872d1f7a022c07581530192136c26b93e31c423b8c6948f151bf63c5c08e866d0aee168c607856d0dae3efc94e837506d23b1c1d4823b0575054e1e2805d27c235ca091c00303ee0744073977d0e5e1dcc11587290ec200ec0379115299e0f242e3909881d70744bbe872f0ee65bdc073872900ba03ac181848d0ce23c5a075c1d12efa1cbc3b996f70246136c0758f1482470744bbe872f0ee65bdc39487a701d63c5476386711f0a3c5c319984681d73e4c76340c3800607dc0e8977d007601bc396805d09be10cc09191f6817f02fc0fb81d11f7a00ec03780eb0185048e18383ec81d70b3cbbe81d10e5e1dccb7b831f07d23c241f68387060e3d42061c003017e07dc0e880e72efa1cbc3b996f70e5200ec03783e91f7a0b3c02e808b2132123426f8f431ea20e1c33896a4817f07dc0e880e72efa1cbc3b9822b0bce3d22050c4a30842633c1bf86610665021e14483550b1101ae1858f8529bd009627288c680470f6c0d681c103ce07a4b8592c5078100460088409130100460018023130e186c008804b024e205c01286110666128c1b1937b28da4b3c3538266804b009421688632f310096025861b0022255401282531dde3b9a011c04b024e01ac4908023017d01ae0088955068a01ac38a804b024e415420189850801008e305945d004600444aa9359113e1c5402581e51c7901ae129920d04a600444aa87150096049c4c08ee7068a423cb4494e3085a022c158806b12d647049b1890f296a25ca035c01112aa008c4af88d919d9008e011897b0022255438a804b004a094c2048ee7068a028484796e72fd625cc216890f043a25aa012c04b0271008e0088f3f12a90046011804b024e0fa40088025080601ac4c3808701864834129836d06a63abc4908a2524123e0a061c33312be012c4c389810946510ca4e90e904a63b9c211896b04da16fc1a78556810f01ac4c380030c66012c16f812680d7009420180230022012c093806b1dbe1a2c67785771242021c05fd51b1301021e99a8f9d2a2d01ae19980250806012c0938cb70046004403589210096049c4af89811dce548c1b98423085204a492b896a80d724844af860b241a18ac1298423199e04ac33e890e804b012c093808720aa3b9c1299790802348cc008842d004625cc02581270796009458c890e804b0044216804b024e2a440124011804625cc025801100d6261c91980bf058a19f477383e9074e0f3c5ef94d327fa25ea05fc01100d6261c01180bf0186547433b40c392e61b4436986c524420f0c9fe896b034625ecaf78ff2817f004403589871e4a0fa46e883c3036203644f2896880d700442e0802312e6012c035896b017e030c49080a92d6e2132061d2af078a0f041de81a30da6336c8fc40bf8022012c15882c512420c9416c92af04a63b9c1e2863108a210f4418406b802201ac306898080d701ac025861b1dce04e2035c0110b820b144268f2504a6012c09388b72b9d00460258127121e02fc4b58011130e030c19980eb130208a4a21892104a601ac4ad40eb817e335c4b540c3817e25ac061956d1301030e0088987009602fc4b5890f024e0fa4114892100d6163a008c0bf12d616f436e804b024e0fa4008892119ae580c4c04011937e493c1e28010817f243c0258127017e2604a95892101834c044e49466817f012c09381370fb1021e025830d024d021609480ea8047012c0938087130202144c380bf121e08a4490802308061a4c4af94f712d616c429895cf04a609b205fc3e90046100c0da85b5010e012c0938a651dce3312043c0230806021404381fb0046100c0cf8087810a261c28d8920810b008c201804b07d2026c4af8085035225ec04389210112243c0e2815f002247fc0ed83c503465b042d88531001216aa044c1b50a86182c0e586ab02d1021e01184030136067c042c0230806026c4af804b024e0fa44c080851242299448794f712d616c429898172b9d02164c0804b2a36049a012cee720a9008e0258127004659e448740238796008c2d8804b1112049a011c04b024e008c2da8888804725ac025812706ae4c04487401192aa057c1f7400f94be269404689fc801b11940c1818d1915000e0088003241a094c0078023277a19fcbad92470245000e007800d000600443758665073a199c011884b2a3a216a007c01124be0036001801107d21b9c00680c3017e1bb437583cf277a4dbc33f85c5001e18cc31d80252b220e4c8d2923f2dde3e1400083a702f205bc3af87d7264a179c2e880850b163e742fd40858046000c02582c6801f004400186ed001e003406180bf01821a243f1875b0efe0a1c1c9823302dd009600186eb20de18ecac88024804748ec00180110dd64dbc2e293bd0cfe0fa404280230c1648fcb7791a50396529c12780871046540483982270d3606a42b1408780061bb47c7852111023e742bd85fb044d021600180110dd64ef433f83e9056e41bc333839d0ac660046a8408382923744bb7802e80d71b541a9836f025254b42278dd08047012c0a940118022) (ReplayFast.packedGroup 6 0x204c7c41e18d56331a0e9c68701d500261ef80092d010746012820911d1073e30597f3247104169de936f09be0f3c1aa83ed07de491c7ec80f303ee04120e3c1c71586073c56481c5087d073e0e78ac52c1e0254370804b148e574423481d103a62a2ca898fc90e122afca4789b083a71b842b087ab23d64e842b8853729263a9483241d18dc20f14b2b85610f560efc1de93a10ae239a410493792925073e0e28ac715861984a4e842303a211540e741d1838a2b1c3408ac30cc2181c32141cf88f213dc96741c5aa322b240e281c7809631cc52341c5870a2b0a08dd2830129039e0fa82f902361dcc07341c18cb603ec3bd8630834b60d400c419b8dba3efc22b8abb0ab5065e372930708d21854b9d419580965414535400380060b7a0b4c003190d0566001840c82a7000c19d413f800626e209ec0032905032e00180ca8277000c814412380064292084c0032e2d0416001939281d7000c9f240e780061d1a06bc0030fc103269b881970021031e1478f850492501a061d797066502fe29c8463293102ee2dc8b3680df0234a504055807e2c2200ad4751611004e751901105aa3aa2005c4d709b6132c16785c501ce04140648013001601bc081830f00960e1c0368f3918423d0c81b9119040a2b3c73d8e3b0cda449c00a8dad05560454782805503d2353c0b08179230101be35682cf070e0fe414e806f0dfe311c5f485fd0ce249ec5ff82d516fd01be1c386ad061e0a5c1cf806f22ee3e8c2b2952880df5a541fc806d0d9a01bc06b84b525b220e41cb406f8ada3da2027c6fb080244e201dd5c102c9002e26b84db0076002c7a18f17059e01bc0278d6305ae3ae41208e8f009602fc6de811503264652027c66f01fa1e0c92982051d1e391c8938dbd0326013c936804b022a4e9c0b3406f859e45e477e82d305a2358c75c8051009628aa005c0bb059e002c607867117fe1e1c1698be901862dfa005c4db09ae00ec3368015001605e4338806d01760b3c84f872f0ee6048c0bc80bb018e172c1189880802b0c64329878918d5002e336867109b6135c01d85c5002a002c6a08d292d4a39b405f8da1022a46ac7ea85bf32e100561678195096e15dcb4a948c80171714b52800b002a12cc6ae91e70e52348403796951a2101be69b8d29224e368488d91ab1ab207248cc40159a520b3c2bb96951a22504c23891a5021a36848938d20801702ec063800a8027032408280e709ae136c26f82cf0b8a3dc462c81091eda3c7c009813b002a35ac0378e98802b0654968801480df137c7a882cf017e0b5c6e38ebf022a03aa00ad80724f5004e26f8f510b8a135c7b880c702f2064c74c8dc7002600d46b5801500dd04ee7a88e990276047408a8e51224e371a09dc417059e5a541d38e510dc615948938dc71e0a3fd4b09412381860aa2084c4df09b63db426f81050192171426b8f7118b2039c2658f5102120a7409140d787f212d42bb80d725b1048e75f920d1efe048c19b83f921ce12d43fe96d90aed048e16782510c2219cc2388f011ece0b5430f8d6b15ba2b7c25b927b0cca15dc0d28ae08213137c26586af0fca496c87282051d3239448938dc703260e9a064c4df1c2e135c70884db1c1e041426582cf0212048c0648dfa82471ab47d14109820a02ec26585c50c66194c08480351bde01cc394902d2092048a084ce03082e0b3c5da8d771e0a34040848dfb05a6048e3388df482130b3c1c3812507f20fcc14e84b5042219c424f859b021104367ea837b2bb504261678501070e4f245b58ba4820b039c2688e1309ae136c26884df1e923ddc7b78f6b082e15942b68109021a04146df410d989a0b3c08a8ff51d7619b436b91cf06ee033c3388eff05a20b5478c8d672ace56fc00b9354820b134474880bb018e061c082410989a23d240bc81931d2236fc05d80c7020b4a2439787730b9608c2075c37b232a0904122867681cf137c9de40c98ce237d416982d11a02379c061c051017902fe0c38012801702fc2bb8471011634a41698ef924e6479c39487610186368408a800a8187162c2cf8e2b2d2a05e40098e64817f022c69482d300661284259879b1df2479c395873701220724a5591ab1c56073c6d0403b9ed23c5401d8d6105a619c477d403b859e02f402886711d6e0b4477d401583920652009c1d12efa1cbc3b9872b0e6e4f54b7b872320361ca47de803b002a04ec09f80130212043c086931104be0e3c0fb806f20b6473416c83c705fe0aea00ac1f703a2039cbbe872f0ee608ac2f480bf0192030c395873727aa5bdc80d87790e523ef401d806f00ba03ac1f68105002a0b54923401589260b6412a8014820b17a4255848d06063c7c14b8edc802b041400a812d086104160018105027903ae00180e703a200ec16b831f01d60db4246812d06b212ac082c4250e35032600181f703a2039cbbe872f0ee608ac2f4872b0e6e4f54b7b901b0e523ef401d806f00ba01b404585c501920c7416b82d328460c9418f9099091a132c2e3901f01d60ec42558429084a041409d928b06b20db2082c423020e04b408281231ae619c47ad41238636048c7158207234a600c0258a7e82470c6c09186711c8d048e10383b92582600c21681c72d422902082c1051c923d848e28efe81d704f409f810d06d903260fb81d101ce5df439787730456))))) (q (q (q (ReplayFast.packedGroup 6 0x47145db850322622f0202bc0ff00ae11c406f8b65000a304c07780730e561c8c394903520b618cc07486ff0df6025c4368bed000a304c1e282af05523e14877911b180208d45db82d105ea42040c2913120d6096a02bcb6501fe001437f86fb18262fb423f8c4501de00dc04b8ee510da312402b813e83eb1b0c363813989ca15ba074c0ff17da03a462281f5027230c20fac47f01d311a407480ff18b630c41018b6517da00dc0028c1305f203bc1158c4508e207d421a823d8f223002115c4db024507d60028b6518262fb46188c5b18ba03bc01b82f90406137c09141df92ce4f2a0eecb470f222dca072c00501de03945ba41d1800a0aa2074c00518262d9407f8bed01de074406f8bd900e61cc43cb82a9000a304c61883eb05f21b248a2903901d230041678b8106223e5c07e8025077d037e06f8b5b008a2d3a0e8c47101fe2fb46188c4502732d9401b800518260be437f86db0df61b745ec81f50272135462497c3082212cc5c0993908de21b209ccb65000a304c077812281ff03fc09c82930d861b1402c84710cba04fc3628eab0ce904e609c81dd04a61b6c36c86df03a2491c05c41dd852603fa0e8c6c52121061e31e833282df1b6c36c8469094504e607f8253000a1bfc37d86dd0dbe11fc61d8b651826315c01c818710da4794394872b0e6e05bc7ea8115176e061409c416f873e40d40028c1303262edc1498bf917b205e41c58c3103e61b740b79131020e2f040ef81dd244607245c093b31801061e04b8c56827f1b6c36e84110966114a07fc13f000a1b6c36f8b571832074411f8c252e7611c460d80ff0c72309c11597c3030d08ae5ab8005180603bc3628c1d0cf60b945bb821f80663b9207fcc1908e2306c0028c0301de1bfc36d86fb0dba1b7c07f98350822307464c97650aa21ec4a63873302f244da07fc005180603bc60c84b301fe4bbc60e41d1800a0ab209fc13f000a1bfc36d86fb0db21b7436f8c0316ae309c17d8039055a309411f869b2e860b3ca1f8abb0aa230842a48b15163a07b4059413f827e108c23f41878ce20bb20b9c4a715f504fe00286ff0db61bec36f82ad0ca608fc09f8b7718062d5c61291e729ca1cac39b8c210a92154455d82cf05da47843388c1c827f08fc36d86df287e098494e412591f2269207fcc19097a2dda06fc039006e2f8a05ec047017903561ab942e80d710a406a403d81ba034c1ee403b89ca4bc2011c2592f91001601d846900d600141a482970076037c86286ff0d861bec3638251007a008c82883fe81bf1b0c3c6406b8d8a424401d403d8dfe1b6c37d86d90dba1b7c0b2821e800b00ec0a7806b11de00ec31986c501be00141a880ff01f611a484882970522307c5ab8b7717be306c01e92a4800b1b14361800481bf23bc36286c302060494b3d835080d700ec03580df0416083c23493e881bf0cc41f2406b80d600ec3628297212101d6b3482b719f101ae01d8331182e1b6c364806b2416092c67c406b8db2305c364858f2cd1001606f8004807704fc36f86db0db200ec05c806b04a2130201dc06b047a1bfc37d86d90dba1b7c61283f318622f6414b82a3073e2fe45b280110716061c5db886d022a5a5401d406b827e1b140358c25049e0a8c5b280372d3a01d47d18f1b09e213b46288c451626312203ac6c5027e08f4035969d32ca093c61282a316ca00dc12a86d90666317433a81d1045605e4612813f0dfe1b1436186fb0d8e452403a8c570e52025c81a886d03262edc2b9913128062f02035c2550db208f4199813f0d861b24363806b052e0a741519139186a3e8c1268f3102e615cc75285df283a59a45fa863b1865093636c83330db61b7c05c9783049a18ec3408bdb04b22d0a126cbef04b20932035c6d906661b2412f9621182e59a403580010c7618f46138c1b09e23e8a12fc6d906661b1406d80dd1f46309c31d864700010956362969d17f909460408899186a439a11ec6eb0d8a5a745fe86db0dba04fc11e41d189d231143208f8517f104fe0e882a304a204fa10fc21f0aa109466128081268e1bb2125cbfd056d04fe12581d105460d2c36c833306821a5c0008c2500c218ec6138387183e0a141288ba90716305c8a58c23027e2f22128c6dd004e0ba20e8c24b03a20d2c1a091390db61b7436f82ab1d3a4a7c174424f97da0a7461241d18696074435683390a2a1b1436186c7300605cc2b985750bbe118cb94867483a30d340e8936a849b1b6c36c93bd15c107460b981ef30b61bec84486db0d861b2436c86dd0d8e58c4915857328a664e48a581d11d4a25c45de8b59185a2eac742997284970a641858297051e092cb5d8c3521c9092e014801f0dba1b7c0b382e884930afcb4e82ec848b0f2c58d417b86460dca087c60727e64ef497d83cf248a0fbc839810f0d0e1a140bd80ea828719840a14003a77e000a11dd4a329a508061a082eb05e20afc11d40e981d20b5c19441cb8db6072c100862a848709dc906424186ca5dba015c02b19e108f615b82330dd907ee2e081b108820b2c1dd81fb005d08ee04e91d284671b9c119974f0cca2cd2119c6e70af6090a118c28922c6089a115c3a7184908a636586cf211e0b14c0d98371e61087655882591485004e75180131a4a34ea108d8f918c108261a598a8840b4fe431441fb882a0f420f2c39f3112) (q (ReplayFast.packedGroup 6 0x1b7c2f3818d03f257e404a82890e5e072409b8773006a02745c583eb22322e3a04ec6dd0dbe064c0b2409180ee00cc0118697000a1becbd38c031792148c61097ab08e2306435981f90e6244643cb9085182d01de36186c70ae600cc03b8b63000a2d5401186d90dba1b7c04b8b49022a56fc94f8b4705e22d3c16b851f123101de5ab8193304e2d8a02ecb8503262e7a01ac1f71ee900ce01180052fbd008e00280df055201dc07b8035073e008cbf480ff0066094c09f80c507d604e4011803301fe03dc09f80df006a0e7cbf486d900ee094c062832101220014beb8179213e1ca402e86db021a2cdc04e8509042e035c27c9631172e050495c410d8d8a1b6408640c58db21b7c06294c314a5031636e86db056e05ba03bc0f7006a0e7c01197e902f203fc048803301be1b6c36e8077018a0adc0a9816f92161bb20a9c13f07d604e637581258d361c1a062c13f04a60014beb8139059e031492381290dba1b6c36c86df0512025c1108125034104febf38bd2818b427c39887970db21b7436f81c714a60ca409b80c505ee233c5e2413984a61b64362809d021b510c8488332813b1b6c36c8cc8806b03fc002802301225f5c01980df013a00d4039872900ba043434f869d17b22fe417b81530e09043636d86c50db2314484884c2813b03dc07f800500460244beb803301be1b7436f8077013a2f4c5cb8c51253e04545d98481030205ba04ec6ff0db61bec36e86df0d3e1a745ec886d17f231740b2929f021a5adc08a82e5013a2edc600838b030208b461888fb18b503fe00280df2c721b6436f9247079903de00280df05590246011848300462d8401980910d3e2d92048c03300ee01640488b4701fe037c5a882f700462d8407b86db0dba0cac3cc87c30272098409f84a1094a440c8898b5e827f0014048802316c200cc07b8077168e016407f80df16a20bdc19587990f8604e41769705216213345b3867116bd04e636c86df0db61b7487e8a151466128491a850481ff1b6c16782d31a322d4a048cb650122008c5b097c316be133403b803301be2d4417b80f70db61b7434f9705065612843c998352086103c5ae80e98c7a5d92048d7c300ee016436d86df059e28aa03bc0df03a100ce0118005181a2d54beb80e90e5e1dcc06f8033012201dc0e48c0301fe1b6400286db0d8a304c84884a281ff00140c98c0f174e610c5e340778122008c0028b5501be2fc436e86df02ca00146068c030326303c5d38bc7071607cc1f68076812300145c58097181d00ce074872b0e6e00140198b8b0316303a019c179000a1b6c36e86df298e05940e480ff16ea00cc8b88091180e1284c9c40ff82f21b7436f80052b7e04545e38181174d03a600286db0dba1b7c3f58c072276387c039909f17ba2dd401a81791716300c08694c702ca02a4c9c40df81be015a073c6fb0166585415b40e58fb61f743c98733065e44dc1f48179074d037ead1802381fe0014154802308fe11a402bc6c51026607a029c6610911008e02b80ff08e2008c5b180df00a6311a06fc005181e2fa436d86dd08225f0c25981cd32720bc45bf80190479014e0118b63000a303c07f8be9006e479439487a708e2310406f80570816507c93b863302723162011c471000a04fc011805303be03b45e3405381fe0394238979f0db61b740299103004604fc06f80e901de039c01b91e51dca1cbc3b99829039203f436e86df2d6a05e45e799452dee30ac1cd8c4281cf03bc0e480fd00ba11c407486dd0dbe2f9426a8ee5006a2e1cb5a8179178644dc073872f17c21dcc1cd96f717d503960298023027e03fc23880e503be0774072800505e21b6c36e91030db21b7c01b91e50e561cdc7728b7b05ae44140e4982d00321d045c941df81fe00140ef4053804604fc07f8471000a128425e80e500a6077e6048d8717b9014e072805303bb2f9410f8b7080a700dc8f287290e561ecc39b93cb16f613543d74023827e03fc0028023094212cc25e8be71816077c5be4023827e03fc02b847101be03a400286db0dba008c07e979f2f86014c0e48c3f17ce302c229803723ca1014394872f0f4e1dcc93b8c4b09ce149c07085e303de445c5e840238db61b74881813f01fe11c400286d90dbe0bc40fa982d003208ac0ee8bdd16ea2e2c1ca800f00461d020eec0ff000a0bc406f86c304962dc40ee935f1f09092e02b80ff003260ec11ec6db0d861b6436e86df0f220b5c3a0978326be2e22115c00505e21b6436e86df17ce302c5be8b9505ae1d020fac0e5000a07240e68be718162df489d90832209073637f86db0dba1044c9c81ec827f03fc06f80e90dfe1b6c36e813f16be1044be184b3327207b40e640e9863203a209fc13f000a2d5423881f50dfe1bec11580fd2f3e1e0c29380e103920b3c2f18b4d0bfa36241078b58845704fc2388b5d01fe2d3c0028b55168e07340e48683220907365a7800516aa2d1c16b82f10db61b7488186d90dbe60b400c8741169104fe2388b5d0816135407f8b4f000a2d5425084bd168e4f2c39a87b3091504e618c8f1a81d31b14188867681bf03fc0e840578d861b1c02b84e30271015e62b8b6501d203fc02b800518262fb4077803700e61ca43959035205a1cdcbe78bf9047a0c5c5f680051826091c06f80fd17b20bc45c0921b220a07345e040dfa366) (ReplayFast.packedGroup 6 0x230c5388a73016629b40209233000a06a42e1865e8083012c0d482891f36183c09340398166010400c82530072012c9238a4c808f186401482cb06ca09043cd94e0808302cc01c89b7231a071c02589c080731bac3739073063a00e4a908283248e094c75e4039816600e4025804120e60c7434b899f14fa4c0c3899501008d010683983cf024a02cc0258039079e1b9c59f83cd0c220d541c6828329724ef201cc03920e60c7402592b70dce43741e686eb079e010201cc3cf01661bac01c804b133e0106a90863b0e0d00e601c801904a60104992404780f62cd2020c04b248e5a1201cd18d009654041449475012900d61419090806719948b187e92b21009e3738cf915be0f3455786e707da0c74ac882832f3a3af2012ccf90dd61b9c0118adf079a2c6c55740238e0e19fc332812507da09d456e400b966608bc51140058d8e1b7436c86fb0d861bfc00580230066020400284752a7e0092002c0230d8a566c0058023000a1bec35b8081004e00cc36d86d9006a305461e8c5318ba309c34f934705422d0c30f8bee806b1b740058023000a1bec35b808100661b6c36c97e908420284609869d18a1009e005802308e654fc01986ff0d861bec36c86dd0d8e0204012c575012e009c5ce8b9310da4d1c01240338046001437d86b30066008c00586db0d8a1b0c36c86dd18ae02040138c2117320a6c32c84c28067008c00286fb0d662f540118c59000a303c62b869b176a017c17d800b01e607cc019847308ea30dc62684d3027a12a40b48b7e8067315c0028c0f00463164620953f09ba38fc02b8bf6804b18e419940238016008c1508025012e315c0198023001600e4020829b0069010604b802480730094019800b08ea11cc04b80050df61ae436d86d9181e00e45f440258066008c00580050db61bec36c80250536303c5f48c57006a11d423986b90073313461b869f0c3e2d0a01acbf718ae1b1436186d9188219740c34025804a00d401c800b0dfe1b7c36e8e8102c900e6002803505e20094019802300161bfc36d86c50df61b6436e886d0072246414d90dd21225e0a01ac6d90066009400880230016001436d86c50dba0a6c020805b009e017401a8b871716187c1bf90dd1686424434f843522922e5c17580bc806b002c02386c30dba1b7ca6381652ea200a401a827280bb002c37f86fb0dba21b40138bd903062eda020c00b0dfe1b0c37d86dd0dbe01044369751004e15aa027c00b0dba2e440138bcd03062eb2020c00b00460a6c00286ff0db61b1436186fb0db21b7423b84730d72197430180a0807300145c38b8b05ae001a019c0330046002c002807f11f6020402740358046002c00283e7009d00ce0118033006a1b7400586c30d8e009401c80270ae500d6094803300ba00d402086ec80bb002c36186c72031010636e8549189e025201ccb990db61b7436f89ff30cd00d601a8039012e2e4201cc00b0d861b1c87a4035800a1b6c37d8c0f189a315435c8c570d3e039c59a40338dfe1bec2fe40238046002c0408c21184a002c00286db0d861b6436e86df0d8e0ba4ba881150aea43e423a97df01410096040800a80475fa400586c50d861b6423a8c251842306c01180010cba18f41998081268d008e18c97a911cd002e012800b0046001437d97df2a6e139404886b2804b008c01a86c50d8600cc32e8697000a1b640128b59180a30ac5fa80ef05ee43741568c310c7a0ccc15b80e50cd10096011800521ba1bec3648025077e00e2012c00b004a008c36286fb2806147cb568bfc804b01040058023000a1bec35c86b30a460c5401240418d8a19ea01cc401007100ce01180330a46002c2728035000a1b0c37d86c70aea0834b6680e080731b6c36c8074806b001401c800b09de008c37d86b90d66148c01a809116962d64020838b16a100e600584ef00461a5c00286fb006a00cc29184710d66017404880391852301c5d680ef030a427c3988797210a2f3201cc0350066001401c8ba7001613bc01185230df61acc0488c0500820e2c5f840418066001401186fb0d660c64c018f93008100e601c800b09de008c0198523000a1bec359809101de01dc039409186365dfa03bc7310f2e03bc01a803308e2017403b809d00461a5c048832a813b008c00286fb0d660be417a8f9317f5024601180050df61acc18c8523001613bc16780e10016008c3648ea502c501de3cb80230d2e01dc5fa9085178901de01c80230d2e63c43cb80230d2e01dc842838b173d01de16780230a2a001436d86dd0dbe0aa474e8f3d16f20b4c04b8bfb171e19f4a0d405d8046001437d86b30a46002c34b8c37181e479c39888fb0f2e30b48428bd4806b15a4005c6c70d8615bc36186c70ae6008c00286fb00661acc238852300ee1a5c88c800b182230e461791e70e621e5c8428bd68017008c34b803300ee0244291851f000a1bec35980351796008c34b803300ee0244291851f000a1bec359803502da080c04e803900ba303c07782f92e86002c091405d97b201dc01180050df600cc35985150a3e02445e38039040605b434b80ef05f2479c09187310fa61a2c062809700b9031636d86d90dba633c2e584f50cd502762388bcc806b11c400280ed006a301c61b818d2232427c614975f0e6100d60028035181e479c88c87312ebe30b201ac0050dba))) (q (ReplayFast.packedGroup 6 0x1a4c0cf4015803e230c00a8057007e015202bc01f11860054501801f002a230c02b8acd0096546c5244057803e230c00a888700ab574c02e40158096015402b8a71002a146c4f940158096015400a8a3900ae29c41678150802b0fa400a805b0da65474907405b858a0ef4a6f846106360d8200ac01500ae0fa4054805b0da601d60669837241e092434a405b87d2016c13789cc80b7001400f801507d202a437181fb2485015ea8c801e80ab015403a95d7012e015caac801f164254649df8b2280af015c02d8c73163d016eb07801e80af546c02b80a1007e016a050c0571432575c03ac0750142546c48b4075aa0a01d2050c03f012f005400f965300b70d541e7805b2bae25849228fd907da0fbc9b782f70b96179c08980ea80b70254ae2896c80af4a0c00f4055aba6007e02b8055002a016c04b82cf00822b341e7801f07da2c7c04ec31d21b9007e00a8057003e015404b82cf0082016cc538acc812f001402d801f00ae005404b93fd013a2c7c01f9235160d0276b23809780b6015c00a80411435016e002801f00ae00549fe82b680af007c02d8057165241bc02d805515a2012c0828a7080b7007c375801f00ae199c0258a6d00aa000c56640578096015402b8c731491015e025805718e629c202bc3cf2c8e012c63992af13e5015602d800500ae007c00a864d164e01543328b290cbe57dc79f85bf0ab21bb202dc01f00ae1bb4326801518fe2c7c2bd8581160e5abc4b74057809631cc00f801519760a2444f960480ab1bac00f404f8c1648348bf8419234a099414a401f80b62cac02780570c3e094c04b805516620d04178808b003e2bcc25884f719da1ad4a8e8ad280af016c5958097003e2bcc04e804f04a6025c02a8b3100b62cac1a082f10116007c57984b1266613dc199868b0d6901560258a7300aa000c5694055809e016c5958253012e0cf402b861f315e004404b804b14e661ac02a4057809e025c00f8af300b62cac02b809d8852015202bc253012e005402b8d4d1545015e02d8b2b2666015c1994097809629cc00f8af300b62cac50f825906da0dcc35e81290c4a108c21492571611024612c926e810b108ca7340418c16078200fc01f24662caa00fc0411546005400f8a1f1522027200fc041003e2a8a020c041166200549198b2b30ae0212020c0411656016e0d3804fa48e0272020c04100a6013c02b8aa2809f016c50f80410d2e014c00a85c10c2200c402785171f761c840d694b70482142c09086d50825013e0278697002a2b4c38c832507da144c20d83c50c4e20c202dc04b14e6005402d95051099016e020805300ae0b14551405782ba09d2020c01500ae0104671825311f204a407a89dd14e5015e02d8aa300ae007c50f405780b62a8c00a8b690096015c539405b802a016c04880970152287c211938d013b012c53940978122025c02780150b824c3c04e932f01420b24a5b80e0814334e450f807b0d460c7422d409d8d2e0054068809d059618641b2955132c902767f081b1269e4fc204bc4f71f3a1a8466c867f23c60cca048c01519c6021650f804b2a3629ca03dc67f0d02030a02dc0150b82624c00a861b00b6346479288311ba20f141e181b12612385202dc01501520b14c0a8f25063a374435192430cfe242202bc0851f91013e0028f99002b013c02d809100ae2cc4001801480af012c03d8057009e4ab4539409180f6013c0258d8b14e601ec6c58015012218cc0824091802a015c0d4804f1656043c1994015802a01ec02b804f255a2b4a03dc07b009e015c9418010809f013c63980570096005452480b314da06a453883cf256e4abc53796d513e501ee02b804b02f201ec048918d003207fc027409180f6024492889c481234bfc03d804b24a2298203dc05b009607aa02dd28300af015ca8c805a80ef043c082405d80962924ae381c680b7015c00a805b15962b4c0278015246a227c0e2405b80b62c9402b89d1029e2c8402e906f163d0176305920d0c5645fc129842315de04aca2e8a1880b7016c4ec80152ad63fb202dc04f113e540491a89c480af017402d804b0512015c97f95d312d901d6906896e80bb015c02d801500960174a808a4880bb00541aa950125f64c04094812f038e252c1d283f480b7015c00a804b00ba292402d8ad280bb0f3c02e8fed1649017600a804b00725404639828880b731cc01c40578096266c00a89b30006275a00fc04b2f0a29ca00ac04b1186015c539801f165655a401f80148083012c5398855143d005602b88c300960054539401f9186015c00f8af300b6287c0258a7306aa27640f88cd704262c2200fc0571186016c50f89d9009629cc020801f164a13ec1aa92170846641a00fc8c300ae276402d8a1f009629cc1aa81eb00220e7c02e8b09026e0dc41298081055e08441558337003e33a4147405daec65b1427b929080b7230c02b804b03d600441cf8a2880af015c027805b04e2006202dd233009d015e0208057009e012c37591a5241a182c21184430872094c2ce82b105b2491c34f899b242e295a02bc04b00ae27cc4c69475141d015e44f804f8166012c53689d306aa4c04583918d00960e0c53640419186013c0208b3101662ca200ac01513b10106027804100ae02cc4e9835525fa57dc4b740578096230c0f595f70021013e63980418096) (q (ReplayFast.packedGroup 6 0x619c040808d1132065c5108349073e0aba01ac02330e202cc025802710be3cca013c04b073e6454040924d01820842011c02b009e008cc38802b009e16ec011924b0166012c0048355004e275409580150a564bec37586c101fe04a43028adf28a619940b68101006a0e4209fc5bb13aa58d4289891f02a203648a5886a81ff0f3c08287070c6a1baa013c009016600ac02785bb2b8a492cc7b894f032625fa011c02b009e601437580b301fe33e402580270166008a07fc04f0e2e4274015804f01fe4f9c1f08ae7040e0c142fc40ff8056013c1a483372c460ad2027c04f0dda04a4059800930ce0204acb8199121605b492240898102565a015c02b00e3020402781292b2e00e2027d2fb001100ae00480b30096217c97d4009809602cc0158a310012494409340098dda0204004802b016628c40278071009615ec13e851f245658c428c81a480e3012c37386eb24a204fc09398fd032e0062027c009009602cc015899f146200e419e818700960c14ac7801520ee049a015d647009600ac144800924660064129860b234a108c91a808880570024919801904a6182c02581a90dda46942118cf1087202242bf812703ca00ac02780150b3a09fca4d82c9247e04a433f87050b8a55e4c6e9736809f06f49ba402b80961bac8d2842300e219941328243009e324c0a99373090a12ac34c87050e0e1714a948cbe80130674b23804b001201c40cf81a100561bac376866511ae33c40278537089605c487c402b833a012c004819f00e2182c121802b1ba24adc22580ff31150686025800900e20674b23819f13e232ec28d81c6833f06740048187033e48cc65d9647234a33c402781b106ce339c93e419f830e06742e982432aae14820cec0b31462061c059804b001201c40ce8a3d033e29341e58192833f012c0598071256e31fc53e419d801261c4059804b149a01c41e7819393761baa004d80500960024afb88d70dd9002605980091462061e025923505110026b23800882a3189c4ef883082970d0c8668fbb03760f020a0c5db10dd035686b80148013182c8bf8008816702cc01f81408167052c326814101660adc06a83af300a032c02d86d3306e1cf46d386cf0aee1b9c83786eb0cce1bb423f8081317e1c9206ac18703261bac05982b7300a05447e480d50a8a1bb20c9c0b3056e601432681c70dd6198c0828150830f41bc37580b3056e6014326866702a2041454941838b7a4e0a0bfcf252571058e2d28014828319340a0415da82600520a9c9ef148a59bc51b41518dce0a920a0c2b72482012c05985bb24961b9c1e680772a362822095c1b50a8609040c34009a41a0104004408994aa266409589f080830224020413f809602e209ec6112121040653e810515b903060a682e68177463400c8253020200e40ce8197040902369fc86ed04661baa041c08d15620a3404180c101762b842e292d08177279c09f813d01060304bbd8ae08107023404180bb002a279c558813f02fe04bea649268810702340608ae10106173a046c141011a00440258a81025e4bfc4f3412f80962a040468011025e57141aa93ef162d04be0468011166e3de40ae870901370f14428408d80960304570808d2bfa3de400a808d1fde2c5c295812f150102360608ae1002a279c0a8808d1ef2058c09285c302a6026a0b1cb170a562d0c54083550d821c14302867f0d02566c199415181822b8438b8151073e0eb20a8ca810b6e04f2097c355002a164438286c1090a19fc3028674818304fc0b189e7027a0304516814102c6279c0c983e902a22cdc284816f025e02344c041518b6e054438996ce8183064c0b189e70182060a0b1c163300a05420c9cab107d2064c0cf850928c1067e0b1819387d235c45588c852cf2279a0bfc04b027a2a020b7d571293d05060258a8125f605042da808300962a040b78ab11ae222220b7c08315c2586c0b140838096020cafe817e810716d459b816f156206d42a18241010617540c3ceed005d048638a812081072cdc2da801102ba14c40c38ab1036a2bc40f385430105061e0b78b3682ff2a041aa80112b8a0dbc0bf8b16830700fc58b416f87a6178c1d4906d0b9e1c240d185b52d3d058e02583cf166e534c1e783e9002a4dbc2da85370b8a058c2d34169a6da00520b1cb3715c22a040d194d3002a06d4b058ab082bf5cbc50292430aee1b54367856e82bb2c5c025944d1501032e0da85b5058a29941e0963b1bc23eea046cf79166e0054a6987050cfe02345a1868104ea0cca046c3c51fde279c01f8a2d231a2bfc29792e911da023492b8423086e485c86782b126de0f5c0658c90811b053c7f789e7007e28b48c68aff011a04a4a4f93f915c1054e57083d907b60f14383867f0411026e06b89e70a32026c00a955f162e2cdcb6883fd130105460018b428283279c094813724d22c5a09fc04b150104f6a3a8b16827302a41628d39302a3c9413783311ba22642002c005076d0496002865e824700142fa4121800a4da2089c00532dd043e0028cb8821b0014af840ff800a522a07bc00522bd03d60028eac81e70014bc740eb800a0fda073c005205503960028e6081bf0014bac40d7800a57b2062c0051f31030e0029002817b001438040a1800a1b5a04bc3a702be39f202ec5b30029015e83f82d11f0d0156002963e803f) (ReplayFast.packedGroup 6 0x7c90798372d3a3e8c0708d9303761b3c1e091b301920a5c2349176803f0c7400f8083058a1b4c308920b00a6376424d95770cf1039616280cb01ca552c07e86d3039e036207ec697019603949b187192a960b1490787d5306e1274afd8dd103f205aa072c14b0d2e007c162920f0faa1274c1a813530de0bb404c816b01fa476c6e880e50c9e11f20a5c2c50da6185c1e181bd257104d616287d5306e12740a58719017a166c4ed92428127054409a812f0282024c0b741f98a6e1b9405041cf837a0f0a0e2d1e303bd04060808221013506be97d80328307054412c8152810f00fc0434121aa0e09b2078c047014e12e40178183022e03c2043c2c529fe04841628087078a073c0418e1b03be181c12986250e121c1c0e285c50cfe534c90780150da6185c0d794ef257107de1b385d68243008c4e682c51e4a008c4ed851507860d04c7786b481b7024c1f78140810f0d0404398050e26492c1d185250d71021e1a08713213a0b147584023809607dc06d82bf153a037424383450e2a008c200861d23663e1467691590551008e129964701063cfca9795f70022048404381f92a9206941b98151004603020fccf3f024254bc092803f0b8504861a287151e7e094c0908401002a0f14a69808681b707dc09283450e2a0bb417581f901b60374897986f1d16078c20091b3073e0a84637801083f307dc0928ceb04c621cca3586790c2e04842e0850f093d07de1a287152f4907d61e793f3020a0d5419a870680130024bd140838012020a04bc009012d01ee004807a832b00240ca41f1801208720f7c0092f05003e004800e83db00241ca40c980120322008c0090021024e004809280870024021404d8012013203cc00900f107ae00490e083c300242ae41df80120cca0eec0092c31075e0048b2c83a3002464041cd801251ba0e4c0092fb1071600484f4834b0024b6041a1801233820cfc0092cd1067600488fe8327002443b4187801219aa0bec0090b0d05c60048a9482db002456d415f80122bb20a9c009141905460048a5e8283002455e413f80122c1209ac00915f104be00489c2825700244f04111801227b2080c009132903fe0048a5281c7002452140c1801229aa05dc009142d02d60048a3281670024513409b8012282a046c009167901c60048a9680d70024500405b80122ada027c009153d00e600489bc806b00244d74033801227f2015c0091349009e00489ce804b002458e40238afa01aa005c46b091e5ac2004c0250012002c01c401ba8ca005200cc53100290026004803f0016009405980190096006c01180152ac600242df955b0011008e00580b50011006e00580250166006400d8227151e33e4869401b8012009400c85bf00125684059800b009628f41448a4d29621bb200cd80500320024059804b004a008c0138a3d003602cc025966f13ed009eaac80088047002c00480b3151e4fb4059804b00163f2452640198012002c059804b004a16fc00c955b1499006600480250b7e492c059804b0046006c4fb83250031008e05986eb248e4ef41aa800326b63f6200cc09b07d9002e01280090046349c05d8009007e008c1a5800b0e2a0024693817d2abe006402581d7004e012c00580090046557c693801901c60d2c38a8d19219e0f6cca4402795720022011c023004e00248c6801904a6491c004918d0166009c015804b0032094c01986eb002a09ac00d89f714b6267c5dc869b235900ce004918d0032552c0259269017604d2015d77b0011009e005987100125abc059804b005659c40598026805702cc025827d004f0d54376836f02521472005c009001662342db8717231a008c02592f92c4a3c3494b98a1275617648738a8900320a0411f8135073e3ffa005c00b004b227c004400b801602cc01297230696009a012c00b004a0d2c059804b147a0f4c013c7070cfe601a005c0b30046012c004800b004e28f4a89940f0029009e0058025801214bc01286ed0dd655342c0841f0b7e02ea012c0092a2604bc00a400b801214bc059918d00962cd495b800b319243e400c8ca12ab9008e01f80098046591c01380390012009401380b30056253c37386ed30ce1bacc028553020900ae928804f004e008c1678009016600ac01a8a9b1a621bacbc58033162900d62dd924b0046009c01286e70dd612fc09c8a6500b61b942348560804f013c02a802a804b008cb23802300e2020401a80272f1616ec046826f088a0094065805b13aa0ebc6e888a709da1cf47d5408d804601c4013978b006a0234012c023009602cc012408d827e032c69c841d02bd009e01a8081004e008c00480b3011a094c376857b1216030459a92b7020903061a0814f256a0baa046d247001100d6038802300121ba4129905500460cf41cf83fb078a3a2cafb98ff0166042c374826f006a2abc1f0905328da149cb988aac806b275406c855e804f009c011833d00125414c5740278166008cb2382cf00122b0c013978b162a00e41aa83cf0dd616ec1b79247006604a41298a9b309210740f640278046591c05980348047008c6398008804702cc0118a13004e2b0c01c83cf009e16ec92592af162900d61ae8ac2804f02cc011808d0e2e00d454d80270182585c9688305213a0502060c00906ae02cc0258110804f57f40134035806a0236059804b0dda)))) (q (q (ReplayFast.packedGroup 6 0x5c12d80170b92068c382922d0cfe1a0424281c4800b012c00b80c10512002c00285c1018a1c6400dd5b50001005e0da801a800b012c14485c9002e012c14485c900160f340a89317016e012c00583cd05120304a248081073e0224c7c814d01b255bc0ef909105160012005c04b0512030400581a325d606d2005c0b70082020c02582890182006c2e4852b0016072400b95f72892152a00bc04b26de03fa005c04b0512172406085c110f2238ca2486d10da61b2c28a862713aa048a002c61100960a2406094492b361b94234930701023fa434881cb25b243f41574001816e06c4120800101a600140f38eed267200c41478017077e0f0c07580f7013e275482e80d9001610f473b82a6813f00c4845809f0d9607bc0a38570813f3b8401881df01ba0284c0c84670385005e36a80fd1ba1001606980b709224ce2000c0b7003607a4776800124f6001404f80f930ea105c208847a800b090400b80af0a160d9c0524001816e3bb40f4801b000208b406783db041a02bc263883102de4522000c1e71dda07a412080e1019e03ec07c800501ee3b840d88dff076a3bb40f38241021204544ea80110226077c8a680c71c0e000431d8e048213048c06c91490cea1944156400583d2079c77680e101f6033c12083bf07f61b4c1b391cf000a4522070c0b703620384057850b1f7626d436983671ba24524084965f02cd006e0fd80bd0362006c109822b043e13cc1be41b185920f0c1e086d32fc9006e0fd81ad048207a40f38eed2152374401783c3003604544ea861d041e004407c87c118c906b61008211043d05d604680b32bc20a220b9c08303be1a9c93881732a4502de0ba8055037e06b40d882512446588488e80b684a3482c0ba835f003e0d4c0df8055300a53d420e8d38837f09440ba81bf02ea16ec776825704be015493e92850d9e33fa12bc25701ba082ca3d850730ea281212fc1750b761b541e182c104be4e7c7768ee084bf1b540ba805524f9095e0ba85bb046605d40dfc0552e5d05d60ba81fb036a0b1450280bd0782084c04385550e3105d60ba81bf058a490c1e086d3078a021c907808d0cfe0c9a0dfd367010605d41629243078201ec369835f078a157c00f8327049d05d60d681b104ae0cf41628d4d167258ec95c98370cf6157c20b822d037e0fec9dd839f02e9095e12a825726ce093c041425b8b923fcc012425792725b7c33f8bb884ab012c00f4251858a0f0205bc0b7114d081e99a81de840b081410380e0845706d40fd822a849f01dc0b641ef81ba034c74141ed82a64ec40a840b1816a4ec41e640798e2e42740f781d903da436412681ed03b202c4b1b804b0e2e003c94b807883df02c42fd41ed81624b420ecc04b2c6e093400f40b1b31202c49f341c181aa1c1209ec02b001e076a058c04b2c6e092c38b831d067a0d2419b9915027a0704126803300aa02c4015800f00f20b6c15881d9034607b497183c10756038a0f6c20f0b99070602596372b2604f419e99150692093446d80b104a104f614b813d067a07bcc46824f038207b419e963700960154128c00f00f1093e38b90170886337c7ef904c83db58dc00881ef311a571419e81c12c6e012c678964503da01e2126c24b25f507beb1b833d06960c74025808303be092c12681ef276202e2126c24d01061a9cad480b4849b56a41e6424b809601549f681292c6e02240d24203840641ea124d055009d007600e832c848731a427f416383f2058a0ebc03303ae06ba0c0c39f0021003600684651c2e060466940858352020c04281c8836717ec28f801f04860544019802b079a51b40ef81b3242e108cb62842303924cd404142438196645407f40cb803e00cc065822f8a360f32065d53b019503561e6867f0d02077c10b91e2819700ac14480cb045e515c09480d50b924bac2c98949018108be0158289003e00cc8ff81508197068c11780cb047b0174119c195002908be00f802b051208840d18151001e076ca43815d034a065410e8485095a12bc27b9910845b162c2f040158b4e0052115c5a90029087e2d58014843b16b400a4217892e0052109c49b002906ee0dd80148423127400a42098b360052103c5dd002908162ef80148407174c00a41bd837a00520dac1b50029080629e801483ff14fc00a41fb8b6a00520fcc5b10029073e2d78014832b14dc00a40c7862e031a0c9d519032905be3728ce4821314cc7f540058c26001207ec6170825010eb9881de803f007c1e680fd0cfe010c04396de8087591c00f83cd004603fc07180430512042400a83cb01061c240a58257007e0724312825304023fb401541098796534a021c01f079a008c07f80e3079603f433f9805005600fc68480c1002a010c29583b11b56165a07ec01f079a008c9de80fe803f042407e816f003e038c0e7816f01fa042400f819282df03f40b786930325073e15e807a81fb03f403d82b1058a3c1c07140fd807e0054060852b01fa064ebcc80e282df19fc340974d03bd037e06f92b88213591c04182cf0326077c02986070d024b3c322946d26f61a8c1818203277a042200fd917003d05aea3180e2829717142e480d4826b13ec0a840fd858a01ec07e84850b2e068ca5783c081fb1f544078611078a0396a3681de8197521c144401f81ca34e406591db211e03ec71c8697058a) (q (ReplayFast.packedGroup 6 0x3400e918d00960134029819f00521714382867f007e1bf40fc97f7007a43941068ea50da62374b3e4029803a0034025918d01060134029819f078a14bcb99824f007e1bf40fc85c9012e1c1497480810cfe00a4cc086b126825c3c7d0403f801a00fc04191bb247a108c0949523035d014e0068083007e007429787090e0e171433f9733049e534c0fc815d02c646ec785923d0346045c65e842320d63854a9182cb00d5013607f80d32bbe032a01dc00d002600fc025801d231a4fe403c8715069600440eb803b02a20a24015800f0436076c094839929d6485a01dc00d018a020a009c01d0b7e0494297960d029255f421b8aeb001a020c01f804b231a04a47f7802f000a16fc1d3819f00260c740d783ed2bfe03fa009c3df002608fc02684730559004e0258ebd055e091c7a98013035d007601f800d00765b14c468423010600740ef804b011d0076297801d0f020514c64803b07023c3423486e50b6e185496e403b80a61b94234803b088e0e8201dc01d0a5e014c3c08157319243e47e7815523524b5401f918d2e62065c01d81aa80a7227c025800d007e020c0ef801d025246340ba80b103be020c02981ed0d0234aa00ec00d007e496492b80830846012c00e81df011f181c312949d03b9007691e81f90a5e4be487c92d5041a28bc01d822c801b0cb437195d12a3200fc02588870dc614bc3f2846d0f021bf4233819b23763c2c239800d029209a497080c305523e8c70a400d9186012c371846d0fca1bf48dd973908e614bc7858887007e066c2338781231a5464094801d02c23cd4bc38c830da6045c06388ef052e58847d1927d09fe140c00688a1044632fc4d3821b011d031e1548f8521de47f412140c584b20d6a05ad785010502be7839799056201ea052c0a5300a06ca052c1a9078a029407f834b27cd029606583cb016a038a042c4230392021404183cd26f6081a050c1a3036a3a540714041a41a094caba86012a1500c601a8137009d002e0058001033e1c2200bc0dd0511002e02585bb03f61724000822702da0f2c144823107da2c6c82a82d1016500060008055005a002c0028cfd01410006002860b002e002c018800111c605b42dd804b01fe57140dc80108003005c0058031005a14ac00081f5099d0006002860b00020c94906825304ee099416c82b103ee19ec81891a4805b02dc02080048017562c002c0a5000a056c9e940058096005c05a8001010600c4016800b013e189412c8004801700c4025800b01b2020c0e48429015d029606c804b016a02943088017018a1b3c6e880c70e32470401888e30059031e3088edf0d16105c32b40c58016005c0148113014b077c00580830096005c01480c5006214ac98c802d25d60d4c11d402d816a020c000951b051100a6014802d0149031605a80830002031c0628288818f237cb0040c581b2005c06994d2801702d400580d9016a031438c852f01d61aa406340eba4424ffc57489e913550386afb801081bb04d41e640d9816a03648c6800a81b3038406c84232af9036606e80b501c2349c2df80d90096020c1448151079a13ec66c98c503bd038605a80050096037400080832a36072206ec0830122000206cc0d9029a022206cc0b51fde002c06c95f70002037430b8031014200140d191f9090a19ec15883bb021a05ca06ec0b51fde002c06c905d0052029630c80a481b306d40fd81ad04823bb482e40d78512512406040d3879e03fa05ac04b0106601400080b52a3608ba05ac05501060004a8d80fe815f01dc0a040a5805e0b2c70a867b09da61d203ec04b01fd000605b804b0066006404d800100fa020c0d48003016901f605b804b00660064052401ba41a020a00cc055000302dc057800101ae054c00c80bb0082020c21480170a56006c48c854a80370004afb80ae8003000405b8017003202ec05780b30342170400d4001816e02cc00b85c9015e006405d807d02a6170406b95b3000101f605b8017003202cc03e80831d122464057860b241a18ac21c81e480fb128405b8017003202ec0578429191a246403e95f7016901f60578019016e2464adc861b0166005c2e4937b03be636c2348a2100fa120423f810321fa62ba00cc0b7003202bc69380b5319203640ef4019836a006457880d281b302dcab780b281a716fc0da81ad04825a440f340c7aac210ec7c789e908820902057c0b7013602cca438016813f18144714031816e02ec02580c1013e00c40ef804b018254149d14031806200940578055277e071a018c0b70176012c0608017300a010404a80830b9200c4b0395c8815f0254ab780168143005c00086fd014202bc01285c90e0a534c33f868100f60f140ef83bf07fe10048f186cf18f502be0508005002e4bd4008839f12722b3a050c6fd000a005c04680950a5657149f980110c0a0e7c4278acf078a3eec383946d03de19fc9fd81de8017170400580a101ae0002050c0b7018a1c640208083000a0284052c0770135028605b80c50e32010404fd51b010500c605b8017017657241a98939077d002e0628005016e005c0d1800b0e3201040418031013e02ecae485c91ff9027e9758016806302cc04a82590a5649bc2cb8423090a1454658400b8346001400b800b012a0d5429595c50d82165c0088605090a247c33d82cb036e4172005c0d70346) (ReplayFast.packedGroup 6 0x240108018804f00640258025001e000400492fb0512038c010d51303f60492007c04b00120084013800f0096002400c8023002e4bec071802b051a171404b400f80960024010802700320024011804b004a008497d802b001e0a240ed821b0301009e1cf81a4804b008401d80088043006491380088033006400b8001008e094c025804d07990066267805b004a021402d801900422a4426740218042020c02d804b079a077482a40218032016c02583cd30c2415200cc0090096009409f83cd00ce61ac008839f00420764046833d059e0d540208195004e016c00c804704a60132013d06d051a068c2e28e8b0029008602583cd002e016c1ab8021010607741b64021802e016c1e98f0700d21c1a005c6e9002100260048021099e009c0058009004207347e4803f00b5009e004800b0042133c0e68fc9002e016a010c02106d6002c01e8003004301f4025800b2dba032a005c0010015007e01080e48017067c013801f00162222013c01f0012016c0018170803f007c000804b01c5007e025801e80431c1c33f8f0705625e5a00fc01f01fe00241e683c7255e00ca004c04b004e00a400482890042002c01680e32a264dbc050809880430a2400f802b002e05aa004c00920aa00241d4819f0042009c014906b22c63f241f783ed05a202cca89934b248900260138029001200e4016804f044e61ac03740398042005c0048079009d008601380290012008401c986b00ae01bc1134079a9d200d2037c19f26de4ef497d9245020a41cc1f785cb025a074a02bc0270042067c58d40398042009c122804e8053009c02580290072038c1e595df014900e600f80168053009c0d480770105009e01481a90106012c07f802702e200240cf9163056200e48518624807306a4041825304b253fc04d40298096071c013817102da00241e9951322ba0a340ca81a30b8a087400a848500ba07ec06d819d2a1e12aa013c021002d0026025800901fe009c04d802102e201e400480270136071c03780870281009e004804b01fe108c014802d02e2009c82a40298096002407f82cf038e00e4a59801702e10026211804b001200b4014804f0182091405d804f016a064c31840298012108c01480670096054401680e307966554008981107da02741444029801200b4014806f00ae021e211842928be020a037c4232a85015e122807080530024000802900d63f242a381f48053108c923802784a609640144009813e009c05684230012005c047400980960024053944d0022005ccaa8057026e01bc0494057806a021c1ab8056814f00ac06582210b8a17bc2f880a7289102b601381a9010610a404f804b015a00440d280b10352020c1b98519030502c63898151005644bc10c94ba8013012c14480091f92005c11340ad88466572013c09f0096009c0609679002e013a053c4f72455027e010804b003e027c053803102f600d2053c04b048a007a04fc0210096007c122978b044d02662e28232812f41b4b9381a30479023e035809b01660404a304087a0aa00c41b9402f835a087c0ff802e810b52cc0884067884610a40334079833a3f22033d1a50105014e01a9475009d01360f094c2808f3bbc010c03f010e02dc162880f2dbe482c1e083670042011c067817f068261ba023d6df0d1a33ac5c180533029008634682c505d6273469c834701ce0084104403f80f2019cb1480b72c8e01341628083010a423cc37825300a2011c7928dd1005e490c2c78117023a077c0479697003e510c01f408f874e0a840cc408580f2019c23083c5058a3764369907080f3019c05b804d058a34e4c0a96213036082c14f829d06f20322033c0b7058a203cb6f83bd078219b4276806700eb0b141de836506ce5b7c40784ed0782014c03a81bb0042029c4c94021815a0084c3a4075858a0ef41b396df101e13b41e081892ed23e8c10b986e80a70b141de836707820214407404d858a014c36983670cf601e41e08075009a021606780992ed208446e84075858a1b4c33b983700cf34e4c0a82911f460cfc03a86d3058a19ec0c48067037501e616280530da619dcc1b867b2c525ff43f9914d02ba013469c9815052201d4033c8b328490136026812080a70b144c8920b30360344b10831b30de605433c804d892a03c2021c7ab023e05da00bc001002e00341aa804303a25724639808280874bec00b40418a56027c360403f839a4bea01ec19d25f500ee1cf80788037094c12c801a805318c4041401d82be04dc09740178096005c026801d0cfe496a00ec707078a005c0268715214d005e00b83cd009a00340158033003a0a24014937b0e0a077c33f82748053086c00883cd0bd2172401d80d50052485c0a8403b8e0e019c3524029879a03540e481510082020a00ec00d079a013438b8029003a17140d985fb078a1c0c27b957e8053073c101401d84961c5c060949b213a021200bc04d002e1c5c125909d0279005e006802b009a0a2400e81950052171401d8011034a035c0ea94d50346005c02e801480770a24014803b0be6052c00b403b8b8a06541e685e52a52077c3408707259e1a941e280b9063a0e7c8858cf1037a0052014c3cd2dda07040a8401d851200341e680c124d617247d7944926f613dc021401383d60f4c0f8400d913e00340a7801c801b00340ef80130076))) (q (q (ReplayFast.packedGroup 6 0x86c01c4007801a012c97d8001003600dc00a82cf02f201ec198807900e6005c023805502ca363c63a8db31b2e4b2c3bb8723205a1cac9d793611b6a001c0268f1a802f01e402592fb0002006c00b803f0c224c2432c40178002012c97d8179002e00a451f806528c1005e97d804b0002006c03087068003003400a804b02f2000403d833100f201cc02d80591a72019c11486d306ce60dc3ea95bf22ee22cc0b48075008631ba000c015058a605400b800100aa61bc0298074802f00548478071302a0144162804b002e007c0fb92b90932104420b996a803f6054162807500a6007cc3780692299005e006908f302a014416281792dbe385402181f702ca31ba00ac0270096003403e92fb02f2009400a803d13e20c9400b95950511005e00689f1007a050c00b4025804a27dc192803b277e005a01dc0250512018c1f84015a5f6005433080170512017c0bc82890afa00a400e86fd0076086c01c950d009f1e049d290f8807749ac6c281950f01005e027806d0051005600792fb051215f40bc8621256215342a784230856109c29486bb0a5a188caeb803b002e017400a407d8096009c97d800f051201f402fc00d044a05e49ee89f126de15f402f407d801a4bec0078289007a15f40c8406da0e60c949df89f8804f012c00792fb0512575c013405fa4d6171402040178b8a17b42f784f709fa13e410a95f5090601b403d801700fe063c78e820500be10d41798ec3027501060ca801d0dfa005602089ad00290046006801080c3012c03e80610d02002c013407d80c2012c0098127001e575c144406180c21a04006803d0016004cae2802c80c30f3c1f686852a420184922835525f60f3c1f781f320ea5d240ac4067a11e5b7c90782c500ce1b4cc0d40178536005a022c045002d01ee151801680f30a5c00b4073853a005a038c2a1002d015e1f7803c8087082c021803680130f3c02b8009026200f2026c03f009901be112857d0079002600481fc80870024021406b801204e2034c0090199019e0049620800302ac000406580122b52031c0091cb5016e004899080b300244e64057801226c202ad6530001014e0049628809f583c000404d9fc60002023c70f00010116378800080831b8c000403f8dc2000201ec009038d00ee0048a44807300244cb403780120f7a01ac009128d00ce004894e80630024481402d8012254a015c009129900a60048a4e804f0024528402580122932011c00912a100860048912803b1f9400040078002005c00e82a11b220a6c6cc82371b8600946d19519000e00846dc847308d236dc022861f04ba1ddc82d902d275e371421a92791b3d00860128da3002e007414d8d9905ee0a846c88dc30c7a47743be878520961ec422e976509ba36ec6e292790ce2367a003c017003a0a846c8829b1b32370c0128da3059e0b5c0038f5300421e143d8802308e612e46dc80e91b75008e00080210f0a1f7400b801d05360e943f286fd059e00946d182a11b220b5c0038727274a4acc1688d9f2a32370c6db84350c3e371434d81868043000400b801d05360e943f286fd059e00946d182a11b220b5c0038727274a4acc1688d9f2a32366411b8dc3276e4ebc6dc8dc508e610d200ec0011b861b8c0128da30096005c24080210906008c14980591b3200743948027205a0b3cb9d80f5046a14a42b2973d1aea18dc1c486c0803b36fc0128da318ee03bc00e909e804f00040128da3002e008c1498d9905ee120423384692a3231dc0778dc30e521cc482d879706561a6c6e2914105fa367a011c48108d200946d18c7701de370c6c882a9006e01cc394905b0045009600480171b860a5c6cc829d1b220a8c01287290e5e40d4816879f275e37140138d75071636bc031913131de35f2013c48118ee15a46c18dbf1b8200742f3817c804b009400b82a318ee03b46c14025802e0a746c882a3227631da011c017052636440328f851f9208e46cf40218002005c1d286e300425a546be84810ad215942418fe3017e370423384430dfa0054c3a858d1b7500866d18c7701de35d463b8dbf030a427c6788729020e40d43f68d8280230044482401f8012118200ec18d0316360a00dc009079e50ca00cc009079e071a00bd7390001004eae980008023000408d80092a02071a007d2830001002ea8c80008013230c000400582320a22000c00d0012005c0258001000a038a004c2550003004c002800f00d600240088227000200d4018801904a651e404581db0436002a007c0110002003c04a94750255003e0008017001e1a5c16292fb00f61c14383814b078a007403a84fb25ce6052009c2cf002e00140008052802309340044005815e003a000c0012c8e000405b800500120154007836b0106006c0098cd903be007c008839f0dca0204374930731f2037a00fc083000202dc002804f003601c4214800900aa089c2be93848037000405b8005009e002419e96e704a6042caea8010800b5e740008009067a0bac158916307660f140d184010dfa272a000c005034e0002009c22709f601c2000c0010031001600280130033006400895d504910066004835526420222009c00501060964035800f06d6004c00f400f80120064011800f0002008401280bb009e006c82a40258042009c00c800902660382010c025001e000402580e30512) (ReplayFast.packedGroup 3 0x6025800d0012001c0008133007a003c7f8800480130034003800102660062003c00d001e0a2400a800702f20004004801b025205a400e95b52c950056007828902f21c242e285c90081001e006801880034bec0258001006e006c0078289000e36c4006857d00de015a003c00d002a4bec0258001006e006c00780170512001c0bc95cb298e007c038975100920bc4175811703c602f402280f30ce600bc7f892f70079007e006817925f60054000800f009600dc00d801f2c8e531cc9c88a109061ff4899401f801a4bec0258001006e006c0078017000e00540bc80a90b824b5a00bc00d051205e40b28d81044a)) (q (ReplayFast.packedGroup 2 0x1600480010009000e0258001024e001c0048003001a049c01e8033006a10a4007802b09f63364011801101220082008c03f08d218542a0801d0dfa013c36886d50a76424408792b900f2028c17840098002012c093897f00ee00b2003c0010096001c0089475024d001e000890d006200160258003024d) (ReplayFast.packedGroup 1 0xb0026000402584070002012c09380050066000ca8d80208007000400180070096049c0048a9108590026003806b0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41543 : (runProg 6 (evenMask 217) (s41543,get4 s41543 0) p41543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h100 h107 h108 h116 h117 h118 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),Z5233,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6486 u116 116),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z7252 u28 28),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4383,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z915,Z5406,Z915,Z915⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6754 u28 28),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u63 Z2830 63),(R (R Z7452 u28 28) u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4735,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5744,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u36 36),(R Z6913 u108 108),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z7684 u108 108),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z551,Z4892,Z551,Z551⟩,⟨Z1338,(R Z6094 u116 116),Z1338,Z1338⟩,⟨Z2261,(R Z7073 u80 80),Z2261,Z2261⟩,⟨Z3503,(R Z7852 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z5292,Z774,Z774⟩,⟨Z1706,(R (R Z6554 u28 28) u108 108),Z1706,Z1706⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7303 u80 80) u108 108),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z289,Z4451,Z289,Z289⟩,⟨(R u84 Z1010 84),Z5561,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,Z6795,Z1924,Z1924⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7501,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),Z4782,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,Z5818,Z1191,Z1191⟩,⟨(R u100 Z2074 100),(R (R Z6942 u80 80) u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3322,(R Z7730 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4947,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u84 Z1438 84),Z6178,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2336,(R Z7114 u108 108),Z2336,Z2336⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4203,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z5337,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1749 100),(R Z6638 u108 108),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2632,Z7364,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z309 7),Z4567,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,Z5610,Z1054,Z1054⟩,⟨(R Z1971 u118 118),(R Z6845 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7568 u28 28),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z467,Z4821,Z467,Z467⟩,⟨(R u84 Z1221 84),Z5855,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2136,(R Z6988 u108 108),Z2136,Z2136⟩,⟨Z3382,(R Z7754 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z647 u69 69),Z5009,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6286 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),Z7164,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4285,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),Z5374,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1792 100),Z6715,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2667,(R (R Z7424 u28 28) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4663,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1103,Z5641,Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6890,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z7635,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z487,Z4860,Z487,Z487⟩,⟨(R u121 Z1270 121),Z6010,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2226 107),(R Z7018 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3441,(R Z7791 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z687,Z5040,Z687,Z687⟩,⟨(R (R Z1602 u91 91) u127 127),Z6366,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2451 u127 127),Z7203,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4023,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z5244,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z6506,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z7258,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4409,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z944 84),Z5510,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1893,(R Z6762 u116 116),Z1893,Z1893⟩,⟨(R Z2848 u53 53),(R Z7458 u80 80),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4745,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5766,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z6922 u28 28),Z2058,Z2058⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7693 u28 28) u108 108),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z559,Z4921,Z559,Z559⟩,⟨(R u27 Z1355 27),Z6122,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2268 u36 36),Z7083,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z779,Z5298,Z779,Z779⟩,⟨Z1729,Z6570,Z1729,Z1729⟩,⟨Z2596,Z7338,Z2596,Z2596⟩⟩,⟨⟨Z293,Z4463,Z293,Z293⟩,⟨(R (R u84 Z1019 84) u116 116),Z5569,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,Z6811,Z1937,Z1937⟩,⟨Z2912,(R Z7512 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z440,Z4789,Z440,Z440⟩,⟨(R Z1203 u20 20),Z5825,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,(R Z6955 u108 108),Z2083,Z2083⟩,⟨Z3351,(R (R Z7737 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z621,Z4972,Z621,Z621⟩,⟨Z1447,(R Z6194 u28 28),Z1447,Z1447⟩,⟨(R Z2345 u125 125),(R Z7130 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z5344,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1753 100),(R Z6666 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2651,(R Z7388 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z4583,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1064 117),Z5615,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1976 u118 118),(R Z6852 u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2953 121),(R Z7588 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,Z4828,Z473,Z473⟩,⟨(R u84 Z1225 84),Z5958,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2151,(R Z6993 u28 28),Z2151,Z2151⟩,⟨Z3388,(R (R Z7759 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z652,Z5015,Z652,Z652⟩,⟨Z1555,(R (R Z6310 u28 28) u80 80),Z1555,Z1555⟩,⟨(R u63 Z2404 63),(R Z7173 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4291,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z5379,Z897,Z897⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6720,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R Z7434 u28 28) u80 80),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z337 7),Z4682,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),Z5711,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z6894,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z7647 u28 28),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z491,Z4865,Z491,Z491⟩,⟨(R Z1282 u91 91),Z6030,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2233 107),Z7028,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3447,(R Z7819 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5048,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1606,(R Z6386 u108 108),Z1606,Z1606⟩,⟨Z2463,(R Z7213 u116 116),Z2463,Z2463⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4031,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z754 u80 80),Z5270,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1692 65),Z6522,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7279 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z269,Z4430,Z269,Z269⟩,⟨(R u84 Z997 84),Z5516,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1900 117),(R Z6781 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2863 117),(R (R Z7479 u80 80) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4768,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5772,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2064,(R Z6928 u108 108),Z2064,Z2064⟩,⟨(R u126 Z3303 126),(R Z7703 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z574,Z4931,Z574,Z574⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z6138,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7090,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3546⟩⟩,⟨⟨⟨Z35,Z4097,Z35,Z35⟩,⟨Z783,Z5305,Z783,Z783⟩,⟨(R Z1736 u36 36),(R Z6594 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7348,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z297 u69 69),Z4535,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1023,Z5575,Z1023,Z1023⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6820,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z7522 u28 28),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z453,Z4794,Z453,Z453⟩,⟨(R u84 Z1209 84),Z5835,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2115 121),(R Z6972 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,(R Z7742 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z631,Z4981,Z631,Z631⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6210,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2380 126),(R Z7141 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4241,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,Z5349,Z859,Z859⟩,⟨Z1757,(R Z6682 u116 116),Z1757,Z1757⟩,⟨Z2657,(R Z7394 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z4639,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5629,Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R Z6879 u108 108) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7592 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z479,Z4833,Z479,Z479⟩,⟨Z1232,Z5978,Z1232,Z1232⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6998 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3415,(R (R Z7765 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z663,Z5029,Z663,Z663⟩,⟨(R u63 Z1563 63),(R Z6326 u80 80),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2423 u43 43),(R Z7191 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3753⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4301,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z903 84),Z5394,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1845 100),(R Z6733 u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2761 117),(R Z7443 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4687,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5726,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z6898,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3104,Z7654,Z3104,Z3104⟩⟩,⟨⟨(R u107 Z523 107),Z4878,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6046,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7038 u80 80),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3471,(R Z7837 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),Z5198,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6406,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7227,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4042,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z770,Z5285,Z770,Z770⟩,⟨(R u65 Z1700 65),(R Z6538 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7295 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z285,Z4442,Z285,Z285⟩,⟨(R u84 Z1002 84),Z5544,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1909 117),(R (R Z6789 u80 80) u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2884,(R (R Z7485 u80 80) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z421 65),Z4777,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5780,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2070,(R (R Z6936 u28 28) u80 80),Z2070,Z2070⟩,⟨(R Z3315 u127 127),(R Z7723 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4942,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u84 Z1434 84),(R Z6154 u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2325,Z7102,Z2325,Z2325⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z5332,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),Z6618,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2619,(R Z7355 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z305 7),Z4547,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1047 u53 53),Z5602,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1957,(R Z6837 u116 116),Z1957,Z1957⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7553 u108 108),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z460,Z4816,Z460,Z460⟩,⟨(R u84 Z1215 84),Z5844,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6980 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3375,(R (R Z7750 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z638,Z4986,Z638,Z638⟩,⟨Z1487,(R Z6234 u80 80),Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z7153,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4259,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,Z5366,Z882,Z882⟩,⟨(R Z1788 u36 36),(R Z6698 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2661 u116 116),(R (R Z7413 u28 28) u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4654,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5635,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R Z6886 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z483,Z4852,Z483,Z483⟩,⟨(R u57 Z1244 57),Z5994,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2185 u108 108),(R Z7005 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3424,(R Z7778 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5034,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1581,(R (R Z6342 u80 80) u116 116),Z1581,Z1581⟩,⟨(R u107 Z2432 107),(R (R Z7198 u80 80) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3793⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4306,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z907,Z5400,Z907,Z907⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z6744 u108 108),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7448 u28 28) u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4703,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z5736,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,Z6903,Z2038,Z2038⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7663 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z546,Z4886,Z546,Z546⟩,⟨Z1322,Z6066,Z1322,Z1322⟩,⟨(R u107 Z2241 107),(R Z7051 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3489,(R Z7846 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),Z5203,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1650,(R Z6442 u116 116),Z1650,Z1650⟩,⟨(R Z2501 u108 108),(R Z7238 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4010,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z5239,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6494 u28 28),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z7253 u28 28) u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4391,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,Z5409,Z917,Z917⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6755,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u63 Z2834 63),(R Z7454 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4738,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),Z5745,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u36 36),Z6919,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3231 63),(R Z7688 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z553,Z4895,Z553,Z553⟩,⟨(R Z1339 u94 94),Z6102,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z7077 u80 80),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,Z5293,Z775,Z775⟩,⟨Z1712,(R Z6558 u28 28),Z1712,Z1712⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7322 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,Z4458,Z290,Z290⟩,⟨(R u84 Z1013 84),Z5564,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,(R Z6796 u28 28),Z1925,Z1925⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7502 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z430 65),Z4785,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,Z5820,Z1196,Z1196⟩,⟨(R u100 Z2075 100),(R Z6945 u80 80),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3323,(R Z7734 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z599,Z4949,Z599,Z599⟩,⟨Z1439,Z6182,Z1439,Z1439⟩,⟨Z2339,Z7123,Z2339,Z2339⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z5338,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1750 100),Z6642,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2634 u59 59) u179 179),Z7365,(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z310 7),Z4571,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1056 117),Z5611,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1973 u118 118),(R (R Z6846 u28 28) u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2949 121),(R Z7574 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z469,Z4823,Z469,Z469⟩,⟨Z1222,Z5860,Z1222,Z1222⟩,⟨Z2138,Z6989,Z2138,Z2138⟩,⟨Z3384,(R (R Z7755 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z649 u69 69),Z5010,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6294 u80 80),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2396,(R Z7165 u116 116),Z2396,Z2396⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4286,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z5375,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6716 u80 80),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2668,(R Z7425 u80 80),Z2668,Z2668⟩⟩,⟨⟨Z334,Z4666,Z334,Z334⟩,⟨Z1105,Z5644,Z1105,Z1105⟩,⟨(R u71 Z2010 71),(R Z6891 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7639 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z488,Z4861,Z488,Z488⟩,⟨(R u121 Z1271 121),(R Z6014 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2228 107),(R Z7023 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3443,(R (R Z7792 u108 108) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z696,Z5042,Z696,Z696⟩,⟨(R Z1603 u127 127),Z6370,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2454,Z7204,Z2454,Z2454⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z748 71),Z5245,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z6510,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7261 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z247,Z4411,Z247,Z247⟩,⟨(R u84 Z947 84),Z5511,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1894 u53 53),Z6763,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2852 117),(R (R Z7459 u80 80) u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4746,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5768,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,Z6923,Z2059,Z2059⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7694 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z561,Z4927,Z561,Z561⟩,⟨(R u27 Z1358 27),Z6126,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2295,Z7084,Z2295,Z2295⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,Z5300,Z780,Z780⟩,⟨Z1732,Z6574,Z1732,Z1732⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7339 u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z294 u69 69),Z4515,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5570,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6817,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2913,Z7513,Z2913,Z2913⟩⟩,⟨⟨Z446,Z4791,Z446,Z446⟩,⟨(R Z1205 u20 20),Z5826,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2089 57),(R Z6957 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z7738 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z625,Z4974,Z625,Z625⟩,⟨Z1461,Z6198,Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R Z7132 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4231,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z5345,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1754 100),Z6670,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2652,Z7389,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),Z4623,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1067 117),Z5625,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z6854 u116 116),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7589 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,Z4830,Z476,Z476⟩,⟨(R u84 Z1226 84),Z5962,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6995 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R (R Z7761 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z653,Z5016,Z653,Z653⟩,⟨(R u63 Z1557 63),(R Z6314 u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2409 63),Z7176,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4293,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z5380,Z899,Z899⟩,⟨(R u107 Z1802 107),(R Z6721 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7439 u80 80),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z338 7),Z4683,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5714,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),Z6895,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R Z7648 u28 28) u108 108),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z492,Z4866,Z492,Z492⟩,⟨Z1288,Z6034,Z1288,Z1288⟩,⟨(R u107 Z2234 107),(R Z7033 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3449,(R Z7823 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R Z703 u94 94),Z5049,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1614,Z6390,Z1614,Z1614⟩,⟨Z2472,(R Z7217 u28 28),Z2472,Z2472⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4038,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z761,Z5271,Z761,Z761⟩,⟨(R u65 Z1694 65),(R Z6526 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z7283 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z4431,Z270,Z270⟩,⟨(R u84 Z998 84),Z5518,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R (R Z6783 u28 28) u80 80),Z1902,Z1902⟩,⟨(R u117 Z2864 117),(R (R Z7481 u80 80) u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4771,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1169 71),Z5774,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2067 100),Z6929,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3304 126),Z7704,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z575,Z4934,Z575,Z575⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z6142,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7091 u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4099,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z784,Z5310,Z784,Z784⟩,⟨(R Z1738 u36 36),Z6598,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2613,(R Z7349 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R Z298 u69 69),Z4541,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1028,Z5578,Z1028,Z1028⟩,⟨Z1951,Z6821,Z1951,Z1951⟩,⟨(R (R Z2926 u116 116) u118 118),(R (R Z7529 u28 28) u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z456,Z4796,Z456,Z456⟩,⟨Z1210,Z5838,Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z6974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R Z7743 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z632,Z4983,Z632,Z632⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6214,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2382 126),(R Z7143 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4243,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z5350,Z864,Z864⟩,⟨Z1763,Z6686,Z1763,Z1763⟩,⟨Z2658,Z7396,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z4643,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,Z5630,Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z6880 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z480,Z4835,Z480,Z480⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨Z2171,(R (R Z6999 u28 28) u116 116),Z2171,Z2171⟩,⟨Z3417,(R (R Z7766 u28 28) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5030,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z6330 u80 80),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u107 Z2428 107),(R (R Z7192 u28 28) u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4302,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z904 84),Z5395,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1848 100),(R Z6738 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2764 117),(R (R Z7444 u28 28) u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4698,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5730,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z6899 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7656 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u107 Z526 107),Z4881,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6054,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7043 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3472,(R Z7839 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),Z5200,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R Z6410 u28 28),Z1637,Z1637⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7229,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z5286,Z771,Z771⟩,⟨(R u65 Z1701 65),(R Z6542 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R (R Z7297 u28 28) u80 80),Z2560,Z2560⟩⟩,⟨⟨Z286,Z4443,Z286,Z286⟩,⟨(R u84 Z1004 84),Z5545,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1911 117),(R (R Z6791 u80 80) u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2885,(R (R Z7486 u80 80) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),Z4778,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z5781,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R Z6937 u80 80),Z2071,Z2071⟩,⟨Z3317,Z7724,Z3317,Z3317⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4944,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u84 Z1435 84),(R Z6162 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2330,Z7107,Z2330,Z2330⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4115,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z5333,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z6622 u116 116),Z1743,Z1743⟩,⟨Z2620,(R (R Z7358 u28 28) u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z306 7),Z4559,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1049 u53 53),Z5605,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1961,(R Z6839 u28 28),Z1961,Z1961⟩,⟨(R u57 Z2945 57),(R Z7557 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z461,Z4818,Z461,Z461⟩,⟨Z1217,Z5845,Z1217,Z1217⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6982 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3376,(R Z7751 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z641,Z4988,Z641,Z641⟩,⟨Z1490,Z6246,Z1490,Z1490⟩,⟨(R u126 Z2390 126),Z7158,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3690⟩⟩,⟨⟨⟨Z88,Z4262,Z88,Z88⟩,⟨(R Z885 u20 20),Z5367,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6702 u116 116),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R Z2662 u116 116),(R Z7414 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4655,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5636,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),Z6887,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7623 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,Z4853,Z484,Z484⟩,⟨(R u57 Z1245 57),Z5998,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2186 u108 108),Z7006,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3425,(R Z7783 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5036,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1582,Z6350,Z1582,Z1582⟩,⟨(R u107 Z2434 107),(R Z7199 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3795⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4307,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z908,Z5401,Z908,Z908⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z6746 u116 116),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4722,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5738,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z6905,Z2044,Z2044⟩,⟨(R u126 Z3200 126),(R Z7669 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z547,Z4887,Z547,Z547⟩,⟨Z1328,Z6074,Z1328,Z1328⟩,⟨Z2254,(R Z7058 u28 28),Z2254,Z2254⟩,⟨Z3498,Z7847,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),Z5205,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6458,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7244 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4019,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z5241,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z6498,Z1659,Z1659⟩,⟨Z2507,(R (R Z7255 u28 28) u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4399,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u27 Z935 27),Z5410,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1871,Z6759,Z1871,Z1871⟩,⟨(R u63 Z2842 63),(R Z7456 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z386 u80 80),Z4741,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1148 7),Z5750,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2056 u36 36),Z6920,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7689 u28 28),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z555,Z4896,Z555,Z555⟩,⟨(R Z1340 u94 94),(R Z6110 u80 80),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2266 u36 36) u43 43),(R (R Z7078 u80 80) u108 108),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,Z5295,Z777,Z777⟩,⟨Z1717,(R (R Z6562 u28 28) u116 116),Z1717,Z1717⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7335,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z291,Z4459,Z291,Z291⟩,⟨(R u84 Z1017 84),Z5566,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R Z6804 u116 116),Z1928,Z1928⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7508 u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),Z4786,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,Z5821,Z1197,Z1197⟩,⟨Z2076,(R Z6949 u28 28),Z2076,Z2076⟩,⟨Z3326,(R Z7735 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z609,Z4950,Z609,Z609⟩,⟨(R u84 Z1440 84),Z6186,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2342 u125 125),(R Z7124 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4214,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z5341,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1751 100),(R Z6646 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2635 u59 59) u179 179),Z7383,(R (R Z2635 u59 59) u179 179),(R (R Z2635 u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z314 7),Z4579,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1058 117),Z5612,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u118 118),(R Z6847 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2951 121),(R Z7578 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z470,Z4824,Z470,Z470⟩,⟨Z1223,Z5866,Z1223,Z1223⟩,⟨Z2140,(R Z6990 u116 116),Z2140,Z2140⟩,⟨Z3385,(R Z7756 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z650 u69 69),Z5013,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1553,(R Z6298 u80 80),Z1553,Z1553⟩,⟨Z2401,Z7166,Z2401,Z2401⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4287,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),Z5376,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1794 100),Z6717,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2671,(R (R Z7430 u80 80) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z335 7),Z4667,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,Z5645,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6892,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7641 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z489,Z4862,Z489,Z489⟩,⟨(R u121 Z1279 121),(R Z6022 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2230 107),(R Z7025 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3445,(R Z7793 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5044,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6374,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2459,(R Z7205 u28 28),Z2459,Z2459⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4027,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z5266,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1677 1),Z6514,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),Z7264,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z4415,Z267,Z267⟩,⟨(R u84 Z950 84),Z5514,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1897 u53 53),(R Z6764 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2854 117),(R Z7460 u80 80),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4748,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1163 71),Z5769,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2061 100),Z6924,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3301 126),(R (R Z7695 u28 28) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z564,Z4929,Z564,Z564⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z6130 u28 28),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨Z2310,(R Z7085 u28 28),Z2310,Z2310⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4091,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z781,Z5301,Z781,Z781⟩,⟨(R Z1734 u36 36),(R Z6586 u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7340,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z295 u69 69),Z4523,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5572,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6818,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2914,(R Z7518 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z450,Z4792,Z450,Z450⟩,⟨Z1206,Z5829,Z1206,Z1206⟩,⟨(R u57 Z2093 57),(R Z6961 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3353,(R (R Z7739 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z628,Z4976,Z628,Z628⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6202,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u125 125),(R (R Z7133 u28 28) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4234,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z5346,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,(R Z6674 u108 108),Z1755,Z1755⟩,⟨Z2655,(R Z7390 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z4627,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1070 u69 69),Z5626,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1981 7),Z6855,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7590 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z477,Z4831,Z477,Z477⟩,⟨(R u84 Z1227 84),(R Z5970 u80 80),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6996 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3412,(R Z7762 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z654,Z5018,Z654,Z654⟩,⟨(R u27 Z1558 27),(R Z6318 u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u63 Z2411 63),Z7179,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3732⟩⟩,⟨⟨⟨Z141,Z4294,Z141,Z141⟩,⟨(R u84 Z901 84),Z5391,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u107 Z1805 107),Z6725,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2757 117),(R (R Z7440 u80 80) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4685,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5715,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z6896,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7649 u28 28),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z493,Z4876,Z493,Z493⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6038,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2235 107),(R Z7034 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3469,(R Z7829 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5054,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6394 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7218,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4039,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z765,Z5274,Z765,Z765⟩,⟨(R u65 Z1695 65),Z6530,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R (R Z7288 u108 108) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z271,Z4439,Z271,Z271⟩,⟨(R u84 Z999 84),Z5519,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1903 117),(R Z6784 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2876 u127 127),(R Z7482 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4774,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5776,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2068 100),(R Z6930 u116 116),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z3305 126),(R Z7714 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z580,Z4935,Z580,Z580⟩,⟨(R u84 Z1431 84),Z6146,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7097 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4103,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z5327,Z811,Z811⟩,⟨(R u100 Z1739 100),Z6610,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2614,Z7350,Z2614,Z2614⟩⟩,⟨⟨(R u7 Z302 7),Z4543,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,Z5579,Z1044,Z1044⟩,⟨Z1952,(R Z6825 u108 108),Z1952,Z1952⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7537 u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z457,Z4797,Z457,Z457⟩,⟨Z1212,Z5840,Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z6976,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,(R Z7745 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z635,Z4984,Z635,Z635⟩,⟨Z1484,(R Z6218 u108 108),Z1484,Z1484⟩,⟨(R u126 Z2384 126),Z7144,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,Z5363,Z869,Z869⟩,⟨Z1765,(R Z6690 u108 108),Z1765,Z1765⟩,⟨Z2659,(R (R Z7401 u28 28) u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z4651,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5632,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6884,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z7594 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z481,Z4836,Z481,Z481⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5986,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2180,Z7003,Z2180,Z2180⟩,⟨Z3420,(R Z7767 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5031,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R (R Z6334 u80 80) u108 108),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2429,(R Z7193 u80 80),Z2429,Z2429⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4303,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z905 84),Z5397,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1851 100),Z6739,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7445 u28 28) u80 80),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4699,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5732,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z6900,Z2024,Z2024⟩,⟨(R Z3120 u108 108),Z7657,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u107 Z532 107),Z4883,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1316,Z6058,Z1316,Z1316⟩,⟨(R (R u107 Z2239 107) u108 108),Z7048,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3475,(R (R Z7844 u108 108) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z713 7),Z5201,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,Z6414,Z1639,Z1639⟩,⟨Z2482,(R Z7234 u108 108),Z2482,Z2482⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4055,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z5289,Z772,Z772⟩,⟨(R u65 Z1703 65),(R Z6546 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2564,(R Z7298 u80 80),Z2564,Z2564⟩⟩,⟨⟨Z287,Z4447,Z287,Z287⟩,⟨(R u84 Z1007 84),Z5546,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1914 117),(R Z6792 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2888,(R (R Z7488 u80 80) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),Z4779,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5786,Z1182,Z1182⟩,⟨Z2072,(R Z6938 u80 80),Z2072,Z2072⟩,⟨Z3318,(R (R Z7728 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z596 u108 108),Z4945,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1436,Z6166,Z1436,Z1436⟩,⟨Z2332,(R Z7108 u28 28),Z2332,Z2332⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4191,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z828 1),Z5334,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1744,Z6626,Z1744,Z1744⟩,⟨Z2623,(R Z7359 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z307 7),Z4561,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1051,Z5606,Z1051,Z1051⟩,⟨Z1963,(R Z6843 u28 28),Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R Z7561 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z462,Z4819,Z462,Z462⟩,⟨(R u84 Z1219 84),Z5850,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),Z6983,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,(R (R Z7752 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z644,Z4989,Z644,Z644⟩,⟨(R (R Z1495 u94 94) u125 125),Z6258,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R Z7159 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4263,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z5370,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6710 u116 116),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R Z2663 u116 116),(R Z7418 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4661,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5638,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z6888,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7629 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,Z4854,Z485,Z485⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6002,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2187,(R Z7012 u108 108),Z2187,Z2187⟩,⟨Z3427,(R Z7787 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z683,Z5037,Z683,Z683⟩,⟨(R Z1600 u91 91),Z6358,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u107 Z2438 107),(R (R Z7200 u80 80) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3799⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4371,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z909,Z5403,Z909,Z909⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6749 u80 80),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7450 u28 28) u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4723,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5740,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,Z6906,Z2050,Z2050⟩,⟨(R u126 Z3202 126),(R Z7674 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,Z4889,Z548,Z548⟩,⟨(R Z1336 u94 94),Z6078,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2255,Z7063,Z2255,Z2255⟩,⟨Z3500,(R (R Z7849 u108 108) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),Z5206,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u94 94),Z6462,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7246 u116 116),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4022,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z5242,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z6502,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z7256 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4403,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),Z5415,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1876,(R Z6760 u108 108),Z1876,Z1876⟩,⟨(R u63 Z2843 63),(R (R Z7457 u80 80) u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z387,Z4744,Z387,Z387⟩,⟨(R u7 Z1149 7),Z5762,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2057 100),Z6921,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z7690 u28 28),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z557,Z4901,Z557,Z557⟩,⟨(R u27 Z1352 27),Z6114,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R Z2267 u36 36) u43 43),(R (R Z7080 u80 80) u116 116),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4079,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z778,Z5296,Z778,Z778⟩,⟨Z1720,(R Z6566 u28 28),Z1720,Z1720⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7337,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z292,Z4462,Z292,Z292⟩,⟨(R (R u84 Z1018 84) u116 116),Z5567,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,(R Z6808 u28 28),Z1931,Z1931⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7510 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,Z4788,Z436,Z436⟩,⟨Z1202,Z5823,Z1202,Z1202⟩,⟨Z2080,Z6950,Z2080,Z2080⟩,⟨Z3328,(R Z7736 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z620,Z4966,Z620,Z620⟩,⟨(R Z1443 u91 91),Z6190,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2344 u125 125),(R Z7128 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4223,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z5342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1752 100),(R Z6658 u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2639 u59 59) u179 179),(R Z7384 u108 108),(R (R Z2639 u59 59) u179 179),(R (R Z2639 u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z315 7),Z4582,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1062 117),Z5614,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1975 u118 118),Z6849,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),(R Z7584 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,Z4827,Z472,Z472⟩,⟨Z1224,Z5954,Z1224,Z1224⟩,⟨Z2145,(R Z6992 u28 28),Z2145,Z2145⟩,⟨Z3386,(R (R Z7757 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z651 u69 69),Z5014,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u27 Z1554 27),(R Z6306 u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2403,(R Z7169 u108 108),Z2403,Z2403⟩,Z3726⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4290,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z5377,Z895,Z895⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6719,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2677,(R (R Z7432 u80 80) u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z336 7),Z4674,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,Z5650,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6893,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7645 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z490,Z4863,Z490,Z490⟩,⟨(R u121 Z1280 121),Z6026,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2232 107),(R Z7027 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3446,(R Z7814 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5045,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6378,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2461,(R Z7211 u108 108),Z2461,Z2461⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4030,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),Z5269,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z6518 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z7274 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z4427,Z268,Z268⟩,⟨(R Z969 u91 91),Z5515,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1898,(R Z6780 u80 80),Z1898,Z1898⟩,⟨(R u117 Z2855 117),(R (R Z7475 u80 80) u108 108),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4749,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),Z5771,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2062 100),Z6927,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z3302 126),Z7699,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4930,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z6134,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨Z2313,Z7086,Z2313,Z2313⟩,Z3545⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4095,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z782,Z5304,Z782,Z782⟩,⟨(R Z1735 u36 36),Z6590,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2611 u118 118),(R Z7343 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z296 u69 69),Z4527,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5574,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6819 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2924,(R Z7520 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z452,Z4793,Z452,Z452⟩,⟨(R Z1207 u20 20),Z5830,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6965,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3355,(R Z7740 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z629,Z4977,Z629,Z629⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6206,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2377 126),Z7140,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4235,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z5347,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z6678,Z1756,Z1756⟩,⟨Z2656,Z7391,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z4631,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z5627,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6868,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7591 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z478,Z4832,Z478,Z478⟩,⟨Z1228,Z5974,Z1228,Z1228⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6997 u28 28) u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3413,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z6322 u80 80),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u63 Z2415 63),(R Z7189 u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3750⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4295,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z902 84),Z5392,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u107 Z1808 107),Z6731,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2758 117),(R (R Z7442 u80 80) u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4686,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5725,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),(R Z6897 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7650 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z515 u43 43),Z4877,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6042 u80 80),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7035,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3470,(R Z7833 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z705,Z5197,Z705,Z705⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6398,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7223 u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4041,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z768,Z5275,Z768,Z768⟩,⟨(R u65 Z1698 65),(R Z6534 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7289 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z284,Z4441,Z284,Z284⟩,⟨(R u84 Z1001 84),Z5540,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1905 117),(R Z6788 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2878,(R (R (R Z7484 u80 80) u108 108) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4776,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5777,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2069 100),Z6931,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3306 126),(R Z7719 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z593 u80 80),Z4939,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1432,Z6150,Z1432,Z1432⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7098,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4111,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z5329,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),(R Z6614 u108 108),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2617,(R Z7353 u28 28),Z2617,Z2617⟩⟩,⟨⟨(R u7 Z304 7),Z4546,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1046 u53 53),Z5584,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1954,(R Z6827 u116 116),Z1954,Z1954⟩,⟨(R Z2928 u118 118),(R Z7548 u108 108),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z459,Z4813,Z459,Z459⟩,⟨(R u84 Z1213 84),Z5841,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6978 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3373,(R (R Z7746 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z637,Z4985,Z637,Z637⟩,⟨Z1485,(R Z6226 u116 116),Z1485,Z1485⟩,⟨(R u126 Z2386 126),Z7147,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4247,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,Z5365,Z873,Z873⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z6694 u108 108) u116 116),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2660 u116 116),(R (R Z7409 u80 80) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4653,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z5633,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6885,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7595 u28 28) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z482,Z4849,Z482,Z482⟩,⟨(R u57 Z1242 57),(R Z5990 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u108 108),Z7004,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3422,(R (R Z7768 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5033,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z6338 u80 80),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2431,(R Z7197 u80 80),Z2431,Z2431⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4305,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z906 84),Z5398,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1857 100),Z6743,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7446 u28 28) u80 80),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4702,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5735,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z6902 u80 80),Z2030,Z2030⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7658 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z540 u91 91),Z4884,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1317,(R Z6062 u28 28),Z1317,Z1317⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7049 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3488,(R Z7845 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z714 7),Z5202,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1641,(R Z6434 u108 108),Z1641,Z1641⟩,⟨Z2488,(R Z7236 u116 116),Z2488,Z2488⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,Z5290,Z773,Z773⟩,⟨(R u65 Z1704 65),(R Z6550 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z7299 u80 80),Z2576,Z2576⟩⟩,⟨⟨Z288,Z4450,Z288,Z288⟩,⟨(R u84 Z1008 84),Z5549,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1919 u69 69),Z6794,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2897,(R Z7491 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),Z4781,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,Z5817,Z1184,Z1184⟩,⟨(R u100 Z2073 100),(R Z6940 u80 80),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3319,(R Z7729 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4946,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u84 Z1437 84),(R Z6174 u80 80),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2334,Z7113,Z2334,Z2334⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4199,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z5335,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z6630,Z1746,Z1746⟩,⟨Z2626,(R (R Z7360 u28 28) u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z308 7),Z4563,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1053 117),Z5609,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,(R (R Z6844 u28 28) u108 108),Z1965,Z1965⟩,⟨(R u57 Z2947 57),(R Z7563 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z466,Z4820,Z466,Z466⟩,⟨(R u84 Z1220 84),Z5854,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),Z6986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,(R Z7753 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z646 u69 69),Z5006,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6270,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R Z7163 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4274,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z888 u20 20),Z5371,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1791 u43 43),Z6713,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2664 u116 116),(R (R Z7419 u80 80) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4662,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5640,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),Z6889,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7633 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,Z4857,Z486,Z486⟩,⟨(R u121 Z1268 121),Z6006,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2188 u108 108),Z7016,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3430,Z7788,Z3430,Z3430⟩⟩,⟨⟨Z685,Z5039,Z685,Z685⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6362 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u107 Z2440 107),(R Z7201 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3800⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4379,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z910,Z5405,Z910,Z910⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6752,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2825,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4734,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z5741,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),(R Z6907 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3205 126),(R Z7678 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z550,Z4891,Z550,Z550⟩,⟨(R Z1337 u94 94),(R Z6086 u108 108),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2258,(R (R Z7072 u28 28) u80 80),Z2258,Z2258⟩,⟨Z3501,(R (R Z7851 u108 108) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),Z5222,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6478 u108 108),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2504 u80 80),(R Z7248 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41543 ok41543)
