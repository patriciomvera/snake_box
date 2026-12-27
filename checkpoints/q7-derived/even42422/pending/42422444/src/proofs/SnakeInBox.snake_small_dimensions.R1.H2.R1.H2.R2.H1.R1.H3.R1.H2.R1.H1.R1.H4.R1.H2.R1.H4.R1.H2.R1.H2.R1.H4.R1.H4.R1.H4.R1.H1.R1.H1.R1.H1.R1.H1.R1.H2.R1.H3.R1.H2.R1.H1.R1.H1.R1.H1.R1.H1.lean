import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32999 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9329000488) (lf 93469628776486) (lf 90117)) (node (lf 125355869642914) (lf 105558888153128) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 918844281186779208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 1130534361910591562) (lf 7986798647) (lf 7986798647))) (node (node (lf 614411) (lf 105562445135936) (lf 1044943977549987910) (lf 614411)) (node (lf 130303739125925) (lf 837764094731173932) (lf 130303739125925) (lf 130303739125925)) (node (lf 2040025) (lf 125359358771296) (lf 2040025) (lf 2040025)) (node (lf 3244301) (lf 1044936277747367944) (lf 3244301) (lf 3244301))) (node (node (lf 10537312403) (lf 1138794) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974287311014) (lf 918844280247222324) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 107598678076771388835266596) (lf 137998641954836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 7010456383720266088468) (lf 3391803) (lf 3391803))) (node (node (lf 4228128799) (lf 918820091662532636) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 12214550582) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 109412288176133265261609002) (lf 1130496976098770982) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457393) (lf 828752501724708890) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597573) (lf 1008900883859898412) (lf 7305766428382346068006) (lf 1597573)) (node (lf 126455045701766) (lf 1035940071326973992) (lf 126455045701766) (lf 126455045701766)) (node (lf 15839371404) (lf 1026930673317609544) (lf 15839371404) (lf 15839371404)) (node (lf 1153058410315186392) (lf 693629111150755848) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 112710479093893) (lf 112159514902604) (lf 15570108484) (lf 112710479093893)) (node (lf 7449485359) (lf 900814490588217388) (lf 7449485359) (lf 7449485359)) (node (lf 6241869901) (lf 138000118751274) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 130851011411976) (lf 3293463) (lf 3293463))) (node (node (lf 12416458889) (lf 1116978477548240924) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150619963546) (lf 136347495612468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118798886) (lf 16844881942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 9932668948) (lf 3342661) (lf 3342661))) (node (node (lf 35736342732817) (lf 9150593952646429409308) (lf 35736342732817) (lf 35736342732817)) (node (lf 55530505183301) (lf 8486403096093294919738) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 1130507971483648042) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 108861986488346) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 126453166161972) (lf 7305703380186586021930) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 1035953265466703912) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6107586627) (lf 1026932872340865100) (lf 6107586627) (lf 6107586627)) (node (lf 2056381) (lf 6493974564656153624584) (lf 2056381) (lf 2056381))) (node (node (lf 1302667) (lf 704519) (lf 130857453863016) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 1008900881645305900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123160269275294) (lf 138001058430984) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195173) (lf 828747003226963980) (lf 3195173) (lf 3195173))) (node (node (lf 85232590831888008332066826) (lf 85767947190300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 16643981364) (lf 34638576148511) (lf 34638576148511)) (node (lf 66527500755045) (lf 137999044608026) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 891800691847462934) (lf 3359063) (lf 3359063))) (node (node (lf 8265006124671624773776) (lf 94565113888808) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486430125394151096454) (lf 9150611983537613340730) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317522370608) (lf 1130522265537675312) (lf 202317522370608) (lf 202317522370608)) (node (lf 136348502523915) (lf 7305766425083811184672) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 319495) (lf 1035927979182309430) (lf 891809487940780080) (lf 319495)) (node (lf 26941055131685) (lf 1008900880973856812) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 15435874390) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 91268592222216) (lf 3285391) (lf 3285391))) (node (node (lf 10805715081) (lf 125351439925259) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703188) (lf 1008906378532012084) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1859683) (lf 1130500272888872972) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 7453250294686092181516) (lf 3440941) (lf 3440941))) (node (node (lf 51129237020685) (lf 837755299711893532) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047604256) (lf 900819988146356278) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608659657) (lf 16845635616) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490145) (lf 122058139484182) (lf 3490145) (lf 3490145))) (node (node (lf 1351717) (lf 864791188308672552) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1008911876090413120) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603)) (node (lf 94567328481320) (lf 7010528450110397169700) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 286727) (lf 1105960) (lf 828759099599880230) (lf 286727)) (node (lf 1368103) (lf 1116998268757737512) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 918844282260521032) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781943) (lf 15570264168) (lf 16577781943) (lf 16577781943))) (node (node (lf 1663115) (lf 105562445267008) (lf 14899675230) (lf 1663115)) (node (lf 130304007577741) (lf 102266124582956) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885001) (lf 136354475212896) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 9127362568) (lf 3211535) (lf 3211535))) (node (node (lf 47832446984211) (lf 16644137080) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622839) (lf 1026930672914726964) (lf 16711622839) (lf 16711622839)) (node (lf 1062977070778040484) (lf 9933119508) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3244351) (lf 87970862596116) (lf 3244351) (lf 3244351))) (node (node (lf 6375596059) (lf 112160655638556) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 9150611981338590085174) (lf 1597507) (lf 1597507)) (node (lf 7315742821) (lf 137999849914406) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 7010510430214329516058) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 94567328989228) (lf 8191210143922015158310) (lf 1597575)) (node (lf 26940786663461) (lf 123151745466408) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 13422641224) (lf 7449731147) (lf 7449731147)) (node (lf 1153058409375531192) (lf 891787497707847688) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 7526974222789667537028) (lf 13690830855) (lf 122059079008326) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 918828889097732140) (lf 4228243495) (lf 4228243495)) (node (lf 6241755165) (lf 2056309) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 6272559594774731063308) (lf 3244315) (lf 3244315))) (node (node (lf 101165808386184) (lf 7379472334386467536924) (lf 101165808386184) (lf 101165808386184)) (node (lf 12685107373) (lf 136347495645236) (lf 12685107373) (lf 12685107373)) (node (lf 131407277777063) (lf 138003205521430) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 111060607123476) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919820304) (lf 125354795368476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 11409514538) (lf 7449927759) (lf 7449927759)) (node (lf 3441021) (lf 6493992592248802672672) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483200005) (lf 1105972) (lf 108863060230186) (lf 2483200005)) (node (lf 58827831894059) (lf 126450951569448) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728659) (lf 126457528238156) (lf 1728659) (lf 1728659)) (node (lf 140754267504828) (lf 6272631650169745866760) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1695903) (lf 123154631229530) (lf 1695903) (lf 1695903)) (node (lf 12886352016) (lf 125355869110316) (lf 12886352016) (lf 12886352016)) (node (lf 53332690018337) (lf 1130514566271811592) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 7010483400919983849484) (lf 3227943) (lf 3227943))) (node (node (lf 6862900449933387776138) (lf 10469408796) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 8412553067204515938358) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731273269289) (lf 1130522264061280282) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293529) (lf 792724797103849494) (lf 3293529) (lf 3293529))) (node (node (lf 2886000675) (lf 102258474123304) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 12483117114) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 1130534360165761072) (lf 974947) (lf 974947)) (node (lf 819740903416971292) (lf 108862389141536) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1630343) (lf 12214919222) (lf 118759067680816) (lf 1630343)) (node (lf 26941055082509) (lf 11543150636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 1035951066443415642) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 7305676339897124077576) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 15301927012) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 1008908577555300404) (lf 34638307680279) (lf 34638307680279)) (node (lf 7181492323) (lf 1130512367516958732) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 8781442889593360089100) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397525) (lf 864776896133988380) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 8265060179407863906358) (lf 106115691389105) (lf 106115691389105)) (node (lf 136355080093924) (lf 1130494776941264932) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 13288128534) (lf 3457381) (lf 3457381))) (node (node (lf 55528357437477) (lf 1008906378532012072) (lf 55528357437477) (lf 55528357437477)) (node (lf 118760746303624) (lf 1026926274868363328) (lf 118760746303624) (lf 118760746303624)) (node (lf 1859795) (lf 138003205521476) (lf 1859795) (lf 1859795)) (node (lf 100064886702120) (lf 7305703376888051138596) (lf 100064886702120) (lf 100064886702120))))) (node (node (node (node (lf 286739) (lf 94567328546860) (lf 8781442903887011250214) (lf 286739)) (node (lf 56628540153895) (lf 1026930672914726952) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 109958277021768) (lf 1679437) (lf 1679437)) (node (lf 1693419988264583272) (lf 1130534363252768862) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 42333143932933) (lf 12886040640) (lf 1044953873154637912) (lf 42333143932933)) (node (lf 8707709976289488486564) (lf 864785693569187884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909905947) (lf 1117018059967381604) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 7969885227341442498568) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044238822162438) (lf 837755296490520604) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576115739) (lf 112156226453556) (lf 34638576115739) (lf 34638576115739)) (node (lf 1892455) (lf 137999044263958) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 91269397528596) (lf 3375425) (lf 3375425))) (node (node (lf 10805829787) (lf 10469687324) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 12214681654) (lf 13624729795) (lf 13624729795)) (node (lf 893005) (lf 11141079078) (lf 893005) (lf 893005)) (node (lf 3375481) (lf 8191102050933888303130) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 100064886702132) (lf 108862791794726) (lf 1335443)) (node (lf 57727649128487) (lf 123151745499176) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 112157300277324) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 6051225685288554807304) (lf 1007675) (lf 1007675))) (node (node (lf 385035) (lf 123151745466379) (lf 127556905664586) (lf 385035)) (node (lf 35737416622121) (lf 1026915279752052780) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232909938767) (lf 137997836271624) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440925) (lf 693631310174011404) (lf 3440925) (lf 3440925))) (node (node (lf 118759605141640) (lf 8412490002516081475612) (lf 118759605141640) (lf 118759605141640)) (node (lf 12684992669) (lf 1117015860944044084) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266394310) (lf 1130491477735243802) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195211) (lf 720660604922314774) (lf 3195211) (lf 3195211))) (node (node (lf 123705863954589) (lf 136349911810076) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687883331) (lf 1008908577555529786) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958118) (lf 1130534359763107882) (lf 1958118) (lf 1958118)) (node (lf 3383707) (lf 91270202834976) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 864791188308672523) (lf 101166881472560) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 16643981352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14497235092) (lf 125351037190230) (lf 14497235092) (lf 14497235092)) (node (lf 141303889002688) (lf 90169080578056) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214731789) (lf 1106010) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 11543593004) (lf 3557187603) (lf 3557187603)) (node (lf 1585320401323098144) (lf 1130534357481406472) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3457321) (lf 6493992581253686394892) (lf 3457321) (lf 3457321))) (node (node (lf 837756402512576650) (lf 8264961085922410414108) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105565935583414) (lf 7527136373262611120182) (lf 105565935583414) (lf 105565935583414)) (node (lf 66527500738633) (lf 1130493677161185312) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 1071950177184858134) (lf 3440987) (lf 3440987))) (node (node (lf 11476967587) (lf 5771788328) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 8265042170506912530496) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007667) (lf 1507445) (lf 1007667) (lf 1007667)) (node (lf 85771235835932) (lf 130852622024736) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 9740205138888510980100) (lf 102263910219834) (lf 891817192172601406) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 819749695953223724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769417) (lf 125351439925338) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 7305703361494888349704) (lf 3178761) (lf 3178761))) (node (node (lf 3422740499) (lf 1117019160754192486) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503578646) (lf 900825483422728244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789603) (lf 1130534357749841932) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 122055186694156) (lf 3391797) (lf 3391797))) (node (node (lf 720662262378037388) (lf 9150449837458353291292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744817) (lf 100061598629942) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030211084363) (lf 138001058660388) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391851) (lf 6125039693076896153626) (lf 3391851) (lf 3391851))) (node (node (lf 29140078338053) (lf 1116992771199516712) (lf 29140078338053) (lf 29140078338053)) (node (lf 127557845983368) (lf 1008911876761583680) (lf 127557845983368) (lf 127557845983368)) (node (lf 991349) (lf 16845946950) (lf 991349) (lf 991349)) (node (lf 9060401192) (lf 8560081973902582349860) (lf 9060401192) (lf 9060401192))))) (node (node (node (node (lf 1106053) (lf 900814492802809900) (lf 12349390886) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 112155958018088) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15839371466) (lf 13422510152) (lf 15839371466) (lf 15839371466)) (node (lf 136905775456441) (lf 7010393326728413020168) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81000834017446539126980612) (lf 1035937874786959432) (lf 13288128580) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 900814489246040108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 104576584825608357357961242) (lf 136354877866086) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277077) (lf 8191264170624869285896) (lf 3277077) (lf 3277077))) (node (node (lf 12416458901) (lf 1008892084880736284) (lf 12416458901) (lf 12416458901)) (node (lf 11585104749883086422042) (lf 13690830900) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029808365607) (lf 138000118136854) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522881) (lf 792714902841458708) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 10469720092) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 105565599039546) (lf 15235375299) (lf 15235375299)) (node (lf 7315497005) (lf 1071947978631921702) (lf 7315497005) (lf 7315497005)) (node (lf 3473785) (lf 7010528444612839030810) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 9060401204) (lf 127554489745446) (lf 1089541)) (node (lf 57727112224777) (lf 737320) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 13690945612) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 7010456377123196321800) (lf 893021) (lf 893021))) (node (node (lf 1187979) (lf 126450683002891) (lf 127557845188696) (lf 1187979)) (node (lf 4362477613) (lf 1008900880974168108) (lf 4362477613) (lf 4362477613)) (node (lf 15034212558) (lf 747672312786239496) (lf 15034212558) (lf 15034212558)) (node (lf 3211553) (lf 6051225687487578062860) (lf 3211553) (lf 3211553))) (node (node (lf 50029725442067) (lf 864776894657495068) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244511) (lf 1117018059967332404) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076870068535266164902) (lf 1130496975293464602) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391821) (lf 101165404733462) (lf 3391821) (lf 3391821))) (node (node (lf 123708011454621) (lf 918828887084204072) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 102261695660090) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040902862) (lf 1130512369932877872) (lf 16040902862) (lf 16040902862)) (node (lf 102263641554955) (lf 7010555469509138186272) (lf 102263641554955) (lf 102263641554955)))) (node (node (node (lf 11074183301) (lf 100064886964278) (lf 1044936280431722544) (lf 11074183301)) (node (lf 102266125508746) (lf 900814488306352172) (lf 102266125508746) (lf 102266125508746)) (node (lf 52232775720983) (lf 123152416637014) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 828753600028393480) (lf 3219847) (lf 3219847))) (node (node (lf 3288604689) (lf 1117015862219309152) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 900819985864507444) (lf 12550824099) (lf 12550824099)) (node (lf 123709958062240) (lf 1130491476795719692) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260715) (lf 91268860657676) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 7379535384781250838556) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 7527172402059630149686) (lf 1581121) (lf 1581121)) (node (lf 8121032745) (lf 138001058627616) (lf 8121032745) (lf 8121032745)) (node (lf 3277151) (lf 1071953475719790614) (lf 3277151) (lf 3277151))) (node (node (lf 12013854883) (lf 126450682724392) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 918839883140268096) (lf 48933166948361) (lf 48933166948361)) (node (lf 111830139851395718072385586) (lf 138001460527166) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1116978478823964700) (lf 7010510435711887654948) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1138699) (lf 102263910383674) (lf 127555697705028) (lf 1138699)) (node (lf 97318390292621) (lf 9150404810258172526636) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711950553) (lf 15435874394) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 101164197117960) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 136348770959466) (lf 29139004465171) (lf 29139004465171)) (node (lf 855785096552530086) (lf 1008911876090232884) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 57731139264549) (lf 1130494775867523092) (lf 57731139264549) (lf 57731139264549)) (node (lf 3522869) (lf 81368424038420) (lf 3522869) (lf 3522869))) (node (node (lf 846764701413179532) (lf 8265042150715703230492) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197695665) (lf 1008906378532306998) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030076801067) (lf 1130514568150859812) (lf 61030076801067) (lf 61030076801067)) (node (lf 3285391) (lf 87971265249306) (lf 3285391) (lf 3285391))) (node (node (lf 88255274378863047984037892) (lf 102260621656104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829040083011) (lf 125357211287616) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121147495) (lf 16845979722) (lf 8121147495) (lf 8121147495)) (node (lf 125353654517800) (lf 108862657576996) (lf 125353654517800) (lf 125353654517800)))))) (node (node (node (node (node (lf 155653) (lf 136348502523944) (lf 8191120071929467584550) (lf 155653)) (node (lf 1026915284114751620) (lf 105559156588584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 8265060189303468556360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 14496522328) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155211) (lf 1035933476740448320) (lf 13557497930) (lf 1155211)) (node (lf 103915728511141) (lf 8412553061706957799468) (lf 103915728511141) (lf 103915728511141)) (node (lf 136904298930377) (lf 126458870415456) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 7305766411889671651336) (lf 3260685) (lf 3260685))) (node (node (lf 1286293) (lf 16643981319) (lf 1286293) (lf 1286293)) (node (lf 1107989974220161190) (lf 109956934729780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 107598678076773038304034852) (lf 1130512368053829652) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440955) (lf 6272613642368306118676) (lf 3440955) (lf 3440955))) (node (node (lf 6375612447) (lf 918820091930968092) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 8412724203990356328502) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 109412288167125515646877738) (lf 1130500274633703462) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3482023) (lf 6272640667264605274138) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138823) (lf 1026915279751708683) (lf 7453340380972290916390) (lf 1138823)) (node (lf 1035927981061849222) (lf 112157300195368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 9150611991234194735176) (lf 1695823) (lf 1695823)) (node (lf 1153058410315186360) (lf 792708304429301768) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 112711552835717) (lf 1008918476045942860) (lf 15972810820) (lf 112711552835717)) (node (lf 3154468903) (lf 109962706092076) (lf 3154468903) (lf 3154468903)) (node (lf 6241869853) (lf 138000521404464) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 8191327221019652587528) (lf 3326231) (lf 3326231))) (node (node (lf 14563942537) (lf 10469310492) (lf 14563942537) (lf 14563942537)) (node (lf 9224218816401005428890) (lf 704564) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108608643271) (lf 138001997414422) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 999880487445495828) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293661) (lf 123155772080156) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336097181701) (lf 109963645616186) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449960551) (lf 138000118349866) (lf 7449960551) (lf 7449960551)) (node (lf 3375485) (lf 8781559990880253329434) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409392645) (lf 136348502523956) (lf 7969786166841337839658) (lf 1409392645)) (node (lf 1400875) (lf 125351439925288) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 9150611993433217990732) (lf 6107586579) (lf 6107586579)) (node (lf 2105581) (lf 7305631303900850290696) (lf 2105581) (lf 2105581))) (node (node (lf 1695883) (lf 1106006) (lf 8560289168072744091736) (lf 1695883)) (node (lf 105564995944592) (lf 123156845821996) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966964382) (lf 1130507969201946632) (lf 14966964382) (lf 14966964382)) (node (lf 3260709) (lf 7010456379322219577356) (lf 3260709) (lf 3260709))) (node (node (lf 85232590957989897477251082) (lf 1008892084880834588) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 7527109351664846848054) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121032807) (lf 1130512368456482842) (lf 8121032807) (lf 8121032807)) (node (lf 3490135) (lf 10737680406) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 1116987273641295912) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 125356808634426) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 202317522337840) (lf 1130525564072607792) (lf 202317522337840) (lf 202317522337840)) (node (lf 85771235426332) (lf 104464342564896) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 581639) (lf 100062672109579) (lf 11811717168) (lf 581639)) (node (lf 26941055131661) (lf 1026915279751774252) (lf 26941055131661) (lf 26941055131661)) (node (lf 65427317907479) (lf 868438) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163))) (node (node (lf 11879456905) (lf 125353654567012) (lf 11879456905) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 1026920777309929524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6913040483) (lf 138001058463756) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 8781415867995595816972) (lf 3457325) (lf 3457325))) (node (node (lf 10478164982626875818004) (lf 102265050841116) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926222913568) (lf 109963377180726) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904835915977) (lf 1130522264463933472) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 12751192086) (lf 3514795) (lf 3514795))) (node (node (lf 55528894275619) (lf 900819985864507432) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595147913) (lf 105560230510656) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056419) (lf 1130531062570352702) (lf 2056419) (lf 2056419)) (node (lf 9060122664) (lf 828759099465662500) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 548871) (lf 327691) (lf 7305703377987562766374) (lf 548871)) (node (lf 30239321546787) (lf 12885426216) (lf 30239321546787) (lf 30239321546787)) (node (lf 113263389532298) (lf 112163608428616) (lf 113263389532298) (lf 113263389532298)) (node (lf 136356019617974) (lf 16846225512) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1155085) (lf 1116998270033264704) (lf 15570763880) (lf 1155085)) (node (lf 103915460010125) (lf 864785692227010604) (lf 103915460010125) (lf 103915460010125)) (node (lf 52233044189259) (lf 1035953265735155812) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 999873890375729160) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 774704900767809564) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711688377) (lf 1035937872303685684) (lf 16711688377) (lf 16711688377)) (node (lf 127558718603428) (lf 16845537300) (lf 127558718603428) (lf 127558718603428)) (node (lf 3277119) (lf 6493992585651732906004) (lf 3277119) (lf 3277119))) (node (node (lf 4228112407) (lf 85767947468828) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 125356540198966) (lf 4765294659) (lf 4765294659)) (node (lf 7315742797) (lf 1130512369261789222) (lf 7315742797) (lf 7315742797)) (node (lf 3424627) (lf 7305658335394219212826) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 8560145025396877279270) (lf 1204363)) (node (lf 22542605918217) (lf 125351037157416) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 136352864600136) (lf 6375989319) (lf 6375989319)) (node (lf 2056315) (lf 909801896485765128) (lf 2056315) (lf 2056315))) (node (node (lf 7527046280383705464964) (lf 13690830859) (lf 127556637229126) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 112161729380396) (lf 7449468967) (lf 7449468967)) (node (lf 1826911) (lf 138004682154094) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7010429357724455305228) (lf 3277083) (lf 3277083))) (node (node (lf 118757994430600) (lf 7527046286976412385308) (lf 118757994430600) (lf 118757994430600)) (node (lf 12685107357) (lf 737332) (lf 12685107357) (lf 12685107357)) (node (lf 135805324288199) (lf 138003608223766) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 118757188632596) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516225552) (lf 1035913683316555804) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47833655337027) (lf 918836585679126586) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076833871) (lf 16845717546) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473789) (lf 7305649331493499338784) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630683653) (lf 425995) (lf 8781541985277836836906) (lf 4630683653)) (node (lf 58827831861283) (lf 1117019159478976552) (lf 58827831861283) (lf 58827831861283)) (node (lf 14564352149) (lf 1117004865827848268) (lf 14564352149) (lf 14564352149)) (node (lf 17249018081) (lf 6493992579054663139336) (lf 17249018081) (lf 17249018081))) (node (node (lf 927828394321723526) (lf 9329000538) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1466419) (lf 1035922479409578028) (lf 1466419) (lf 1466419)) (node (lf 1585320401457348696) (lf 9127813128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 7305631306099873546252) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 7084369465202851627036) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691405495) (lf 8486340043499488362550) (lf 106115691405495) (lf 106115691405495)) (node (lf 8121032805) (lf 999883787524096026) (lf 8121032805) (lf 8121032805)) (node (lf 3342681) (lf 855775192826560534) (lf 3342681) (lf 3342681))) (node (node (lf 3422871587) (lf 105557411659816) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 136351925076026) (lf 48933166964805) (lf 48933166964805)) (node (lf 974899) (lf 138001461477438) (lf 974899) (lf 974899)) (node (lf 837755301926486044) (lf 8560181050895361425440) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1122313) (lf 12214951990) (lf 122057602613296) (lf 1122313)) (node (lf 59926672416805) (lf 6863008545114027376684) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332287348809) (lf 123152416637018) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 93467615510536) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 15301640203) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1035930175722176564) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913024067) (lf 1130514566540247052) (lf 6913024067) (lf 6913024067)) (node (lf 3260721) (lf 12349177868) (lf 3260721) (lf 3260721))) (node (node (lf 88521223397517) (lf 864776896402423836) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 8486421108292781178934) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108541542600) (lf 1130496975964553252) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359079) (lf 14496235542) (lf 3359079) (lf 3359079))) (node (node (lf 29139809902597) (lf 1026920777309929512) (lf 29139809902597) (lf 29139809902597)) (node (lf 127556839325832) (lf 105560230543424) (lf 127556839325832) (lf 127556839325832)) (node (lf 1859763) (lf 138003608223812) (lf 1859763) (lf 1859763)) (node (lf 102263909990440) (lf 7453277329477995986980) (lf 102263909990440) (lf 102263909990440))))) (node (node (node (node (lf 548883) (lf 819749693805658123) (lf 855785095410728998) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1035937872303685672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 13422477384) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583256) (lf 1130534363923857512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 42334217805837) (lf 918844284475113544) (lf 1071984267011932264) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 9150449846254446313516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232909840411) (lf 15301689444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 8191246156226359771144) (lf 3178773) (lf 3178773))) (node (node (lf 10256777044239291965446) (lf 918820090991149084) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 1008918473160097844) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616135) (lf 137999446966294) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 6494019607249497178132) (lf 3408193) (lf 3408193))) (node (node (lf 12819112095) (lf 1026906483659063324) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 136351656640566) (lf 14161600707) (lf 14161600707)) (node (lf 892973) (lf 16845684774) (lf 892973) (lf 892973)) (node (lf 3408249) (lf 8560036932408750424090) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 102263909990452) (lf 111061815083046) (lf 1597587)) (node (lf 57727112241161) (lf 125351037190184) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 13690912844) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 6125012661583527231496) (lf 2056379) (lf 2056379))) (node (node (lf 385055) (lf 123154631229526) (lf 130855440597066) (lf 385055)) (node (lf 4362477615) (lf 94565114232876) (lf 4362477615) (lf 4362477615)) (node (lf 52232909938719) (lf 1130488177992351752) (lf 52232909938719) (lf 52232909938719)) (node (lf 3490077) (lf 720652908340887564) (lf 3490077) (lf 3490077))) (node (node (lf 972878685320413320) (lf 774704904928591900) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1564735) (lf 15033172020) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 1130493676758532122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244363) (lf 738675003700232214) (lf 3244363) (lf 3244363))) (node (node (lf 12953329823) (lf 94561490010152) (lf 12953329823) (lf 12953329823)) (node (lf 98530627489893313900199942) (lf 1026922976333447226) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040902862) (lf 101166881923120) (lf 16040902862) (lf 16040902862)) (node (lf 9060024331) (lf 6494019613846566944800) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 11074084997) (lf 900819990092513334) (lf 909828291610361904) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 819749693805723692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1720468) (lf 7114276950) (lf 1720468) (lf 1720468)) (node (lf 3162371) (lf 8560027915313891016712) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 737291) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 136350985551916) (lf 3959873587) (lf 3959873587)) (node (lf 123710025179297) (lf 1130484879725854732) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162411) (lf 7010501415318493364236) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 8412535038512355262492) (lf 1286173) (lf 1286173)) (node (lf 105565935583390) (lf 8265006136212335362102) (lf 105565935583390) (lf 105565935583390)) (node (lf 66527500738601) (lf 1130494776672829472) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473755) (lf 96761587040278) (lf 3473755) (lf 3473755))) (node (node (lf 12013838499) (lf 6040223784) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 8486403099391829803072) (lf 48933166964745) (lf 48933166964745)) (node (lf 811091) (lf 1507451) (lf 811091) (lf 811091)) (node (lf 1026906486276390940) (lf 6272640672762163413028) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 79791760605864921497911300) (lf 102263910252602) (lf 12752191550) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 8264961094718503436332) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1549304248486510664) (lf 1117018059967332442) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3211529) (lf 96766150443016) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 918839882200645684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 137998641578004) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 130851279847436) (lf 3424565) (lf 3424565))) (node (node (lf 846764701413228692) (lf 105563585773596) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557171377) (lf 1008906378532274230) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030211084331) (lf 1130507971080994852) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441003) (lf 6272613645666841002010) (lf 3441003) (lf 3441003))) (node (node (lf 55528894341157) (lf 12214255656) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 123158187999296) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 1130525565549002822) (lf 958565) (lf 958565)) (node (lf 9328836648) (lf 12349374500) (lf 9328836648) (lf 9328836648))))) (node (node (node (node (lf 1138821) (lf 918828891312324652) (lf 972878685722574886) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 112156226453544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758972044) (lf 1008916274808094792) (lf 13758972044) (lf 13758972044)) (node (lf 141303956185305) (lf 7305541231908302716936) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 81000834017453136398098442) (lf 109960491778120) (lf 13556596804) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 900814489514475564) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357895706) (lf 16643981418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162391) (lf 118756383326216) (lf 3162391) (lf 3162391))) (node (node (lf 12416360585) (lf 1026906483658653724) (lf 12416360585) (lf 12416360585)) (node (lf 105015911211163) (lf 6040502324) (lf 105015911211163) (lf 105015911211163)) (node (lf 65428391780391) (lf 138000520839190) (lf 65428391780391) (lf 65428391780391)) (node (lf 3547567) (lf 96766955749396) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 8412724189696705167388) (lf 14966841503) (lf 14966841503)) (node (lf 1017928978064261315) (lf 7527172404258653405242) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15906676941) (lf 1130534359494672422) (lf 15906676941) (lf 15906676941)) (node (lf 3506553) (lf 999900282681540634) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 9328869428) (lf 130853024677926) (lf 872488965)) (node (lf 57727649128457) (lf 1026943867054456872) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 1008918473831350348) (lf 16040845519) (lf 16040845519)) (node (lf 1711434936395595868) (lf 7305604282303086018568) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187975) (lf 9329000534) (lf 130856380121176) (lf 1187975)) (node (lf 4362477609) (lf 94565114265644) (lf 4362477609) (lf 4362477609)) (node (lf 123160269275294) (lf 1130494775062216712) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244321) (lf 6125012663782550487052) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 900805692213329948) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211759) (lf 15301640244) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870067985174806694) (lf 1130500273828397082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 855768595756695574) (lf 3457357) (lf 3457357))) (node (node (lf 12953329809) (lf 94563771711528) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 12482986042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944113) (lf 1130514568956166192) (lf 7449944113) (lf 7449944113)) (node (lf 105562176487435) (lf 7305703374689027883040) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1105927) (lf 100064886997046) (lf 1071957878195994672) (lf 1105927)) (node (lf 837764100167843978) (lf 918828887084269612) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48934106488855) (lf 15033172054) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 7010510420318724866056) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 15033491552) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 918834384642424884) (lf 12550824083) (lf 12550824083)) (node (lf 1153045214564909216) (lf 1130493675819008012) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309867) (lf 6494019602851450667020) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 7527109337371195686940) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 900819986804178998) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047028777) (lf 1130507970812559392) (lf 7047028777) (lf 7047028777)) (node (lf 3318163) (lf 12348588054) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 136347495333928) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 8265060184905422045248) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 1130512370872401982) (lf 2056439) (lf 2056439)) (node (lf 10470088732) (lf 91270471270436) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 106507) (lf 1116994971498381370) (lf 13289062470) (lf 106507)) (node (lf 130304007577771) (lf 100067101294636) (lf 130304007577771) (lf 130304007577771)) (node (lf 1843417) (lf 868442) (lf 1843417) (lf 1843417)) (node (lf 3326217) (lf 891813890416492552) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465157) (lf 868359) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 1026926274868150324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 55531981545509) (lf 1130496974890811412) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359031) (lf 9932292116) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 8486403079600620503068) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 1026920777310224438) (lf 141300197695649) (lf 141300197695649)) (node (lf 61030076604459) (lf 16845668388) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 6125057707475405668378) (lf 3375473) (lf 3375473))) (node (node (lf 125905692565667) (lf 102261695397928) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 12885770304) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 1130522267282505802) (lf 8121147479) (lf 8121147479)) (node (lf 126450682626059) (lf 127554355527716) (lf 126450682626059) (lf 126450682626059)))))) (node (node (node (node (node (lf 286725) (lf 136348770959400) (lf 8560054953404329705510) (lf 286725)) (node (lf 125355399856260) (lf 1026926274868150312) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 8412634141893413404744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712130791) (lf 14899126366) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 105560230330375) (lf 1044946176573243466) (lf 1269899)) (node (lf 97318390243469) (lf 837764095804915756) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272265) (lf 1117015860944126048) (lf 15101272265) (lf 15101272265)) (node (lf 3293453) (lf 7453340364479616499720) (lf 3293453) (lf 3293453))) (node (node (lf 1220741) (lf 16644104312) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 109957203165236) (lf 12953526455) (lf 12953526455)) (node (lf 128108474425509) (lf 1130514567077117972) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473723) (lf 7010483405318030360596) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 8265060165114212745244) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933327044768) (lf 123157516910646) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941613) (lf 138001058676774) (lf 1941613) (lf 1941613)) (node (lf 3539313) (lf 6494001596149522546714) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1204359) (lf 1026915282369413164) (lf 104464745218086) (lf 1204359)) (node (lf 126456052375686) (lf 13690830888) (lf 126456052375686) (lf 126456052375686)) (node (lf 5302214727) (lf 125357748158536) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315055288) (lf 855758700152012808) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 112711552966797) (lf 112159515033676) (lf 999917870841004100) (lf 112711552966797)) (node (lf 4228243499) (lf 918828888023990316) (lf 4228243499) (lf 4228243499)) (node (lf 6510321741) (lf 138001997799494) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 8781650052977196253192) (lf 3162395) (lf 3162395))) (node (node (lf 14564139169) (lf 774704901304713244) (lf 14564139169) (lf 14564139169)) (node (lf 9224227823600260169882) (lf 123151745499188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108608643239) (lf 138002265882646) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 1044916484390289428) (lf 3211591) (lf 3211591))) (node (node (lf 10625612834976808796176) (lf 1026906484061798428) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953832472922519257092) (lf 918836584336949306) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449960527) (lf 1130512369530224682) (lf 7449960527) (lf 7449960527)) (node (lf 3391869) (lf 122056126218266) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483134469) (lf 136348770959412) (lf 909828291207708714) (lf 2483134469)) (node (lf 58827026571307) (lf 1117018059967332392) (lf 58827026571307) (lf 58827026571307)) (node (lf 12470404365078690807826) (lf 125358016593996) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105533) (lf 87970057289736) (lf 2105533) (lf 2105533))) (node (node (lf 1302663) (lf 704523) (lf 1302663) (lf 1302663)) (node (lf 12886352044) (lf 1026915280154820652) (lf 12886352044) (lf 12886352044)) (node (lf 1843297) (lf 891787500862357512) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7305604284502109274124) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 1026906483658752028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 837769592289312822) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7047274569) (lf 1130514567479771162) (lf 7047274569) (lf 7047274569)) (node (lf 3178841) (lf 765702099425329174) (lf 3178841) (lf 3178841))) (node (node (lf 2617548835) (lf 11543085096) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 1035930175990972474) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317388120112) (lf 1130531061630828592) (lf 202317388120112) (lf 202317388120112)) (node (lf 774704907143184412) (lf 891800691847757856) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1122439) (lf 100064887128118) (lf 108863462883376) (lf 1122439)) (node (lf 24741897609229) (lf 94565113954348) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 16643981398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326211) (lf 8781397851398063046664) (lf 3326211) (lf 3326211))) (node (node (lf 11879587985) (lf 1117018060974129252) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461588500) (lf 12214255668) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181475939) (lf 1130507969470382092) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 828759097855049740) (lf 3522861) (lf 3522861))) (node (node (lf 10478164982626875817996) (lf 7379562406379015110684) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691421881) (lf 918834385313693750) (lf 106115691421881) (lf 106115691421881)) (node (lf 136904835899593) (lf 1130525562998865952) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391845) (lf 999903577189629974) (lf 3391845) (lf 3391845))) (node (node (lf 29140078370853) (lf 918834384642424872) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906121) (lf 12885606464) (lf 128107668906121) (lf 128107668906121)) (node (lf 2056403) (lf 1130534361105285182) (lf 2056403) (lf 2056403)) (node (lf 9328558120) (lf 7010555471708161441828) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 286731) (lf 1138728) (lf 96768163708966) (lf 286731)) (node (lf 30239724216359) (lf 109956934729768) (lf 30239724216359) (lf 30239724216359)) (node (lf 112163810721930) (lf 1008916274136924232) (lf 112163810721930) (lf 112163810721930)) (node (lf 2039929) (lf 16846274670) (lf 2039929) (lf 2039929))) (node (node (lf 24740957921293) (lf 12886007872) (lf 15973417070) (lf 24740957921293)) (node (lf 130303739076749) (lf 8265006130714777223212) (lf 130303739076749) (lf 130303739076749)) (node (lf 52233044189211) (lf 9150621013826612281444) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 7453376393276635529224) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 85765396955164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 13422362676) (lf 136352328261814) (lf 136352328261814)) (node (lf 129757741858980) (lf 1130525562193559572) (lf 129757741858980) (lf 129757741858980)) (node (lf 3309887) (lf 90169885884436) (lf 3309887) (lf 3309887))) (node (node (lf 6375596055) (lf 1026906483659030556) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 1035927976967716918) (lf 5570601027) (lf 5570601027)) (node (lf 7315742765) (lf 1130514568285077542) (lf 7315742765) (lf 7315742765)) (node (lf 3473779) (lf 7453232287984164061210) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335435) (lf 11543085067) (lf 8781505954281794551846) (lf 1335435)) (node (lf 57727112241189) (lf 7114244136) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 112156226535500) (lf 7449731143) (lf 7449731143)) (node (lf 1007723) (lf 9126985736) (lf 1007723) (lf 1007723))) (node (node (lf 7527046286980976582794) (lf 9328869462) (lf 130855172161606) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 94564040491052) (lf 7449600047) (lf 7449600047)) (node (lf 53332690034775) (lf 1130480481410842632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 7453151215494289850380) (lf 3293467) (lf 3293467))) (node (node (lf 118759605141652) (lf 774704903854850076) (lf 118759605141652) (lf 118759605141652)) (node (lf 12953559213) (lf 1026943867054456884) (lf 12953559213) (lf 12953559213)) (node (lf 128108608413863) (lf 138004279394326) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 127553281785876) (lf 3342663) (lf 3342663))) (node (node (lf 10805829789) (lf 126454307012636) (lf 10805829789) (lf 10805829789)) (node (lf 47834058006599) (lf 112162668904506) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503516619794991923246) (lf 1130525563669954602) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506557) (lf 8191093047033168429088) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630814725) (lf 1138740) (lf 111062083518506) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 15435874344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1769682) (lf 13691076684) (lf 1769682) (lf 1769682)) (node (lf 17249018049) (lf 7010501413119470108680) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 136348770959450) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 126455380754476) (lf 3691421747) (lf 3691421747)) (node (lf 12986944728738600517664) (lf 16845438984) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309863) (lf 7453205258689818394636) (lf 3309863) (lf 3309863))) (node (node (lf 837756402579759242) (lf 7527091322972686172188) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691372703) (lf 837769593363054646) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258185) (lf 1130525562596212762) (lf 7047258185) (lf 7047258185)) (node (lf 3359067) (lf 792726996127137814) (lf 3359067) (lf 3359067))) (node (node (lf 6644097059) (lf 109955995041832) (lf 6644097059) (lf 6644097059)) (node (lf 57729259987013) (lf 7527172407557188288576) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007715) (lf 138001998348358) (lf 1007715) (lf 1007715)) (node (lf 900805696709787676) (lf 118757993938976) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 40134926016521) (lf 900822189384204346) (lf 127555160834096) (lf 40134926016521)) (node (lf 11068532859376786292772) (lf 7379517379178834346028) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526963769431) (lf 1117015860944044122) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 8191120055436793167880) (lf 3482023) (lf 3482023))) (node (node (lf 5570207763) (lf 15301959780) (lf 5570207763) (lf 5570207763)) (node (lf 65425170161687) (lf 1116994970222805044) (lf 65425170161687) (lf 65425170161687)) (node (lf 15504023779) (lf 16845471756) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 108861046964236) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 8265006121918684200988) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744825) (lf 918834386655871030) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080093896) (lf 792723702625468452) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457383) (lf 14898937878) (lf 3457383) (lf 3457383))) (node (node (lf 55528894308389) (lf 1035927976698888232) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044953874296258696) (lf 12885639232) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1728691) (lf 138004682096708) (lf 1728691) (lf 1728691)) (node (lf 109960223064104) (lf 96768029491236) (lf 109960223064104) (lf 109960223064104))))) (node (node (node (node (lf 548899) (lf 819749699509993516) (lf 101166210383910) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1117002666804314152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601153092) (lf 1008916274136957000) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1693419988130267224) (lf 630578716099051528) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 80999653353768227677749252) (lf 109960223178824) (lf 108864402407486) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 50033349713947) (lf 136354743648356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195157) (lf 8781541966586139164680) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 85767678656540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909034) (lf 1035940071326974004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029942616103) (lf 137999715434518) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 8781415872393642328084) (lf 3440961) (lf 3440961))) (node (node (lf 14966595743) (lf 85769021243420) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 864793389076840506) (lf 15235342531) (lf 15235342531)) (node (lf 7315693645) (lf 1130522264866586662) (lf 7315693645) (lf 7315693645)) (node (lf 3424633) (lf 6494019610548032061466) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 109960223064116) (lf 118758396592166) (lf 1597603)) (node (lf 26940786647049) (lf 7114276904) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 1008918473160212556) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 6272586614173472079880) (lf 1007725) (lf 1007725))) (node (node (lf 647215) (lf 125353386082390) (lf 8781650089261079969866) (lf 647215)) (node (lf 35737416605737) (lf 1116987273641639980) (lf 35737416605737) (lf 35737416605737)) (node (lf 12913153249393756454942) (lf 1130491476527284232) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 765688905285681164) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 819740897712701468) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1035953265466703924) (lf 35738356244535) (lf 35738356244535)) (node (lf 8781695141208057757862) (lf 1130494776270176282) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260747) (lf 747682203089190934) (lf 3260747) (lf 3260747))) (node (node (lf 12953329821) (lf 819749693805658152) (lf 12953329821) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 12482953274) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958094) (lf 1130507971886301232) (lf 1958094) (lf 1958094)) (node (lf 9060122635) (lf 7305676353091263610912) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 10000375941) (lf 918834388870463542) (lf 12349472816) (lf 10000375941)) (node (lf 102815948431523) (lf 837764092583641132) (lf 102815948431523) (lf 102815948431523)) (node (lf 1769620) (lf 737366) (lf 1769620) (lf 1769620)) (node (lf 3187075) (lf 6272640657369000624136) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 1138778) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 837769590141796404) (lf 12550856883) (lf 12550856883)) (node (lf 141302345490593) (lf 137998104707084) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195179) (lf 90169349013516) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 819740901202378780) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935550622) (lf 8412580088802280210486) (lf 105565935550622) (lf 105565935550622)) (node (lf 57731139051561) (lf 1130496975696117792) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490139) (lf 891809487940616214) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 123151745187880) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 109964048269376) (lf 57729259986953) (lf 57729259986953)) (node (lf 811059) (lf 2056376) (lf 811059) (lf 811059)) (node (lf 1035913685531148316) (lf 6494001601647080685604) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 9740205152083120300038) (lf 1008908580441292858) (lf 999903583229689918) (lf 9740205152083120300038)) (node (lf 97318390292645) (lf 8412535047308448284716) (lf 97318390292645) (lf 97318390292645)) (node (lf 1549304248956297288) (lf 15301640282) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3227913) (lf 8560081958509419560968) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 15435874315) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 105558888153140) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 1130488178797658132) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 693635708220522516) (lf 3473717) (lf 3473717))) (node (node (lf 846764701413228684) (lf 7527172387765978988572) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557171361) (lf 1026920777310191670) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930564976683) (lf 137999715696676) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 7010483408616565243930) (lf 3457387) (lf 3457387))) (node (node (lf 55528894275589) (lf 918836583665713192) (lf 55528894275589) (lf 55528894275589)) (node (lf 50033081294923) (lf 1026926275271098432) (lf 50033081294923) (lf 50033081294923)) (node (lf 958517) (lf 1130531063107223622) (lf 958517) (lf 958517)) (node (lf 9328869416) (lf 999900283352629284) (lf 9328869416) (lf 9328869416))))) (node (node (node (node (lf 1204357) (lf 94564040146951) (lf 1044936279760633894) (lf 1204357)) (node (lf 127005875298467) (lf 1008918473160097832) (lf 127005875298467) (lf 127005875298467)) (node (lf 129756131049612) (lf 9150593976835685220424) (lf 129756131049612) (lf 129756131049612)) (node (lf 141303956185273) (lf 76974940848136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112710479126669) (lf 1117002667811340360) (lf 14496235588) (lf 112710479126669)) (node (lf 3288719399) (lf 8265042159511796252716) (lf 3288719399) (lf 3288719399)) (node (lf 104576584816600607743361050) (lf 137999045009434) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 122054918258696) (lf 3227927) (lf 3227927))) (node (node (lf 14563844233) (lf 1035913683047612444) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150620029098) (lf 123151745466420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808136231) (lf 16845832214) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 8781442893991406600212) (lf 3178821) (lf 3178821))) (node (node (lf 999903581619609754) (lf 8486511165991677591580) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 42336097181763) (lf 900822186095870010) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906676909) (lf 1130500274902138922) (lf 15906676909) (lf 15906676909)) (node (lf 3539321) (lf 8191210137324945391642) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 125353386082356) (lf 828759099868315690) (lf 1409359877)) (node (lf 10920940892388331929636) (lf 123152416636968) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1728595) (lf 9150593979034708475980) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 84671522357256) (lf 2105595) (lf 2105595))) (node (node (lf 1302673) (lf 136348502523990) (lf 127558247841886) (lf 1302673)) (node (lf 3288670225) (lf 11543461932) (lf 3288670225) (lf 3288670225)) (node (lf 15034212510) (lf 1130496974085505032) (lf 15034212510) (lf 15034212510)) (node (lf 3277089) (lf 6272586616372495335436) (lf 3277089) (lf 3277089))) (node (node (lf 50031738707987) (lf 918820090991247388) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211743) (lf 15435874356) (lf 35738356211743) (lf 35738356211743)) (node (lf 1908841) (lf 138001058578458) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 10334978070) (lf 3490125) (lf 3490125))) (node (node (lf 15101075617) (lf 1008900880973791272) (lf 15101075617) (lf 15101075617)) (node (lf 127007486189767) (lf 1008908578226700346) (lf 127007486189767) (lf 127007486189767)) (node (lf 202317522370664) (lf 11812167728) (lf 202317522370664) (lf 202317522370664)) (node (lf 9060401163) (lf 8781442900588476366880) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 73735) (lf 1008906381418037302) (lf 7305766433879904206896) (lf 73735)) (node (lf 102266058326154) (lf 94563771777068) (lf 102266058326154) (lf 102266058326154)) (node (lf 52232641470487) (lf 125351439925334) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 7305658325498614562824) (lf 3252619) (lf 3252619))) (node (node (lf 10805715085) (lf 15033171979) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 100061329932340) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 140752589668512) (lf 1130494775330652172) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375405) (lf 828755799320117260) (lf 3375405) (lf 3375405))) (node (node (lf 51129505521685) (lf 837755298638151708) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028272) (lf 8265042165009354391606) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500509225) (lf 1130512368859136032) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 1507350) (lf 3408225) (lf 3408225))) (node (node (lf 15235113123) (lf 426024) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 918839884214009920) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023651) (lf 1130514569895690302) (lf 2023651) (lf 2023651)) (node (lf 10469212171) (lf 8560036937906308562980) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 221195) (lf 12482723851) (lf 972886383511928902) (lf 221195)) (node (lf 103915460059301) (lf 7084387488397454164012) (lf 103915460059301) (lf 103915460059301)) (node (lf 16711885001) (lf 16643981402) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 12349145096) (lf 3178765) (lf 3178765))) (node (node (lf 1243008891726479364) (lf 1106026) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1107989974287311026) (lf 1116998268757737524) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 107598678076773038304280644) (lf 1130500273425743892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 6125012668180596998164) (lf 3408183) (lf 3408183))) (node (node (lf 2214846491) (lf 900805694495195164) (lf 2214846491) (lf 2214846491)) (node (lf 7121298999747529801888) (lf 1035927976699183158) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 58830516477995) (lf 1130525563267301412) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408241) (lf 6272631660065350516762) (lf 3408241) (lf 3408241))) (node (node (lf 125905692565637) (lf 1116994970222805032) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 136352327729216) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147447) (lf 1130525565817438282) (lf 8121147447) (lf 8121147447)) (node (lf 126453166161960) (lf 7010528451209908797478) (lf 126453166161960) (lf 126453166161960)))))) (node (node (node (node (node (lf 548869) (lf 327687) (lf 8781415882289246978086) (lf 548869)) (node (lf 125355869642884) (lf 105560230330408) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 8486421118188385828936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 16846143582) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400971) (lf 105560230330379) (lf 14497022040) (lf 1400971)) (node (lf 130304007577765) (lf 9150422824656682041388) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711950553) (lf 15033253984) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 104462731952136) (lf 3162383) (lf 3162383))) (node (node (lf 10537312389) (lf 16643981323) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 1008916274136809524) (lf 136902151184567) (lf 136902151184567)) (node (lf 129757943210210) (lf 9933070356) (lf 129757943210210) (lf 129757943210210)) (node (lf 3522875) (lf 7453205263087864905748) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 918820093004709916) (lf 4228112411) (lf 4228112411)) (node (lf 9445602263833815416992) (lf 1026920777712959542) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 893035) (lf 1130507971215212582) (lf 893035) (lf 893035)) (node (lf 3359091) (lf 828753601236353050) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 94565113888779) (lf 7969849215037097885734) (lf 1335431)) (node (lf 1035927981061849222) (lf 6040502312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 126457259802696) (lf 6375989323) (lf 6375989323)) (node (lf 1121531562716496056) (lf 74771354271752) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6346382602072256233604) (lf 1117004867103031372) (lf 118760544075846) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 6510321693) (lf 138002266234954) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 666609712141336588) (lf 3195163) (lf 3195163))) (node (node (lf 14564139145) (lf 6715389547731715719196) (lf 14564139145) (lf 14564139145)) (node (lf 12953559227) (lf 125351037190196) (lf 12953559227) (lf 12953559227)) (node (lf 131407277777095) (lf 2056214) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 108861583835156) (lf 3227975) (lf 3227975))) (node (node (lf 10625756950164884652048) (lf 9150611967044938924060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953940559313576148996) (lf 918836584605384762) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960495) (lf 1130514568553513002) (lf 7449960495) (lf 7449960495)) (node (lf 3416479) (lf 8781650062872800903194) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 425991) (lf 1044936280029069354) (lf 4630618117)) (node (lf 58827831877675) (lf 15301640232) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728707) (lf 1035940071595622476) (lf 1728707) (lf 1728707)) (node (lf 1941693) (lf 6125057697579801018376) (lf 1941693) (lf 1941693))) (node (node (lf 1695879) (lf 1138774) (lf 1695879) (lf 1695879)) (node (lf 11879678096) (lf 9150611975841031946284) (lf 11879678096) (lf 11879678096)) (node (lf 53332690051105) (lf 1130512367248523272) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211559) (lf 6272613637970259607564) (lf 3211559) (lf 3211559))) (node (node (lf 87421711769747) (lf 1116978477548339228) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732417495893667069982) (lf 8264979114614571089974) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7047274537) (lf 16845586458) (lf 7047274537) (lf 7047274537)) (node (lf 3277145) (lf 792723697592205334) (lf 3277145) (lf 3277145))) (node (node (lf 2885984291) (lf 100059182432296) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 126456320278586) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007735) (lf 1071953476190060592) (lf 1007735) (lf 1007735)) (node (lf 85771235524636) (lf 10737975328) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1368199) (lf 1116992772475125814) (lf 8781541988576371720240) (lf 1368199)) (node (lf 59926403964941) (lf 1116987273641361452) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511405016791359471638) (lf 1026943867054456922) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 7010528434717234380808) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 1117018061242564708) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 102260621656116) (lf 1499191) (lf 1499191)) (node (lf 6778806339) (lf 137998105083916) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 7010555458514021908492) (lf 3178801) (lf 3178801))) (node (node (lf 10478164980977407000588) (lf 7527136358968959959068) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 918834385582129206) (lf 106115691421873) (lf 106115691421873)) (node (lf 1117020816129425608) (lf 1130534359092019232) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424613) (lf 557078) (lf 3424613) (lf 3424613))) (node (node (lf 24741763391493) (lf 100061329932328) (lf 24741763391493) (lf 24741763391493)) (node (lf 127557845983430) (lf 1008911876090445888) (lf 127557845983430) (lf 127557845983430)) (node (lf 2056371) (lf 2056260) (lf 2056371) (lf 2056371)) (node (lf 100064618266664) (lf 792723698934480932) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 548875) (lf 94561490010123) (lf 8560081975002093977638) (lf 548875)) (node (lf 56628003282983) (lf 1008916274136809512) (lf 56628003282983) (lf 56628003282983)) (node (lf 113263322349706) (lf 1026930672914841672) (lf 113263322349706) (lf 113263322349706)) (node (lf 13872496543863466164312) (lf 1130531064717836382) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 42333143965709) (lf 12885426187) (lf 999917876880851032) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 8412580083304722071596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51133398212635) (lf 126459138850916) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 108860778528776) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 819740897712603164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 112155958018100) (lf 1531963) (lf 1531963)) (node (lf 129757943210148) (lf 1130534358286712852) (lf 129757943210148) (lf 129757943210148)) (node (lf 3350935) (lf 747678906567671828) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 85769021210652) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 126456051843126) (lf 5033746499) (lf 5033746499)) (node (lf 893029) (lf 11141029926) (lf 893029) (lf 893029)) (node (lf 3252619) (lf 91269800181786) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 11543863340) (lf 11140628518) (lf 1597579)) (node (lf 26940786663433) (lf 704552) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1008918473160179788) (lf 7449862223) (lf 7449862223)) (node (lf 1007707) (lf 999873890375352328) (lf 1007707) (lf 1007707))) (node (node (lf 7527046286980775231620) (lf 123154362794070) (lf 122059347443786) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1008900880974135340) (lf 1450033) (lf 1450033)) (node (lf 53332690001999) (lf 1130484879457419272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375389) (lf 81373255860236) (lf 3375389) (lf 3375389))) (node (node (lf 118759605043336) (lf 8264916049926136627228) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953559197) (lf 123152416636980) (lf 12953559197) (lf 12953559197)) (node (lf 131407143297191) (lf 138004682096662) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 130851816718356) (lf 3457353) (lf 3457353))) (node (node (lf 106113677910173) (lf 10469851164) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687899719) (lf 102260621885498) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040902862) (lf 1130531061228175402) (lf 16040902862) (lf 16040902862)) (node (lf 3539325) (lf 7305658338692754096160) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9463472261) (lf 837769595577647158) (lf 8781623050071129653290) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 868392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14497235092) (lf 136353133035596) (lf 14497235092) (lf 14497235092)) (node (lf 17248821441) (lf 7305649318299359805448) (lf 17248821441) (lf 17248821441))) (node (node (lf 1140957193) (lf 737287) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 1116987273641803820) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401457348640) (lf 1130525561388253192) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408169) (lf 87970325725196) (lf 3408169) (lf 3408169))) (node (node (lf 837755303000948874) (lf 819740900128636956) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 864796144299327646) (lf 102266795671606) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258153) (lf 1130534358689366042) (lf 7047258153) (lf 7047258153)) (node (lf 3391835) (lf 101166478606358) (lf 3391835) (lf 3391835))) (node (node (lf 11208532131) (lf 112155286732840) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 900825484362317888) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007699) (lf 138002266783818) (lf 1007699) (lf 1007699)) (node (lf 918820095219302428) (lf 122056528871456) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 9740061023700435124228) (lf 918836587893719098) (lf 8781623053369664536624) (lf 9740061023700435124228)) (node (lf 11068532859376786292748) (lf 7527091331768779194412) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526426882121) (lf 15033172058) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 7010555456314998652936) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 126453166194790) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 12482723892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789635) (lf 1130525561656688652) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 118756651761676) (lf 3375413) (lf 3375413))) (node (node (lf 88521223348365) (lf 864776897476165660) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 112162400469046) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080077512) (lf 1130500274499485732) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359083) (lf 15972810774) (lf 3359083) (lf 3359083))) (node (node (lf 55528088969221) (lf 100062672109608) (lf 55528088969221) (lf 55528088969221)) (node (lf 1044953874296258696) (lf 8412724209487914467392) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1126035161941164210) (lf 1130514570432561222) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 112159514787880) (lf 7969786163542802956324) (lf 112159514787880) (lf 112159514787880))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764098019508268) (lf 891813892429758502) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 13422362664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285601153036) (lf 109958277054536) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136905775456473) (lf 6493884492663606050824) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 81000833945388945089052676) (lf 109960491647048) (lf 118760007204926) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104576584825608357357961290) (lf 15435907174) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227925) (lf 111059801817096) (lf 3227925) (lf 3227925))) (node (node (lf 10805747849) (lf 85767947091996) (lf 10805747849) (lf 10805747849)) (node (lf 11585104751532957909018) (lf 112157300195380) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731273252903) (lf 137999849668630) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 7010555462912068419604) (lf 3473729) (lf 3473729))) (node (node (lf 12819095707) (lf 1116978477548650524) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 864793390150582330) (lf 14161633475) (lf 14161633475)) (node (lf 7315693613) (lf 1130525563401519142) (lf 7315693613) (lf 7315693613)) (node (lf 3449251) (lf 828755800259641370) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 112159514787892) (lf 122056931524646) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 136347495645224) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 112157300310092) (lf 14966972615) (lf 14966972615)) (node (lf 1007709) (lf 6493947543058389352456) (lf 1007709) (lf 1007709))) (node (node (lf 81605370723245044590002182) (lf 125353654517846) (lf 122060286967896) (lf 81605370723245044590002182)) (node (lf 3288703017) (lf 11543429164) (lf 3288703017) (lf 3288703017)) (node (lf 12913148743045081579550) (lf 1130493675550572552) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 9395421196) (lf 3178785) (lf 3178785))) (node (node (lf 32437539397651) (lf 837755296490618908) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244527) (lf 125351439925300) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076843046387410583718) (lf 765696606900404250) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342667) (lf 765696601867108374) (lf 3342667) (lf 3342667))) (node (node (lf 15100813469) (lf 864785690750451752) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 1008908577555562554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040902862) (lf 138000521003056) (lf 16040902862) (lf 16040902862)) (node (lf 100064618266635) (lf 8781415878990712094752) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 11074117765) (lf 100064618528822) (lf 972878686393663536) (lf 11074117765)) (node (lf 94569476931722) (lf 864785690750517292) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775721031) (lf 1026943867054456918) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 6494001586253917896712) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 864791188308672564) (lf 12282388643) (lf 12282388643)) (node (lf 140752589668568) (lf 1130488178260787212) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244331) (lf 6272640659568023879692) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 100066027552796) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844192414) (lf 105565330604086) (lf 105015844192414) (lf 105015844192414)) (node (lf 8121032777) (lf 1130500274231050272) (lf 8121032777) (lf 8121032777)) (node (lf 3539291) (lf 11811553302) (lf 3539291) (lf 3539291))) (node (node (lf 11476983971) (lf 125351036878888) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 918839882871832640) (lf 57730333745221) (lf 57730333745221)) (node (lf 679987) (lf 138003608961118) (lf 679987) (lf 679987)) (node (lf 85771235967004) (lf 828753601907441700) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 900799099506311300) (lf 1026922978950807610) (lf 1507396) (lf 900799099506311300)) (node (lf 103915728511147) (lf 819749697295401004) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101272265) (lf 126450951569498) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 8781442887394336833544) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 15436177510) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 105559156588596) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 1130491477332590612) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 720657306387398676) (lf 3506485) (lf 3506485))) (node (node (lf 846763051944411276) (lf 900805693421453340) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288670369) (lf 12214517814) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076801099) (lf 1130512369127571492) (lf 61030076801099) (lf 61030076801099)) (node (lf 3211631) (lf 7305631313796454940698) (lf 3211631) (lf 3211631))) (node (node (lf 88253503491431971867082756) (lf 102260353220648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50032947060803) (lf 9150611986836148224064) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023543) (lf 1130534361642156102) (lf 2023543) (lf 2023543)) (node (lf 125353386082344) (lf 1044936279626416164) (lf 125353386082344) (lf 125353386082344))))) (node (node (node (node (lf 1335429) (lf 94567328858156) (lf 1071957877524906022) (lf 1335429)) (node (lf 100066766635142) (lf 1026932871938015272) (lf 100066766635142) (lf 100066766635142)) (node (lf 129756131049612) (lf 123158724870216) (lf 129756131049612) (lf 129756131049612)) (node (lf 136904835801273) (lf 81372987424776) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 95118293049477) (lf 13422878792) (lf 14898937924) (lf 95118293049477)) (node (lf 4228259887) (lf 8486403088396713525292) (lf 4228259887) (lf 4228259887)) (node (lf 6510321755) (lf 137999850315814) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 127552476479496) (lf 3277079) (lf 3277079))) (node (node (lf 14564139157) (lf 85769020833820) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150620029082) (lf 125351037157428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798918) (lf 138001460477974) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 12349243412) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 1008892085552283676) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 8265042167208377647162) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906480301) (lf 138001058709546) (lf 15906480301) (lf 15906480301)) (node (lf 3187075) (lf 10335322138) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 125353654517812) (lf 7010555475006696325162) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 15033172008) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6107619411) (lf 123158993305676) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 8781343808202534502408) (lf 2056429) (lf 2056429))) (node (node (lf 1695889) (lf 136348770959446) (lf 130856782774366) (lf 1695889)) (node (lf 4362477585) (lf 8412724198492798189612) (lf 4362477585) (lf 4362477585)) (node (lf 123160269275294) (lf 1130500272620437512) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178789) (lf 6493947545257412608012) (lf 3178789) (lf 3178789))) (node (node (lf 85231410240267290920763402) (lf 85767678754844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 868404) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047274597) (lf 1130507970409906202) (lf 7047274597) (lf 7047274597)) (node (lf 3277139) (lf 999883785980035094) (lf 3277139) (lf 3277139))) (node (node (lf 123708011454609) (lf 1026915279751708712) (lf 123708011454609) (lf 123708011454609)) (node (lf 927851487757353094) (lf 123157785346106) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1657385143260479536) (lf 16845766704) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 136348770959367) (lf 891813892027105312) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 188423) (lf 1026920779927552054) (lf 7969849220534656024624) (lf 188423)) (node (lf 1417261) (lf 94564040212524) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 15301640278) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 7453232278088559411208) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 15033524320) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 100061598367796) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 140752589619360) (lf 1130496974353940492) (lf 140752589619360) (lf 140752589619360)) (node (lf 3391789) (lf 7010528436916257636364) (lf 3391789) (lf 3391789))) (node (node (lf 51129505521677) (lf 8264979100320919928860) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926223028256) (lf 8486403093894271664182) (lf 175926223028256) (lf 175926223028256)) (node (lf 136904835916005) (lf 1130514567882424352) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440993) (lf 118759604551702) (lf 3440993) (lf 3440993))) (node (node (lf 8338730055520019054755) (lf 837769590141796392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098123534344) (lf 112163071557696) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2023635) (lf 16845881406) (lf 2023635) (lf 2023635)) (node (lf 10470121500) (lf 6494019616045590200356) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 352267) (lf 12483387450) (lf 999907981276201030) (lf 352267)) (node (lf 95119232770189) (lf 7527109346167288709164) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777865) (lf 1026943867457142880) (lf 1777865) (lf 1777865)) (node (lf 3195149) (lf 972878683709308936) (lf 3195149) (lf 3195149))) (node (node (lf 1220755) (lf 868363) (lf 1220755) (lf 1220755)) (node (lf 1107986675685277862) (lf 12885426228) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 107598678076773038304280612) (lf 1130507970007253012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 6272586620770541846548) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 109961632350236) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 100062672404534) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 109412288176133265261609034) (lf 1130534359360454692) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441009) (lf 6493992588950267789338) (lf 3441009) (lf 3441009))) (node (node (lf 94569074278532) (lf 12482723880) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 918844280918343752) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798679) (lf 1130531063375659082) (lf 7986798679) (lf 7986798679)) (node (lf 7113867275) (lf 7453250308979743342630) (lf 7113867275) (lf 7113867275)))))))
set_option maxRecDepth 524288 in
private def p32999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d420784050cb2355c69d8ce11ade36746e18dbb02ae124c132892c8cb3017c8de91bb23961964130826319b5472e1508d5f19d635146fe80d902ae10bc8b651bb8c8205d466f8d6b1a7235546d38dad04d2055c249892c880b03048bd91bb1a31002e033800b039e10128e4d1c5016d198633080b6a38f1e3c34e51c58d3a470e3c7868a8cc3198434646ed8cc61bb28e0c0070769002615082c122de1b9c004805f00c6195468c8d230da6447412791bf8af634928dec07d00fe34e28dbc0d71999465602b81fea30b020c0b7916883df1e7c34d41eb83da29a20f3c1e703de07ac531516d80be46128aac05f007e035403780b722da19c2005c00b00ce10162028dd4903b118408a440585ea087a005c6410c7e020c8da82911c1a007c0188035230620748aa80bd019205ec0cd81930156029c20781730822054c8db80312306070c320863f236a0a4403f82a7237a017c00591bf1a76370c6dd80ef085e124c2bd8405232a0502355c7790d5546fe11a82610cb2373c08d8cc88cb30a9c03f84290af62aec12786d50cb21a2405b80d91a62124c6b2400b9ade34cc6a88d7d1af203bc06c800aa2ab190431f8083236a0a4431e863306a60d5c17a9155070e06d405351bd8c8218fc8da82910c6646ec1ab82f51a3946ee0189183006a03240cd840f1a3634546888d251a5609842bd8493157546de8db8d18903b190431f8083236a0a44706881d05ea271452791b91b3d4556320863d0c6602f406e91549aeb35d465b83cf1aed46e6319824713fd20760189183006a007c320863f010646d4148863306a245741ab83590156029c064817b0336064c2088153081e46e468d8d191a2634ac68a8d111a4a0a8403f80d9085e124c130881d22dd46e602f91b723720a9c03f8dbb1af2357c6fe826101b210bc8b751b98af6293a8dbcd551b3a34e46d68da701b20a8403e80ef001710bc249800aa36b18cc0eb825ca36714441dd51b186b206928d7c63306d20bd41a851ad87ca1132330c6610d3e04328d5c6330bce176c1ab835323530da417f51a7853a018431980b722de1a2c1ac865d06a21b241738212a34b0d641738350a2fb45f4362416b82d6462a8d1c561040946863cf86c4a33f190431f8633052a0a648cdc0872335467614c919b83a209728ccc4330985465e3cf87228e6b1e84344400b82821a9c35586590cc21a2439a80b7001610021b7c1930c660dbc1a951958d561de439a519381b2463a8c8c63306a6032c1ac8423231f06948c6c0b722da1ada8c5c633231302140a6516ba2d6055c0418cf0a30f18cc0c9836b06a5461607780b70d0e1a2434586550cb2197435b86a70d3a069c0a084ad021d460e0cb914aa2eb08bc06c917500c2069435d865d0cea01bc0208deca3030434037917f8d3645f63cf8670a2f718cc8bcc08704b1441e0449106a2ef198c36647718f4e1dc2103c6cd016e198c34742018402007c103517582fe34ba8b9c1c9042545c62618e10a2df0b0405b86e722db1e7c343516b82a605540ab8d0f19e245a602a80a6a2cf10ac21391659bee447470051638c6603141ab5161824e45328afd1571afd4576319915b817a0d5a8acc06722af073c10f47818612188a336c66d0f0145561c38352a2a718fc28351518042453e01a81fe8f471e8c31d514d8bca11328a5c633229302140a85131886e130a37ec3090c4919be23885570ebd19a618b86ff0e0219bc33486ef0f221bf416f8611045a0bba0edd1310dfd07660ec81db0bdd451e23e91458ac618820b1c13b02c544b689686fea2871e4c378c7a70de119ae3ca866b22831c541ae513f8bfe0ebc23251398c76133c89c87a4a27b181c32683070c4944ee0ea80368e2319bc38846fb8f621bea89cc7a70eb944de0d1835ea26b067c899c10302e544c63d886eea2170b843c5c63b22161bca309c5f10c251d363c585d88d5f1d343d886aea25f1ec43a6512d8f621e423a0c7b10e811ac6358912b8f2e1bca0eec1dd04ad44a62cd8418a24f11e43258620a24b0e9400b871d0f3e194a3afc60f09961e543cb875ea247074c0e89118a243446488fc08703a2095a204c3910811447604484310722103a88dc79f0dcd0c8e3198329064544663198322a22f02f405f84baa22b0cb4324511380d20efa888c7290a571de434f45238a4614ac2f7510f8186031c01b510d8c761d9c885c7970f5107560e981d50bdd44260348431077d441e219840ea20b01a43108605078d440e3268628a203181431350ff817603140e050fd8c662f2287dc06501c601da87cc0e506ee0b22204c0890862102287bc63d09bd12f66648493199d12e625e80c9097143d631d835d0f4a1e9c38950f386621922878c32f0c9143be250862f07f6162c876c4970c761d34875c7b10f4543a62f8861109fe439e3c987658f4e1d92872c62f09421664871c26d21c318ec37187830f55437e2f290dd8b3e192286dc5ed0bbe065c17e50d98c5e12841fd849ca1af192c18490d5890e1892869c0f5029543462f8855d08e21852867c5f10bfa184a866c447089200da2d3c5a50b4e02da865c59305721712864c63105a60cd418a4bcf893e18bc256843f092d2d765ae846d08de2f425aecbcf08e22f825adcb5d16b611c45b94b5d88da11bc5ae50c78572164c13650c5842208f2307c5f10c1d) (ReplayFast.packedGroup 6 0x19a487e84b10eee2e4404288fd067e23fc0d492750192066469581471a2e08948da9157043e144468c8d15006a070c59f81e5081e093c69286d5084e16d43d085ad1a5d051e0d49275017a021431e864122364994199819f070623f43198211192e051c0a7817925023454919822b009e32c2940c63d0c82446c9328333033e0e0c93fc285058d051e05e8cf3010a00740a39233135e056c66a8285014d49d60d480850c7a190488d92650666067c1c188fd0c6605348a581790062007406f821f1a2e084464b92752467345459f822b03da08b46588c931a5a158403b41a98c7a190488d92650666067c1c1838111fa0bac17681a9229600c410f819f0c820214319814d02f231ec2f1862b0c7e327c1858b3f24ea326c6b481e503da2b4464980a50a12313429e84a10b22463630888fb8c761e4c3d387a483530bac042819f11fa190431981a902f226bc0a78031043e33e40ad8cdc8353066405e82eb010a18f4320911b24ca0ccc0cf838311fa178c31f86330352053c018801d043e029c1428d69167e07b42868c9283530bac47d88ff0c82446c932863d0666067c1c0818102a6463467c92331b2e03a40938cbb01aa06940d486bb238e043a8c6c63d0c82446c9328333033e0e0c47e8225167e17d447e915705d60b4c157918d192607b42a782df047a49b637a926b8f061b428c6c5e30c7e14242968c631c0e11846f84777896219a487e88fd149e19043198b91067e31ec48088ff231a34c468982eb1aa608948da9157043e14446aa8d51006200d40e18b3f03ca053c0a88ad1049e05e406480a50daa103c2da8c4d0f42357c6b383f50b5b1ddc2d6518d8cd2240488d92650c6649b4258926b1a79327600e804f02f2053a258c633193a02140798103029d06a619f8c7b095a12c48c681a8a46718f426d8d171aa6365c6ca84590992316264ec6690666446c932927f1966344407b88fd1a7a0c2c5c88c9d21fa19a452782d305da0bac59f8c9b1a6a0b848ab86f91a661c6c11c9232a4ff190431e811702360e0293ec47b089d49ee2da8d2e8cd319a487e52738c8202f40c89273058549e6319836906a119a63348b90a4ef064c1b7918302d600c400e919f03fd49d6042863302a205343208031003a03cc0ff9273850a05e23a7c7a70e9d49c62af85088cd30b4c527862b24e2326c2f885fd0cd22cfa938c2d3167e17d4527862b0c660c5c37f87b10dde49c46e592551a7949c62f1863f0bca2cfc16f82e103c207b407b8c930a12187c227526f85760d72936c191036a05323cac7970f2949ae2f28125089d49a62fa82cf05c1499e2078ddca4bf09746d0511b86b2497c87e46d38da6446c16052658c66497c5cb526380c218cc8b9821323be34e2930c3691a79497e5c8833517f549761ae87118e221bfa2d7d1dd0a2216ba92dc2cf05bd49666ee84291bc9495e042863304b149560cb8356a4a706440b5524f810a18cc9275251810a18cc01d803d19ca33fc927c0f302da053a8c2c0dd230949362f882cf062e1bfc3d887910c21492e69c857b1a892a265448dd4897b12f46595249887616d28ddc29b053a360240ec05f1b5a36948dd818d1039488621584272441491e11a8d68a48b036c8f7524181e6460a544c2af151249049135243839e07fa8b4c0bd018245a2669d243248a334c0aa8cd6a48b056c0ab8cf4a48733dc698815919b148d60939234a47718cc91d41db8bea076a920c633247648fe06485b4a47b108c2da523b86ae0c141a952399abe05fc69241db859e076a905d20b1a2205f468952379aaa05fc68c52358236113a915c10d01de03a467a520d8f3e1b4a544c633138a2a241148231245629ec1a882d306162b4c53485f10bfa4832919c79d0c2148ae18282bb15294826915920919bd46e66d3911d1b49469e0e491a72372293a918c0870c66096412e825f0386469a917c10d1a3148b6114822f196d48ae13482631ad548a63c78674a40f01841179206a3af18cc03c807d00fe34d46c0819723ad487606c921d1aa5489e0058d92a44b054c0d25223885210b4910cd8d223a362a90fc05f016e471408a521d81ae048465d521781ce03bc90b521b88c2130c6cb41db85be076c18b52198f621bfa90bd1831a6948560648356a42744746f8521181b2035c65a520f8bea483616f91430c21482e0bf81851a6148261308cdaa40f00f403751878c66179c2ed8193230e0bfc1ab52059b1a14746f752038f4219fa900c2e722e547fe69a8d450a3a44746a150eb8bb218ec8758786a3fb37c48988e06a3f7168c63d51f980ae029a8fbc6c723eb1e8436a51c3a3861b228f9c06123b947c6343879f0cf947be041804f014d47b63198bc6a3d71904027805102ed199e214842d1bdd198e39680b70cce1a4232ac6c50d9a195433186710e56470232ec65d23d31a2c05b51e7816e1a1c34586550cba19c439391c1a38201ca8f2c0b7076a1a2c8f1c78f0e4d478603080631b15477e0e1825ca3bb072410a51db871e476623083baa3af452c8eac03104b9474e0b58d56a3a310a421691cf9b7644746dc400980fe098c0698008a39b44746f951cb8d3a04328ddc0e701de460c69c440581de1982005ce0d001610146ea465980de000c0864405a33e45ec03386410c660bd48c38357043e0304064817b0336065c01a81c3039e)) (q (ReplayFast.packedGroup 6 0x91c5a751df818218cc8b9821323be3462940c19724fe347c15481911a26035405885e70bb6082418181350da20174320863d0706346c117835b10a24b7a93fc19100d649fc94092dd81aa48446ab5281a4fe02c40cb85e70bb6082418181350da206440cc817b01920174973822f0456370c6ab8d6f25ba4a02973c0b102f64b9c1548658a303030431991730426477c6aa465980ba19643ad86cd0426004400291808cb3017433c86a10cb14ba62179166a4ff49fc05881970bce176c104830313e5470e8e18218a5cf02c40cb85e70bb608241818191033201749288d5b1bc20354037867725bb1de49608b80a5a3357c88e8d5ca5831af434f817b01820174319810d0226039c256814f02a6069a93fc0bd05920644115927f016206640bd80c901820174319835925a20aa496e92e71ad635f4959825d19b6070c03d92c0a5cf06649508dad254205ec06480bd058e16d41428db119be10bc03d92e5816e0d1c34692e38ef21c2a970cd552542354293fc0bd01aa033c6a8927f19b14b7615480b1026a1b440cc817b0192017494087790e160d1a8ecc17b0182017431991d8a5a302c409a86d1032206640cb817b0192030402e86331ab635cc06a92a11b424a043bc869f0d7a476608681a501ce4b42058c1350da206440cc819702f60324060805d25ba0bac0588d5b1bc208bc115820d042203546da8d732542368403f85b51bca10bc2bd80b71bba1a2c88e840f0f1e376c1c4872723b14b7609a86d10322065c02e86410c7a344c68f80d505524b741c19273045e0d6c44792df8322344c0cb8d1f06b6066469592d502f618cc8b7825f24ae34641238b98a5bb46c466a803b033234ac96a81971a3e0aa40c88d1301aa05ec02e92d9016e1a243d086570d0e1e7c35b86710cfa04d436880bd018218cc037820b012e053c0a981a5012a4b6e1ac83f984be0b0a04bc1911a260324060803301ce03cc207801719e634941fc815b012d46c60cc8d2b25aa065c68f82a90322344c06a817b00ba4b6405b86870f3e1adc338924f19e600f4037822b1a2a46c491952d980fe01ec68c92d7a566335296ac42708564b4e692911d1a4502c60c881970182017431982eb24a2356c06a806f0ce219cc3cf87a10d0e1a6c33f92cd01620a741518db51b42495c959825d04be3394018809525a3054c0a752cd832e06446ad80d5033237840bd805d259a33fc074810f08c2376c88e8ddd01024b3e21380b6a59b065c0c88d5b01aa06646f0817b00ba493c672807b016e4b2e213842b24263772939cdb505d6346a8d8c153032205ec68a8d13236249ca964c17b017a190431f82971aa246c416152818546072403f868d0d9602dc10d85110b5616e49644cd7819a03540678d3119ae0ddc94052c9a2ce3842963c63324a94b16077818500fe0c4c175813f2532471c354519ba2362e5a39ac017016e1cd432b46db8eb61b6a6b7c6331ade466c6ce52c383924b061a387090e1a1e3c3ad86c90d1e086c05b8511085e16dc8b352bda57a353a950c1d125414afe2078d78a57b0c4c6d852bb881e36ea95cc1d105291cb6387872ca56f037c9598d81054a361c95ac36905914ace041863304f20962958c42324464abe2da8d9a8d5b1c343ad86aca3e347c405b52ad80ae09fc0e881fea5571a2405b525381aa033c6a9925319b94aa60748d16a45718cc915810d010a039c0a752a79b3a0c4c6da52a5810e46d2951c5ad06c54a86319808704ea096a94fc05924854a76189813ea5370174067809500e248a4340529981de043294bc3130499126624f843f095a1262947c4ad190149de319819706a549762da8dc8a47701fc126414d810a190431982c3017a037c0a686ffa29603cc0bc46f3810a1904319801d00b2015c0a78151032205e2368cb3f1a8e1b440c8914b006205ac3198bc90dfe02140a385e70bb648ec56886f324ba49dc17e525d8c82179c2ed862b0c7e076c1998303236a43e414a523b8322452c00e803102d6179c2ed825f24ae07fc9048d6f06de039417e830505851bfe6a38085149e07843688191229605ac01886f3167e079456846f38c8218fc319825d052d1b460a38d4700d649041848305149e18cc5e48bfb167e326c2fa82cf0da21bcc17082df01ee08d411c812b06c611a438c86150e361e72379c6d10c56293c0a38d4700d649043198bc9060a2fec59f830919360b3c2fa86410c7e1be437786f30e361ec43cb879d0dfe1c5418c836304860abc11d82b50c2a2b442348295249e04aa368c62b149e051c6a3806b248218cc5e4830517f62cfc1848c9b24ba179c2ed923b0606082416785f50bc618fc1ad928f05be1bd43c186d1047a14f42a9850719254a3e3158a4f028e351c03592410c662f241828b3f0612326c16786410c7e078411c81e515a24a3c3d886ff0632090c94ac29125270a5c948c0df05914a3e2fa86ef0f220b8430a80f708d204aa92ec2cf03b60c5c11a925ca477065c91d52418bce176c094924105f94a362da8d668e031e9c380528b80ba03540bf81a5021a471c35d5289817a0b22943c63d24e94a16699928381be4a0614282c2a4eb137c25c52338106037c14291f88eef0dbc69d4669837a137a2d6c7950e2912c61e78d40828f12c40a38c7b0bca113c23d8c870972318c2568d4c8353131425c4147949e) (ReplayFast.packedGroup 6 0x190404b817502e60174035806f00e208bc11580b11af24a0c6dd40b180aa0324060911d0816103c6ba80a5229d025e0bd80c90182179c2ed8633032e06640c8809701620424078830324a6361c6cb8d5325b24b346c0925704ba097c0188035029e103c0a98d8d0102089c1ad8b811b064b04959877919ba1a0c04a4227a5b2494c0d2928b0d7a4aa43bc8cf90d06493c04a8cdc81e303249528227048a37fc078424580fe36aa078d2a5021202c40c8819702f601741228da11aaa035419d80b70d1603c43c7800323950cee95280c9055a16d46d840f1816206449528d5501aa065c6d08227021205ec05e80c100ba18cc343868b0f3e1e3c33e86b70d3a04348ec80e706b20d6c0a78d9d02a60b0c078825f0129091633f81090162065c0bd805d048a000c928810d054a4722122c67f044e0424058819702f6032406280c100ba18cc122814f006200cc073840f021a1a7c3bc868d0e5202dc15282a7044237746f285110a5e476c6ed4245832201ac12292dd032e09148688153044e042409a86d102f6017405b868d01e21de419d870b04c6091c1a48db4a1a30a9414d8db4848b054c113819702f6032402e82450cfe03c405b82a5054e37d62da8de481e304240588191032e05ec02e85e70bb61a1c345868d0f3e1e3c3bc86710d6e1a740378071021a03a40788df52582069c5c082fd06122cac63e85f505c2450c8684df599b2493c67b467f8322194e06a8d60848b054c95281350da206440bd805d0116033c19d825f048a099405b86870f3e1adc96481cf0de607fa19dc0cf044e0424058819702f60324062805d012a4a6c340867f07921e3c3d0869d0d12044c05b8461054a0a9c6ed8de50a5e0f12113d2a5021202c40c88199032e05ec05e80c100ba18cc6f08d651b5a035403f82a5044e02dc343868b0f3e1e3c33e86b70d3a4764086835906b6039c00180e91b86053c68682c302a6493c12f809519dd089e0cc80c925de37f488e8df3085a16d470841098162025c0c88199032e05ec06480c501820174173833b1b2e37846b292a501aa36b403f82a522be35f401f81c71bea455403786710f3e1c8c32992ef1bfa44742078df3006a0e2411380171bd6144408483cf076d4bbe0648425085237cc7088e0f8a5e16e26fac33b03320b9c04b8d9722be35f49528dad026a1b4406480c5018208e410f8e0f006a46c42078e110af637f219dc0970322065c0bd80c9018201743198df524a6361c6a9922125b24b346c0925704ba097c018803503a2053c2078d6902a63634040833b0f4219fc04a8cdd2566360c1ad829f25d708d48b7433b8d121ae405b833b03494b3604b9221032e361c92981350da205ec064805d00fe0a9405b868b0f1e1c9c9668d8d0af64aba96cc03b007a33749278cf8a59b025c91080b10192030402e911d081e362c1c48461076636261e78d889beb03246fa8dff885e16d48b34df5a54a02c40c8819700ba37d439187270e521e7c3c787790ce21a2c34f92d9007e37fc6ad8da1259a0354153806f1bca08e48d88de29bff4b6401f8df50e4e1e3c34587230f3e19c4952819102f601749758d5501aa01bc11c8dff1b5e02048d880b725db0ab46d852eba5b237d4393878f0d1604d4368819102f6032402e807f054a02dc06a8dff0af64a3296ccdf50e4e1e3c34582e70322065c0bd805d22be4b7c6b98d5100fe0a9406a80b69beb0b9c05880c51bea4b648ab92e78192030402e806b1af244742078d77071211846ba83b2a5bf4a948af8d6aa5b337d46ff51b3819203140608ddd223a103c6ed8035071211848d982269bff4a9417380b10322065c0bd80c9018a030402e8633043e08940188035029e103c0a98d5f1bba369c06a807f054a02dc8aa868704721e7c6ff86b70a5a06946f7833524ff11845da4df5a54a0b9c05881350da206440cb817b018a01740408df50af636846aa82ad22be35ac8aa8239044a36bc288852d23b636928afc0c522ad37d617380b1018a01746fa927f25b214448ed915f0a5e455c6bb515f85ce03148af52d98192031411385b9039e35fa93fc081254a02c40c8819702f6032496c85b901024a9402e851123b614bc6ed8d5d24fe369296ccde51ace36c493fc2a522a937d6062805d043e08940e7851123b634b46fb8d7f0a5a08e47094d2d8a5e46c46bb82391be902c604b81350da206440cc819702f6017468b8d131a3e34ac95280d525aa346403f82a5016e1a1c345879f0f1e19c4393927f05ce4a04692857b1a5e02c4696528181920314060805d223a103c69180350712089c6908511079e0ed28e0c511044134b6064805d0b7214bc8d885111a4634b41ea91c0a4ff066469592d5032e347c04b8d17254a346415281911a2603540bd805d00fe02dc34687790e1649fc68d835b068d49fe0cc8d2b25aa065c68f80971a2e4a9468c82a50322344c06a817b00ba01fc05b868d0ef21c2c0bd80bd068e477e1ac82c8a363032429485b88163025c68b92a51a3204d436880c9018a03048ab821f044a345401a8239081e34b469285290af634ba04bc1350da206440cc819702f6030402e85e70bb618cc1048303016249fc6898d1f1a56035415492d525024b648d880b719aa1a1c344868b00761e7c3d0878f0cfa195c36491df045634549508d190392025c0a78153012a))) (q (q (ReplayFast.packedGroup 6 0x1e242ec469b9aea05ec02e86d90d36084a36cc0c9055637d2365c00300020324319918706a20b9c36582ab25191b2e02e817b23021a6e366875b0d424a62341cde1230e3592078c3590006000404b85e70bb60ccc175830301e206c42d489f3017a08bc1648dc28b5301f417582a902f602f402e819525321a7c3bc86cb0db24604117822b1aae4b8416181c90626089e12f824c841b0b246ab420b8f1e1a7494c41b19a9a065469840f185d603c404b8d4681e30ccc04b84ab033a2e04058813b12ae06c45c284ad16ed02c63198b4e8007000404b80c90182179c2ed86331a6a354c8c381950606361c6cb80030072124c6c6911d081e362c01a846104ba36041898bb4807318cc5c083351775000e06492af0002354c8c38d87012e34d431980031b020c4c0d98b98800700046a981951b2e461c6c382ad2442025c69a807d02f60324060805d0c66097412c803503a2097c2078d691b1a124c5f68d8506ee360c06b92ea800302c43418001000600e417392791b0900e600180b10d0600040cd8d972442485c8eb80971a6a03540bd80c900ba4a64945869f02ae1de466e868d256602dc6c082a7255d000e34180b1000203242da92268003066c06a809702f60324060805d01e2089c8a7869b0d761af43c787790cb619d434e86c90d1a1bac000806f045e08341058d3b1b8601f407780b7002e109c1c492ba800303540bd805d0002000c0878039045e08346e180b708c2109c8e7403981aa0324062805d00ea0f2401c8d6f1b860a8c8ee84610a220f146dc403980760014000803901aa05ec064805d053a33d405b821502a616a42da91748d37089c06a817b00ba06940a986e90d361a7c3cf87790ce21b9c34686cb19c601bc01c8001000a00ec0208db719eb05ec06480bd01820a7416080b7042a097c2d480a70b6a33c2671c22f1b7d1ba60bd80d5034a06ac31e863301e20b9c1a88641033e089c1c3819b012e1ba41178d3b1b8605542648cfd023e3702374c17b01aa06940d5863d0c6603c417383510c82067c11383870336025c02e8cf501de37fc08786e919c61e3c33a806f008237aa67acd4d0992338c6a4810f01d2047c67a514f8c66089c06a809702f6030402e822b19f219c433a879f0f1e1a6c35d86e9035606946ff8d3b053a0b0412f826104b234e26ffc153033605ec077815502ae043c6718dc319de343414e82c104be45a2671c4ad1471089e07882e724f23752078c09702f619fc1138d3b1a7a0da4078422782f619fc06a805d00fa03bc94c928b0d361a7c0a981570f3e1de407886710d1a1b2c67c822706d2338a67cc05d045600fc0374ce399c648cc6b846839bbe1a0c0bd8dff01aa0aa432c822b0cfe179c2ed83030162025c06485e319f21b4469d8d33254234e42da8d4f249615ec88e91ff0a762e3a67cc17b01aa0aa432c822b033e032402e86410c7a01f4077929925161a7c34e87790f1e03c43468709070602dc1a185b5062604ec08485a516fd1a0e6ff819f012e067405880d502f6017469a8d8701de4a64341928b0d3a33740a981550f1e33e4384916923963604152913386260d0a6ffc19f012e067405880d500ba37fc69a8d870d0633748a7815302aa33e48b491cb2266025c69a8d871b020c4c320863d0c660e0c5cc51cb84be0174959827f1b0635a414f8235007e0b0403792290dd1453e3418cdd012e34d405880d502f6030431981a505621af419f83130ef23604375825d04b24acc0e8825f1b0635a411a82c08d07025c69a807d016203540bd80c10c66055c0d282b10d7a0c4c3bc8d810d06096412f803b012944ce03e817b01924acc9198d811ad20a9418981c70562055467c916904be09342da86d51b361e8491192aa856303bc03e833b027d02c6319835901620b9c1a882b11bff0bac6ef4d75818218cc0e181c924bd0cee35387a10d7206a60d481a685630d6431980b105ce0d440cf80970c82361c19a8d852266025c69a819f0c7a18cc4b18155034633e45df811f09bd02c61ac80d5012e05ec05e805d016203c469a807d25321a6c34f879f0ef219f4338868d256202dc1588d69007e01bc11a8d831b0a0b0c95b825f06763372158c0d5017a030402e82b100de00e401d8cdd2466029c6c1827f23750ac604b8d3500fa0d6406a80bd0562360c91982c319ba097c354c03b067503c604b817b017a19fc07882c91a7503c60bd867f01e2035402e807d25321a6c34f879f0ef219c434686cb25123384113803b045601ba33fc0d5045e0a7432c433b82ae0252084cdb1254235fa078c0d502f602f402e80f100fa4a6434d869f0f3e1de4338868d0d960424117822b0592089e0bd80c91ade072415180b70436474428885b91b9102c61ac819f012e19040ba8d9301e201f4320819f012e05d402e817b01e24a6434d879f0ce21a7c3bc86cb021208ac117869d0f1e1aa407781530162050409f8493044e35bc6e1824303364a9a113d2b3250635f46b5819b258a35ca084c0d502f6032402e865900de0a7415182ab000a00fc6b78217256614442dc8db081e3035404b817b01e2196414e82a31a764acc69c40f1812e08bc11581088163054c06a809702f6017405887790d3e1af494c8113034e3514262911d0972350c2308d4c8163067c06a867701e202c2084d2851a7503c60208de68163) (ReplayFast.packedGroup 6 0x5ec06480c10d5236ac2b9857b0af2002405b868b0f1e1c9c17681b11a8a44742078d111a860e2423084b107650026428842f00110bb618986331776025c00092a5237a05ec02e862b016e1a24345868d0f421e3c3bc86a70e4e1c2c1a482e708ba0bb4077813f09460ba421f8bb485db00049408d2485d30bb417490ea88bb178c31f86330be62f0c8af850c862303bc24985770ae205140a084b5096e0c44253846308ba43aa354cd471b560c4c87e4009885a0654004469ba23a37f2078d2a5237a1e2469f8de51b42378468f80ef01e21a3e0bd92cb016e1a2c3c787271bba46cc88e82e71bb6199e230921e868f00049528da1012e46f406480c100ba00fc0e38017049e0e242bd92668417000495280c90182190431e863f033e16d40058383041a1a0c105835b057637946d085bb1bc60d1c01a81cf081e0a446ee857b13810d1e00080971a7e4a948de817b018a0174110821f0a5a0b9c6ed8d1f085a1012105c001019216d4005863d0c82067c1c18683254a083404b863f0c66199c1a38d4f1b62169c14881cf00024a9404b92bd1a9e05ec062805d043e0b9c1a18d2f04161c221a3c09700024a948de817b01920314060805d0d1e45bc11a8347043e4b7c9328035039e15ec95f4347812e000495291bd02f6017434780b70d1a1de438582e7068d199e04b8001254a46f40bd805d1a7e379434780b70cce45ba347c5a517f51a0e15b82b91415199e11a868b1ae61e3c8af8d1f0d3a0b9c94c45ab8cce37dc2128e008b531a1c05b45a786b60c4c53e420da1a20a7c6d04207a37a34e40e481ae816302c415582ad1b0d02c66cd82a91bc900268e68dfc800719c437540018006000404b817b018201743198d111a2e34ac03e80b125aa002468c825d006a074468a822b247e34bc1558207035e035c06792d71a35081e06480c50a2214741e38d22835f081c10a40098002032493d80011a2e000c69592d5012e34440048d2501e3124c2bd8c7a80130324060805d223a102c2078d2308220e2428e8d2100820f3c1da87230f3e1c741d240038002025c2f385db0c66066c1818d1f1a22345c001822f0456346c68a92a11a320c4c0048211169d00260008d17000608bc68d923f012e34440cd8d1f045634549508d19062602c403e82a9032a344c06a817b00ba18cc0788009178d03c669785e30bb618cc1298bc50daa14ec3d0911d0d12349421480b68013178c2ed8d2f0a7615ec88e8d248007000468b819b1a3e065468985e70bb60c0c0648003223600e493d80b1012e344403e82a901aa05ec02e80090d9a1d6c34780b707fa10b49694009855218cc109833513fd000e0008d170162025c688807d0336347c15481951a2603542f385db060605ec064805d0012085428880f10b72346c697851d1a4644746928429016e1a1c344879f0f4219f436a80031a320c4c2bd825281e302c404b8d1100fa347c0bd86410c7a0abc1c19265247e34bc2d586ca8163030431981c30392097468c400980ba00040cd8d1f012e34440ca8d1301aa01f42f385db060605ec06486410c7a1b343ad868f00120e0c93285a724f5002600080971a22345c0cd8d1f055205ec366875b0d921e3c38486850006346418983448007025c688807d032a344c06a80c10c660964959825f0d523352000c17b00ba179c2ed8001000603c4004833305520bac18186830dd21cac10680cf016206542d4918119b21b24959878f1aaa1c2489940b18666025c0ce82eb0552030402e863301620c4c34d82130386071412e8d6f1ad6337c91981af16ad1a6e0bd869a841b0bac34186e905520ccc04b817b00ba277c0ce820d038a1a6c10949df82f60bac15486830dd201f4064805d032a4604366875b0d1e02dc9468851885210b4968472b8002000c078800905d6179c2ed833306061a0c374805d055e035c91f872b0b52214470845a985d61a0c37483330c8218f40ca83830b51214603e82a90c6621446d6831313bd21460bd80c9018218cc12e8259006a097c207916f085237f2395c05d05520bac34180d7247e1ba403e817b1c1a10bc97246e98552025c0bd80c124c61a6e364878f0e120d1a341c2eb0552025c0bd80c900ba08bc11586831a6206c469e8d3b1a660ddc9508cd710a24b0c69c4683845608bc17586330d06355c9708313169d1a0e115822f05d6083605883131ade08341bb8b56841b367c9508d708013000c000820d1ab600241178dcb1b6a0ddc6714009812e083469f80011ab6000c3c4868301e21a6c6e580090dd248fc6f246e9812e34fc03e8d7502f60174155842f0d9649cc67a82150d9a1d6c347872b016e1ba40678ddd19ca124c9598beb0af6368267ac51d1bb644746ee849314051b2e155805d01ae02dc345878f0d9208542d18bfa8013025c69f807d02f602f4060805d0c6606bc1bb927301ae0a7491f8de5085e45bc12f82591b4200241308ce523f235ca106c0010f121a0c0018097230e34c410686cb012e34c403e817b019235641b48d5701ae4a346ab842f2462469c6aa420d817a08bc6ac92b51aad03c6000809701e2083469f91871a611e260ca819b1ab5083607883590006000405e8789045e338c8c3820c99c702f41648db48f1303c41ac86cb1bbd1bae1e083c900e51ba606480c1223a103c6ed838908c210ac1dd46d98f4e)) (q (ReplayFast.packedGroup 6 0x1a2c3c787270d121e8436a84930d9644746af8d2502aa055c6828ceb246645a412f8d488d97124c9098dee8d1f03c40008097033a46bc09b80c91c1e373225bc0c90b6a4ba46f992ef0d35117e6b2911d02aa055c6fe8d0d19de15ec8b4825f04a10d1e6ed8de1223a124c6ee42eda372124c6d64137812e000495291bd02f6017491f86cb026e353c69c8ce3054e02da09bc2ed026e18cc5dd82ed026e117c0bd8347096e066c3c482b11a3d12de365923f012e000495291bd02f6017470684b7016e0a9c69080ef1a3112de1a382ed0dd10d1e17686cb247e04e41a3819b1a4212da176c45f247e0004952819f03261aa46d08de50d1e347c2308ddd0af6124c6294137826e117c365923f012e000495291bd02f6017468882ed016e35c467f8e0c85db117c078809700024a948de817b0d121e84353814101de0bb468f4d11826e117c365923f012e000495291bd02f6017409e8d11016e34846b8c19b1a9b36841538de49a430004952817b0192030402e8e0d054e34646d68461092634cc6d3869f081e1de41c4872907660f3c6d14d1188be05ec343879f0d6e1ba40d487888dd31a2c3c7869d0d0e1e7c35b80f10002025c0bd805d0c6606748d78d590dd234060d291a525311ba63658001019203140608d2b0926349420786e91a411a3e04b8001254a46f4365817b00ba117c91f8de51b420a9c05b80c9018a030420786e91bb104de22f923f012e000495291bd00ba04ec09b8d01033e064c3548d1f1b42379423082a718a615ec3474d01868e066c91f8e0d00024a9425b8cff854e34646d68a7d88c2315225bc34701e200048d786cb012e4a948de817b00ba02dc345878f0d3a347469984611bad0d1e0a9845f0d9648fc078809700024a948de817b00ba36846f28d5b054e05540ab80b719fe3394344923322d21e846b9825f0cae1b541a3445f8d9648fc078809700024a948de817b018a017419986eb016e1a2434687a10ef21a9c36a875919c6117c0ca84b714fa353409f8d11002203ac077824d19e6097c68091851a2a099466a4d4d80024a941898daa896f18cc5dd83131a3236b423084b694fb025c00092a5237a1b2c0bd805d247e1bac05b8ce3027629f26a4c09700024a948de824d04a2071c6bf8d7d0af64b9a53ec0c5000203c491f8097254a46f4365817b00ba1bac05b8ce308be02f40ca8d1114fa379a688c6331a3249fc6d64d018bce176c8ab8ce7a1f20bf2671c6cb247e000404b80c9018a03044ef840f0dd2350222fc001254a36ac22f809700024a948de86cb02f6017491f86eb016e1a243d086d50d4e03c405e8313027e0044126825f058d117e04b8001254a46f4365817b00ba48fc37580b70d121e8435380f1017a031422f8ce319ce0c4c53e814501d63402673cd5502aa33ea671c45f02a6025c00092a5237a1b2c0bd805d247e1bac05b868d0ef21c2c34487a10daa1a9c07880bd018233d41898ce3028a34440088ce7049a097c0538cec99eb0004654d2a51b55117e67a84c508be35842518139012e000495291bd0d9605ec02e923f0dd602dc345878f0d3a05546a68cf3087e32a222fccf5098a00049528097237a48fc37586cb02f6017405b86890f421b5409d80f10d161e3c34687790e16338c68884a30272054c34e8d3f1a92117c6b08ca9812e000495291bd0d9605ec02e923f0dd602dc345878f0d3a1a1c3cf86b70c564a640d582e7223638346d58ca91adf15cc2bc82e899eb12e467a4d4d82aa34cc6794d49812e000495291bd02f634cc69fcd1919aa34548b48227838e089a699c05d021d34460ab8d551aa2071c132824c99eb025c199819c99cf0004952923f0dd61b2c0788097237a05ec05e80c500aa337c53e8ce699c7000495286eb02f602f406281cf043e0b9c8ef834299af02f41634a7d80ba02dc34687790e161a2c3c787270d121e8436a83cf07160ed42888221044a070c173824d25b60d0a4efc001254a025c428c6d12496353a203c57b080d1c8e04b8001254a34e40bd805d0e451cae00092a51aaa025c69c817b00ba190466f817502ae1c746d687239a324a64158833503491c7624989988dd70a9497646e98d161e3c3938389006a01741e791c107691b36173821e8d9748fc2168e0c8d531e246f081931ac912d68d78dd685db46bc68e40f18002025c0bd80c900ba03c469d82ed1b6a066c0058d1b1b8616e48d88e0f01de14446e28db907aa10ac230810f22220ee2176c0f101920bb48e8925c85db000495280f11b3a025c69d8313019218cc1768db9223a36ec7078dc9096315ec5e44463854a0c4c0098015028a0ffc12942ed812e000495291bd01e23674152817b00ba02dc34687790e161a2c3c7869d012e03c469d8001254a3674189817b01920314060805d0c8218fc1768d5708c6370c68d80ef021a0ac4173815302aa055c67e8ce122be0a448b44463a54a367415283130c662eec1a4849305ce36ec207845d806a087a176c633032a346c93f8dc281e303242da80f0841708ec1ea805d23cd06c61898b98801310a400440f180024a94005820d0416025c8de817b0192030402e80f10362353c6b392bd032a34bc70880ef22ce02dc344868b0f421e3c3538727028a124c700911d081e37dc1c4846107660f3c6f641b180ba025c000820b00164a9410680f1237a) (q (ReplayFast.packedGroup 6 0x35c6ef8dbf06de358225bc13725d201f40c483bf09223834153805d016e1a2c3c786c901e244746f882a7000201743198d931bbe072428e835705ce086a248c1370bb603c488e85e30a760efc319831309223832201c0df08410efe09b80010c66100c1df92a505da36841ab835300160b9c1ac836f1a3235540778461251604ec5da43bf896e04dc70680f1011218cc12e8035081a09642ed911d0bc614ec1df44b7880603c488e813725d2062403e805d1b6236046d082ab0aea197434e80010c660d5c173881d1a310efe31f86330842029425b83be880715d465484028aeb035c0678dab1b7e4acc6764403826e0ccc05885db01e244742f1853b01124ba40c4807d0c6638346d5825904ba00d42068403096f04ec248cbc90b462f1a208c03b0131100e208825f00ba02dc343879f0cfa176c2f1853b013633b405283bf935e168c4d6433b817e0b22001c05d0c66021c8da825d1b1a009c01a81c303a20aac6bc80b7045600fc34381af0f3e14440019204862348a436b420b81ae10941054137826e381a129c3691bad089e28885b0833b035c0678ce0832708bc0d7414584c6169a09bc09701e3124c6fc4097886a16d2004c633010e097401a8435081d000604b8d47000218cc5dd8009032615e467a40018002484c6fc80090926065470340119c2211846974001801206540c98001254a36ac6938ddf0626381c319927e8013194c0008097019204dc0048d43223a383c4ef4009826e025c00092a5237a05ec064805d001200440c9819504a612dc05b86890d1a1e843bc86a70daa1cc43ac81451c1e051488e819d092234bc0788de4833b18ac6508da1237234646d68db1062231ea0a2cd231b4a376c078c0ef06260512008c009026e025c00092a5237a05ec064805d0c6606740cd8253247e004419d911d01e20efc35387a10d12089c05b43bf8282050c07783131a3d03c60648001026e066c1298097254a46f40bd805d080615d405b4011a47e06740cd8009026e18cc0a983bf002203c488e8227868e4962078d2130b5500460a983bf247e03240008137033a066c129800901e2025c95291bd02f602f402e80b70d121e8435386d50e620044113911d0923124407781450af30c4c6ef44919a3e34942318406844f376c1898226877f48fc0648001026e06740cd8253254a100c365419d80024a940ce923f019204dc1298e0d054e03c48d78d9e833b48fc00080f1026e12dc04b819d235e38342bc8491223a025c00092a5237a05ec02e80b70d121e8439886870f3e19c400483bf080e373a1dfc0c9018a01741c48007077e0f240384579826e3732248c001254a367a22fc633068f0c4c5dd40119ace37948b5831304be0514008824c83531a4405b4009826e025c00092a5237a05ec06480c5018201740048193032a0d1c12982ed096e0c4c05b86890d1a1e843bc86a70e1648fc0d4911d04a20ac422f80ef027d117e189862b094611746fe8ca7092243f46b7834888bb0c4c31984b0856334ac2498d2484a33844249916483534a9417683131be6124c6f78349081e0b9c22e4009826e00040bd80c908be066c1288253035215e419d911d1c1e49641898573056200222b9cd2f0852349219dc19b026e025c00092a5237a05ec6ae833b0ae515e69528da51c1e100a129c253054a0a9c6ed8e0f1bc9094e9528da11b4a383c37541a984a2117c0cd8137012e000495291bd02f6032402e80b70d121e8435386d50ae644747078575035204fc00880ef04a646fc69741a988be09442ba86870f3e1adc0cd817b062606a46ad45758d161e3c34e86870f3e1adc0cd8001254a36843918d548ae7348c6d28ddb01de4a72128c251247e15cc004c0091acd15ce00092a5026e100c05a81390276054c0788097237a0324062805d02aa055c7068429242634146758def246645a46bc825f007e071c12686d70f1e196c33a801700e20e241e483be880746e42148db084a3117c0cd8001254a1a3c12886eb1a99094622f819b0d1e04ec0a9813701e2025c00092a5237a05ec05e80c100ba02dc34386890d161e7c3d0878f0d6e1a9c36a87310d3a1b2c113911d0ae6359c3c48d5f08c615ec20182510822024c12f80ad19b115ce09c84a30276054c0cd813701e2025c00092a5237a05ec02e862b02aa055c3748d33253210fc17384b9098a06ac2ba857d0ae615e42bd8ddd194e0ba22bed11b1bbd15d6173862b195637948b2911b0afa15d417446e999e633549198d3e844f054c6ae815502ae340c674923322d2089c6bb46cb812e000495291bd02f6017405b868b0f1e1a74343879f0d6e04dc07880c51b4236948dc8d551a321cac91992991ad60b9c8aa8239044a14b46d7468f82a604dc078809700024a948de817b019216e47078d5d1a4636946ed8157054a33a49198d2d22aa35da22fc137012e000495291bd02f6017431982ed096e06743478e0d054e02dc343868b0f3e1e3c35b869d08be1b2c6958d011ac91b2e22f8001254a04dc17680970d1e383415384b7237a05ec24986cb223a357c8b68d248d9704dc04b8001254a46f40bd8d5d22da348a22fc09700024a948de8137096e05ec02e82ed0d1e383415380b70d121e8436a815302761b2c22f8df28d9704ec0a9809700024a948de80f1026e12dc0bd805d05da1a3c70682a7016e) (ReplayFast.packedGroup 6 0x2dc345878f0d3a0ffc6508d470e3a05444ef8d269943000c000805d0c66350c0a88d230062039c63bc6cd0219277e073865887ff169c03f82a508760d1c211805d016e1a243d08657087210d406183ff13be37e21ffc07f00061b44000805d0c66350c6c58def02a207241ff80e701e6005c01e8d028b4f32a42d34bc781be03940bc481da32e19c22d3c5b50b4e030c21a843b087220742588785068e0aa44ef45a7819e169a4efc0810846017405b868b0f1e1c9c4ef871c8963000c00086331a8612c46d2481d800600043198d35096236023c2c003000218cc6a28da7096347540a843478316063c69540038006035c6df83470006035425847319b0e38342f185db0a76376c28e8c768dd31e1438d871906c50d1e00180cf01ae36fc6ef83470b4d1a4624284d68d1f0d6c5ca403b80722fb2001c03b000638342168429080f37c488e8df8807748f4001c00300761a4439884070d1e28e2333d11d0a75101e39880010c660d5c34886e905360b9c03e85b51a4e101c38e80ef030a199a398cddf0dd20d1e319803b068d1ba66548d930d2200ec1178a388dcf021c05b86870f3e1b9c3198109035e0b9c0e1803904b6097c1604691800636fa347c22f244d134e6e184611a35100e2698e0c84a746ec1518d828007000400184230b6a383421484031bf1000e00181870d1e1a42001c003254a01f4000805d0c66094c374835705ce20742da8e0d0e6236aa40ec07d00ba36ac3918731854e02dc345878f0d3a017494c8d268e473834203c4391be1094e00192a50076000437484070b6a349c53e84c304a5101e3748003000218cc1ab82e7254a00ec03e805d0e4638346938a7d04a610cc6d58df9054e02dc20387310d111c8e03e871d1b56349c34d80ef08c2314c124921e8e3b10ec70346e99bbe00ec31983471952000a203c38f080d094e1298dac8d3718cc5dd465988c2043a258c0010c660d4c1b4836f1ab1000e00080030c661962084d1c3016d000e6ef803b0002000c21184c3247a4ba4708842d08521a6c40e4003800604dc01d85e30bb610dc21d813909621c8c6c940039b26061c03e805d178e16d405880b7007618cc0848e0d068e44741d4818700fa381c374800323711ba6034803b0002235406581350c82037c07285a71ac205d40ab871c821300ec2f185db0a7620743748108978f061c01d807d00ba18cc5e380b1016e1a1c3cf86711b262eec1898dab254233e46bd4109807618cc1a38108978f061c03e805d086a10e46fc8e071b2637c415480b70d161e3c39389df844e476c69347318f421cc2205c089081520762f185db1bee14ec8fd8c788f13017405b86870f3e19c40398005035d1d662d18c788e5736049598cdc8e4714ec374c51d18f11b2e67292b31b411afe2da8e0c81e302dc8e2810e807703c4000803b09851a4609a920a8d1f0dbc6ef465d8112103a01dc0f1096200ec078843b1c1a10dc2f185db1bbe19746df800b1b2614ec28e8675845e293232ec0010c6600ec6ef865986a60da46ea44d385420aac6c1403b81e2000401d84d28afb15ec5a644d3895647f2258c4371be100ee078803b01aa033c676808301ae36fc2d38313019a000403585e30bb618cc1d484b1097e194c2da8e0d0a7635846c984d30a3a15f41f48ba08ca7019c06544b181e210cc25844b59bf238342bd84b48b4f33b49598daa896300ec06780d701e218cc09c8df91b7e33b49598dab062612c225ac3a90bc6176c31984b51b2515f61e983cf1bd100ee0788001233200ea201c089081e00a4205863f0806032a2bcc35b172d15d62618437087637da01dc03b0af211746fc44b7817e0b1a1a2c4c3027310ec706403b81e200ec0009198807703c400084b70aea32a401d41378002130a01dc579055a061c07880011b5600ec09b8139226237ba09cc0f1030e01f41a28495091e04e21a2c0012262362a09cc2ad00ba02dc04380010c66096412e825f03860744898868b0f1e1b24343879f0d7e0ab402e862b194a36e46bb822f007e07e40fb82150426163c1668344826f0ab40c3807d00ba02dc09b8d83010e1a1c3cf867100ba18cc12e81d11ad200fc11a8d8900e504de043805d0c66147412e8dbf0386064a01dc08700fa017405b80f1000218cc95092b304b2097412f81c3007644c46f786890f42195c343879f0cfa01f402e8d7719d200fc09c403b80fa017405b86890f42195c343879f0cfa00ec01f857d1b1a33741c781368afb017428e822b035d00ee34487a10cae1a1c3cf867d00fa01746bc8cdb071e00ec09bc137012915e607884b71c1915d689885aa82131a1c3cf86711b62021c8da8d9b19f2042228dc2eb0cb1146614f82a91b0512de00083bf8876130a129ce11077e0a9c216807d00ba0724129851d096e06ba078c0f11c0d12de1178dc2896b14ec248c51d17890efe6cb84b50015094e000863304a60d4a1a2c51b0a3243aa09cc411012a0fdc09bc139002d03c61df813701e212441a284b70016377a25bc137077e03c424883451bbe46bc6ea4345831201f4189834501aa358488e806b0c6627fc0368ba307d204946ea4345854a090c974805d016e1a343bc870b096e0d143198dbf057627fa25bd2e900ba02dc34687790e160d241a282e706b2019c320863f0592037c8ab82970589124624884b701aa))))) (q (q (q (ReplayFast.packedGroup 6 0x42421184290d7d042611780031a8a0204002800100ba18cc05b92310d1634e43c786c924020d5a006c005000246aa002cddf07fe0004002800d254a0834084911d1be20224000805d0c66338c0a8819d0066039c2078423086604dc12280b6826f0174345878f0d3a349c32c8e06801b0014000800d021346641a3400d87fe1464002911d07e600348e78d8b01ae08bc678400d87fe001404480010bce176c319800d02a20c0c019840f0866349c6c98e0705d611845bb400d8a3200441f9800300ba353c69d8d3523fe10b406b822f1a820f3c3c48655001a0852008d11d0006000402e843500121974019914b1a8234ec6a18d351a7201041e780d7045e01cc338879f0d8a16ba002c0030da2082c00292a5194e082c00292a5080e18cc042800102a2039c01883ff033a1bac02e80111a4a369c03f8109016e108c97484c31bf90426033803980ba1a2c3c7869d18ed00461058005254a101c31980850002054407980e7006600c41ff819d00061b440c986eb002201740408039016e108c213842922e100e600186d1254a019c02e868b0f1e1a7401c857b0d9a48ba01cc6870f3e19c4033805d1a1e37dc01e806f00e208ec1e48e130a5a0f0a002c011000200140c583472262348a002c3ff041600440588109033a001467691ce800b082c05883ff00220424042819d0c6600040a8803101ce32ac2f385db060604dc00284291c19001692b825f010218cc042800102a2039c8c58153033a017405b86870d161e7c3c7867d0ce21a746548139000a4b6404a8cdd00de09fc92340058102017405b868b0f1e1b24343879f0cfa097c00186d1045e45bc2d18039035e08641fd8005038a0bac04c8d1504fe335209cc05d1a3632846c14137978e04dc4284109800600046a78d3b1a8a350c69a80810852042489883468213035c02e80b70d0e1e7c338822f01ae000c02e806f00823502008c20b07fe000c3688109254a101c0ce8ca70dd600440008139098512c61ad81a48023101c31980850002054407383a90b56000c368805d0962020405b868b0f1e1a7426986750af60044087467580ba19646d644d3994a34ba258c05d1b4e34946fe807f08c203c20c9cdbb1b3a15ec6e4410982120d1c09c8cda82130ffc10580b10cea18cc042800102a2039c018819d1956130c10580b107fe19d4042819d0c6600040a8803101ce32ac1d485ab00ba134c05b868b0f1e1a74674820b07fe02c433a84d30c660214000815101ce179c2ed8303033a0ea42d581930962495c12f810889a7176c1d485e30a7602047008d251bfa481423088b8821308bc1d485db0bc614ec02e89df22de14748f68335021112c66dd92731a36134c040921e832719d4042819d0c6600040a8803101ce32ac1d485ab00ba1e1425888511b7601fc0e49205032532ae319825d195519d61d485db0bc614ec0018d4f1a6a147400186751a7533c628d8d2299db3634692822f0a35336e00084c3068d067600080d501ae474c0ce4785871e109404085190c660214000815101ce017405b86870d121a2c3cf87a10f1e19c432b869d0d921e1466d8ce99a2e486c0874cdb8c660214000815101e6039c02e81c9002e00f467e8cf3045e0bac8b947858c660214000815101e6367467d92071b01082e2da83ff0002017431980c3018e108c21d84390b4e0d1c67181510062039c079825d041a082c6dc8def1a46340c04080b70d0e1a2c3cf878f0ce21a74903810d0d9a362a105c3ff0c66030c0008ce302a200c412e820d08760d1c063878504421444294820a841b43441068d9c8417382c6d58df91b7e01fc10547858c66030c00083ff19c60544018825d01e6039c21d83470b4e108c02e85190f0a01fc05b86870f3e19c42d38d931a16481c6df43ff87fe377a5e3c633010a00040a880e700061b4402e8081085215ec6c08d1905d6043434f87790d1a02dc06a80cf1aaa05ac66f4851868e18cc042800102a2039c02e8db11c2232a403f92e90d3e1de43468851016d0ffe1ff80010e46338a4efc633010a00040a880e7068e34bc0088d9b05d6487c428c0d5019e2f1a391c6410c66277a203c00310a10ffe1ff80030da204e41a38cdb254a1bac67487231b5615ec2034ce9818e4a946718633018600040a8803101ce04e4211821f05ce169c7038d271b56118403f921e99cb34649458d5499c7000c6a34cdb800604e41a380c307fe000431980b119b6351c0a8803101ce097490985a7195504e606180030da2000431981390866351c6fc81510af600c412e8daa99b7176c1ff85e3075214ec7068d931c0e1474693846118c112c62ed85e3075214ec53e84b09957108c00186d100ba1e1403f80b70d161e3c34e8ca90af636346508d24995301746978ca11b351e1621180c300ba1e146c08d1901020bac05b91c5245d329e0c58d2f1a4a32962bd8d1899430bac0864bc79ace05ac6784a7d9b6214746c044b19b0234641758b8e87ff377c2da83ff09621c7453e8d268963000c21d83470872108c06380c30b4e000402e86330962350c03f82a502a202dc69180e70d161e3c34e810d19420bac6c543ff87fe377a4efc0852316054401280f3178e032a1ffc5a707fe16d22d3c003000203540678d6119da05ac6a343ff800610ec1a384390846031c06185a7054a01fc000805d0c66) (ReplayFast.packedGroup 6 0x4846e743bf9b4e0c4c6dd86410c7a0e0c6af835b0c662e620a1c001197e050c6e143a98d1a02da176c0610c7a190400683830a32061c03e86331b560c4c1768251092635941ad80d9172e0ff405b868d0ef21c2c1ff913284a318f432083830bce176c12842ed8bce176c6e182b189260946181803a828b190431f8633052a05d4128831305620bb42498d65028a33ba176c633172a2a041ad826319b10ac63198d5719c2370c0ab849312b909466ce8cdf1aaa36b40ab835b092625aa126c0010c6632f465f8cb5097a0c4c34740b1800a02c412681211b0909360588d81062600346c186410c7a18cc1c18d5306b62e5424983bf1b2d02c6006800501620efc0cece070287124c09086410bce176c31e82fb06fe00ea058c00d000a146405883bf01b601840c3807d1b560c4c0e481370d121e8435386d5049a097c8f78153028604fc07782b0826f36fc6b08e0701b24b3a058c63d0c8200341c1863f083a05d41df86410c7e0a5431e863309ba36ac1898e07092625745d38bb7172a2a0404981a319b100366a3800d1bbd00e60908dca801b37e4319800d018202c412e80350bb6117c01c80c9018a178c2f280050b5e14cc1e083e1089902c600681370bce176c181845f0162067420341378bce176c181845f00720ea400680c10c6604dc959825d0bc6176c00285af0a660bb209bc1370626100c12841379b023464175813684a318cc5a68b450af60942248c3810591117e91f800c881f049c93a4407832a02f406280010c7a32f40278253897201dc103c48509bd02c631f841d1b560c4c2488633169a2d141fd8b42807301f4006817b019247842da85ab016200e46ee8d871c1a376c6ba838f0a3a347c07782070af6368436592a11ae6011400b86570f421a2439280b723b6034435442078bb6361c06485b51c1a376c28e80011986178c29d86410c661cc45e28493027637844d58dcb032a046c0b940399bf2003406485b50bb6178c29d85e70606081c04592b31c1a00e4129845d0e55094e17582530626346201cc63300720d1e189857c840f176c2f1853b1c1a364c31f841d040e103c203400d9bbe0d1c319800d010e0974013801f2566179c2ed845f000a038c06583030aea37e4176c63f083a349c70682ed080e19562d18b908b5f038c013801f0b4f0f8c03b457581c60ef403b445f868e00342f385db060637e431f92b3083a176c2f1853b1c1a117c248c2071b25117e203840f1b25101e2038b7c881f14746f84407971a0fec5b543479a8e377c6fc92490bb6179c1818d271c0e124c5c082ed85d6364a09cd1f1013100360068d4702720bb46ef85e70bb60c0c3198313068e363469282eb169d0d1e18983a90bce176c1818633068e101c2078bb909a615ec1758d9a881f0ea41a384c307fd101e21b840388be0ffe24982b105d6365a1a3c3130c662d145a684930af615d470842ed827200346a3800105da330c6ee8e0d0af61cc42498de11b96049c090928685db176c00685e30a7604e46a385e7060618cc18982ed1b1a3494700920505d62d2a176c139001a351c2f385db06060672129c63305d6348c69784d3092106761898633033a2ee45a2857b040e366a0cec313033a081c22e8d9a840f0bac693419d8c7e18cc5a683fb08322d0a09cc00d1a8e179c2ed83031b42360468c82eb00720ea4898813785da2e0201cc5e30bb6369429d8a7d171d00366a380391bbe00342da40398bce176c18180010c7e32f46d08da71b02346403280e305d600e421c80cb0106219442d841d07f6215201ccd19249236946d6846109262dc2008c57b1c1900366fc871d00170c4c249869a800b000466640038926375a000c005033a001400086330006022467181510066103c219835306ae461c1ac82e70021000e000863319c602140a8803104ba18cc67180850002054400e8031001a001400186d1007238340c9800b02d6467c54481ff241104263bc86988017002c00186d1246e15ec91c4039800a0004319835306ae461c1ac82e7077e0046319808500020544073918b02a6002c008928b031a3592008cd13030634aa005c0050212169c0088039012e002a01cc0050212169c00880010c660d5c173835306b24a94044836f026e462c0a880390e46054c073843519ca0a9c7064137800200142d381390023042404480010c66003400881510066103c2118435080604da008c109001a4474002800300ba178c2ed8d351a8634ec117829d0022383429d842d0a3a081c3fd923082130014084819d800218cc1ab82f506a6190431e8ce32316067410cc1b5070d06763198ce3000200141ab806b06de490201cc633010a00040a880e70062462c0a9800506ae0b9c1a98359254a019c02e836f0e46339405f842300fe464405b80391a2504e6319835705ea000c69e4109800a179c2ed810902720674105d27723524b1a09cc0d701aa001400187771a61042600280010bce176c319810906a60d5c1ac82e7027202148c58151230e0bfc0a9803101ce0da412e825319c904e6319800500020d4c0018d35053a498469d41098212000c36881390b4a383209cd23d0213042409bc633010a00040a880e70062462c0a9800500ba0d4c1ab918704ba0d641738ce500fe02dc343868b0f3e1e3c35b869d034a04346894109801a000c69d8d451a6a)) (q (ReplayFast.packedGroup 6 0x4a1c6b242b180ce108c06542518016462c0a9800d254a08340a6818b00be020412880d906b6463a128c00d1b7d0536040800d254a083431e86410706002c6898d1b06b6053412884250ae6064c691414da54a018c4428d230326134a05bc081000232fc9088cb1196a017c0c5835b029a32bc07482b10332333c21380b70d0e1a2c3cf878f0d6e1a740d5810d021e0b9c256803a85630004658805f0102462c0a981a50d7a1de434680b70846109c2618cce829b000465e8cbf0c8218fc9278cad052a098c54a4039800200e48b08cc2807300042f28039246a332201cc00b001a179c2ed83030c7a19041c1803b026a051c1fe814d0236049c01c8519010209440c582e90d161e3c34e82ed03320d1c0a982b101d2342a1a3c18b00720214319814f2456039c175810f1b2a11646cb42ed80720214319918b02a2054c07382b085d3020405b8dbf01b23582158c18b0d0e1a2c3cf878f0d6e1a7408682eb1b06354c90e84b084a3344c68d818101b20d6c05b86870f3e1adc0d581a51a5213240a98d2b0332462a0a6c03b026a051c1fe80810a3200e404280010c6632ec65f9211196232d4175818b06b602dc343868b0f3e1e3c35b869d002232bc0799225029d0046074810c801b0034033800b010a179c2ed8633002206440a8803119ce087a008c00d254a019c00586410bce176c31e863f00220e0417e814d22ae4a4a008c00b001a019c128821f0062452c0cc8135028e001409380c90c7a13740088d5f1a4a37ec6fe82598992116462d4011a54a16d40084251800a038c18282c8826f18cc12e400d801604dc2f385db060600040068191231605ac09a814704a206d40a28135028e18fc20e8df9033b067401d4145828a3472129c001198109461bb81210076000431f8cbb199232c417583fb083a2dba0d8c1b10075089e07182c880a3014404286410c663272008c0111b5506c61fd8d1d028a2dba09bc00501c6190431e8137092106761fd8b6e828b0bac6c24137a2c20012091c1ed21d100e602f80611a2d002e0058d46801b00e4661400b801600142f28123022e113a005cddf0c7a190412c8383001a4a94319800b1b76357c6d3835b0361002e00682590c7a19041c18227254a04dc6d58313028a002c0ce824d817a02fc261419da54a18f432083830016019c129400b9b56002c1898dc31aca0d6c12841458c7e18cc028804f23d6334c20f895d12c20fec4ad4137801a064c12c863d0c820e0c1138187254a08348de85b5017e10ec0a28dab033a013c09b86890d161e843c786a70daa1c9c23185b1032606740338511049a0f2403b424d85620ed46f84227a54a000465f824d2492089a12cc2e90002330c1a3825885d309641748001068e3322174c2e904b20034176834781c6190431e82c9081e0e02176d2a50002334422e8cbc85d3492412c42b1884a37c212ccddf1bf200349528e07001636aa0cec0631be1064e21c8e0e801b351c0068dde828701940298076801b375400680b182420012006c00d0c82179c2ed863d070602c46c68dbb1abe0d6c18183bf1a4902c60a180c10c7a190400683830162179c2ed8633033a12ac181819304b20ac413f82e91aa6355c6898d5105d608a44f942e984be179c2ed83030076123c24a8519030e01f431582ed06b6036493283fd068e15dc2b883e1193e345c1748b5687c301848b7822916ae0bac68a43479b3635fc030822922dd0bb62f385db060600ec24a86331b06328c9398b57223643bc5a7803b0276255c0528b6e8327179c2ed83030c7a19041c185190c66064c1768d531aaa359c68982eb068d0bb601d818700fa0d6c06c926507fa134c02f80b70d1a1de438582ed0af636041dfc2eb16ad0bb60c38d9b1b620bac89941938c66064c953919a84a318cc5ca8b97092615ec70841438c7a19040068383016214640c3807d028636346dd8d5f00c20d6c06c83bf07c237f412884c308460bb2128cd5f0c8233ac0ba825087c3357c0c3807d0c664ba405b8bed17321a1c09d879f068b1adc0d24143801a050c6df819d0562358428c8d9301b20d6c0c3807d068a10a4176c061010e18cc12c825f04fe45bc1148d7a833b003431e86410706067470342b1810e190431f8633233a09620cec5e70bb60ac20a1c63d0c8200341c180b102860674113806505da020c06d80cb086e36ac18983e085db0034058863d0c820e0c0a1817505da06742618313086e0f8625a8df085db355466f835b04a3055c4b94227800218cc6688cbd196a15ec1898578833b003412841438c66064c9538bc881630004176923f01620f8466440b18c7e190400680b1010e18cc12c825d03a20a6417680dd004e14640c3807d247a032c21d843923c2050c0ce8633010e09740e88001197612f48db922d044e1b9a176c0b10c66021c12e81d104b2097c0068519030e01f41768d8d1b7635e46af806104520d6c06c923d22dd0bb600680b1247e18fc32080870c66096412e81d10532070c013825f0a32061c03e8001247a0ffc21d80cb01b60bb465f43ff8a32061c03e8dbf05da036c065843923c2364c03e81870a3204dc345878f0d9218f432083830bce176c181803b09260ffc6be822904250bb60008cbb196a4844916806106b645ba058d23f016109461768d9709260942058c00d000202c466483bf07c3) (q (ReplayFast.packedGroup 6 0x6240c38f648e330a841568ee6822b017c230869d22220452008c04300be034438c801103de19f238cc15b01290a7e14f835b0685011e0698413008e04e2387c041079e0ed440e80708e1b167c20f470b817e16d2384c18b05d604321f2c05307ca01da1cac395072617ba383c51107851be60e28cf922fa084a375c3730c911b8e1a9835506561b8a373c49f092104fe1898187027d1b961aa86e385aa446235cd2030d711b7e21b81368dab10dc889400d801a0502369c2cf06291b4616f86f10e260d72366c1d504090a36173835485170a3414586488d9748643d146c98c3e14442b646c5a24607fa360c68d23d1066e0cd84ba8d7f042422e46bd804e07fa35ac1b1052700f412c428f8526191c14746b38b1e1262280d10d0a010ac603f8261038e0ac2346c68d01f91aa625a868b06bd1a9e17786fb0ddd0c06258865f09950be617c85e106010ac614d82b0827301ec09c41af80c206ba352c5fd24991a7e03f92968d3b109c8ed401182fe00422d3c0690b4d1a6e0bf8d328cff05fc33f441180f610420edc63103b512f600084bc80e70174039406f80ba01ba038c05d00e101d602e80748b0718b42c145818c5a16022bfc62d0afd126e317849a892f18bc24b45018be6140209fc07d027d084e0308212813301ec04c424f80fe093a0a0c07d02810ede03183b6876b018c1da409580f602521d9c06307650eee03183ba8773018c1dc421780c2085a10dc061043508560308214822b017c08a410f80be043a088c05f0221044e02f8112821b017c08644018102100204dc07b01350b8e2fa82e285c317d417042e58bea0b9216fc5f505bd18462f88610862b18c418a449d8c5e127218cc63106310c5e31883168c2b17c430a45038be6140a27ec5f309f913fe2f984fe8d331e5c3a646978f2e1d9a24cc7a709311a563d387388d1f1e9c36f443b8f1e10ea346c78f0d2d16a63cf85a88d171c6c38c46898e361c1a343c71b0df119d638d86e48ccb1c6c35a465f8ec61d8232dc7630ea919663b187428caf1d8c39e463b8ec61aca2f3c7830ee917663c1876c8b5f1e0c39d45ab8f061cba2bec7830ed1117e3d8845e8af31ec43b745778f621daa2bac70f0e9515ce3878720888b1de422245718ef21d1a207c7a1081d14663d0871e89a71e8436044b58f5e18ea258c7ad0c7512663d2863a892b1eac31d44918f5218ea231c78d0bb1117e3c385d8888b1cfc22240178cca005a22ec65f002d10ee32d8016881f195c00b440d8bea496a203c62f0931100e302914683bb021c0ee40af810602ba055c0830155087e033821e87ff0224206422380ce088a110c06704410896033822484bb021c12e4257810e095a12dc08704b50c7e319831e878301a41e040a9810602a2053c083014d02b604180ac80ef019403b43258c660c92190c63306410c76319831c87fb0214869414b810a052a0a4c0850291053e042814e878701a41e143c580d20f12001c3f300050f861c89108878f014c87d43bf8002333a1cdc00119910e160008cc686fb000465f436f800232ea1a3c00119690bb60008cb085d3000465742b18da6093a12cc6730f421a5407e425189de0e6a106c6f504171e0c37141b181ae481a0cec37b0c92166c101417b8b3e0a420b5c16b02ae0554756416b9d9a05647834151853e03641ad82c0829b0cb486e41458b3e106209bc069078d02de3ad870c80771b243c7870880730e14322837c8007002c2f385db0416002c1b7864100064acc0ba8039016e351a01cc00b007645748b1863306ae0324001917b0b6a030409b801f01020dbc0bd819b25424acc12f8039029a38340a287588073000401c8cb0828b002c319803b06ae066c93c8144829b178c2ed85330b4e14ea001c14d1a8e002c01d927918f6002c31983570336000a0a6c03b001649e431983570192367c2bd86be8077179c2ed803b05fd05160018d3c816f31ec87e813b135d014638787368077002c319836925120d4a01cc001196632d425e8cb7195a03bc022815701a202540a0867d001b1e7c352400b8072373c00580391b95002e0058039007606442f385db05fa0034319808502a20094128400d801604d42f385db00720bf40a3863d001a19041bf803b032205ac31f8145083e067201dc00b001a00e409a85e70bb60bf40a3863d0c820dfc05b8dcb036200ec952820c8077002c006803904a602dc0288065026a179c2ed82fd028e18f4320837f010a18fc319803b07fa06c495282b12296053c05e8199043e073c14880ab02f204740a682591ab10ac603282518062087a05bc63f083102c603d80d304d2011404a40398162377c31e8641001a0e0c0058001007233246dd8d5f1a4a046c06c835b024e37ec05b81991bfa136c22c84c917c102de6fd8d251a0a03a402f8d5f2472462c0a981a50d761e3c34e810f08b24a1c6fe4039801a00e4952820d0c7a19041c1800b016e046c093814d00be062c128819905d2096467b8d631aca03a422c834684b318f426d818b04b203641ad82b085d3109c97742b180be020404286330562053c0a9918e84b3370412c8dc28563017c033803101ce087c17382e902190946005800d0c7a19041c192a5041a02dc0a6818b00be0214319918b02a205e407380db056209441768347821e0ba634f87790d1a0ba2176cd6308b2) (ReplayFast.packedGroup 6 0x44ac17088108ecf21ac40b802d055e213c3b38cbb0e361fd23b3c5fd0c6217c443a85850b3e1de43e18cdd09321fe43c987668f8712a425188a08ef317f43e987c30a961de243ac32d0106006c043802d040a0a5a427c81706f20cb441bc59d0c9120ce2c38cdc8e07329c5be83130e05205e19687e98106021c14a828f0b3a328a1bbc57d0de905ae1858909109e17f40b5879319b21faa0b5c19d102e1fa41858909109e327c3e5832d0bfa020c043802d010a1d9410f87eb0ab233643cc926b0cda05ac0f08833052a0abc1b48377047a2df438182eb198605540ac8eb2906716142ce8879171a21da0b5cc9f0f960cb40448083010e0a3c14b82af06d20ddc2c28ca70e0621e40b585590af616fa3f4c30b1212213c0ce8817193e1f2c19685fd19be21cc31784a30fd620cc43a864f0fd21922419c0f7106e1e4c3788833195b0b341704c9f90e232ec43a81e10fea03dc41982cd05c61a1c3ce88368feb0cb4041808502ed06761858909033a1fd44274c7781060214452c10302ed21c61978083010a335241bd0cf08da21c23fac7eb0bfa20cc0f282cd19c60b7a3f4c58519b90fde31885f1178e20c442e8cc724d21a1c25a849f10b50fd61fa83f70e691c0e0418085195a2df21bdc703062d098e2fe85f910c106761858909197a18c412f8cdf0fea0ddc1b5812104c60dec1238ce7033a32fa1bdc02d043e021c0428f371f063e547cc8e3505d60dea131ccbd037a098a1bdc22f0fd1067643287d70bfa0dd41bd86490b0a006c016819d114a20042548cdc84c70dd41bd836b06ee00b410f826318ee327c41b4c778c6217c43f4885d178e20c425381e5107f1e2c206483784be006c01681ff0106021c667883f0c92166c41b80931dae3ad41758ede8feb0c2c4848cbd19a232dc318825f18ee336c09d88c90fea216c2538cea99b71f243e185fd0ab20adc3bcccd90ef21e6264fc247193d32de12f801b005a32dc66d8ce703fe32fa65bc25f0172020c04380851d7a32dc7be8269058e3e52673c083010a09941308ebe84c7097c00d802d03fe087c04180870f921f0c3e381e5197e333c1898ed304c63f92668c30b121232f466887c90f861f1c2fe81e5081a338e343879d19b133466718373061624246768ce704be006c01681ff06e60d9410f811b10b61fd4668883a99db097c00d802d03fe128c09d8ced197d20fe41f81e503e61fe241fc7e503d220fa676c63104be31dc676883119d61f92676c25f18ee0b3c0f28801048e1b2a41bc7ef03ca20da675c5fd19bb17c466e47038e061e5466c4ce989ca13fa673cca719cb091c4804ce38c9e097c670c0c101720b1c1ab8382994f021c6538ce102ae05647814ce1994e020c0438ea902aa3b1a66fc0c101120d5c0054cdd91f6336266dc25f173133662ac8610993f327c3eb4cd5837205d2669c1b502e3040c0b84cd1810e079465f8ccf06263f64726822f1fc9333e7f08f4505d63f4a666c54f09fd33261fd8496998f020c04280f702ed330e77a8ea702ae3bda660c083010a05d265fc083010e021475c8f7d04c63dfa65ec32f010602140da817499770cbc0418087010a0a3c1bb8174996f006c01681fe996b3dec1758f3299670bac710822b1e6532b665682eb1dea3cc40ad8eb09963153c4024caf8bea2112656c083010a3dc477e815b1d7532ae32689088d9718c40438085063234dc3654ca9892a15f427e4ca78106021c0428ebd1ee6056c77f4b8d89ca2e32652c0b90591328e00d802d04091d1e3a385809943161c2c888a4993f04ec4654c9d8c62126263bc5870b2620a25c6c54b09fd0c56318831496fb020c0428b8d16fa3c140ac8ec8971b2e347ba4be18b2212c25cac68717292f1e2c68864978b06d41c04b9981720b1a5cbc66d09292e563ce8610971b3c040ad8ec296fb05540ab8eaa96e3075c1104b6b8b92174c23243158b1a091c3d1921906292d5e0e7822081e303bc0784b4f8102109c2d44b4b89923a72544c0d71fd92a060cb831b029129f61bb82c4832b03940ca80ca84b7074412d479f8b1e1e7a4efd0e70c2126ae15c90f48e5f1cbc2c049618b7e19ee33687988aeb15d433d48b98cbe12c242ac04b01f903c602f80f086230c4491d485184c620760e4923a8ff7071c132923a8f6313cc3d7c6090bdd02be286859b0b3a02ba00fc0bf0442007c03b47ad82fe472408947aba2561c523d4c34b05aa0c723d3c0a502f11e963d089db0a9e2ce23d0c5590a96275a3cfc4e309fd1e5e32686488f1f03cc0a4478d8b1e1e8a3c4c44d0f0f17a428347858bea12523c1c4950ef319b42e247778c4217742844775859a1a1c16f476f893e1332398c5890e611db62c884908ed712542f385828ed31c0c89592688ecf152c308475d8eba132a3b1c79b0c251d863c986128eb7164420b475989e213bc01b47558b5a0d7a3a9c103089d09be15c826e8e9b0ca4324474b88ee11323a3c5e709291d0e25a85c70c251cfe3d182cf24320c6239ec3270c911cee47d860e8e7316bc3a94737859e0c62398c08100fe1c92397c7950ee51cae47d86128e4f068c0b2472589ca160a391c31b24a91c8604084290b511c7e00e81fe88c714842ec84628d73069435c80948e3b0c4c1a4471b80b208120c7c18f030a1c6a0c7c18f1e7606347ce418f8316061c0c78f3e8e37)))) (q (q (ReplayFast.packedGroup 6 0x1a485345398de20b9229ac5390bba14d2463c0691e4e0f3c79048bd80d222ee83d88a7879e41da007c00f077505664538f7702b23b2a453c15b02aa3b1244cc2eb05521eb2438c47108d622f2432c59f014a1082078c18501e121863c9885f8de20b7a42ec1ed08190d961b2861490b3181c18383408da30b34368484185760d8a387c38b0e1d20ee1bb82de905320a424090b710763db241fc5e9089920ee03488c308b642a2418c069216e3db485483d308b62252414c0c7018a1302410c5b50a711d36319874c903f08a473a47a786621e9a40dc0bb0591205e0348067102b13b429b429f83020a7a0d7c29d035d20462f485ed03bd1fd616a8329063d1f961c583cb07651f5e4c6846d13350aae0e282ab04291f4e05f85b68fa30cac324431b80fe01f4735831b1c791f3e1cc85ee8f930a8c10d47c781b601da3d4c3270f511abe03281bd0255059635781648e7b18cc39e45518b2a15423e2c64f22291f0e23e844c8e071754171461789ca13f22a8c3a10aa213f2282c54b0a0a15f427f85c90baa18448a182e28a0b1bd43cc82e30b961842266c77d0b89118e27684cc8783168c274857e84c70cc42cf80a5052900ae406870304c600ac43083c110be118c3cf81ed1061118e381826300560f0442f858f10c21f1432687650efa0234196816b01820d5c1bf82af0b7d0f06046864d065a337c41b42dd8bea20fa015c8f710fe0b4c0b5808d0e06098c326802d043e18c41968cdf018602e4041802f0056021c30082110f8616742d98617052e0b741a0862507ca159428283c10bde10f43e385a309d2366423147c79136396480a83cf202d1f0e108816b04c61f0c30bc0c30b6605ac43f870304c600b410f80c1005e021c09b83570f8e185c3e789010f92168c80347cf9e9640b481090270b46116c45d47c9810a0c4c80d88c71e6a116c7c547c7810e02148028f93062640aa3e1c64d0682189423e856a84c71c0c43f808d065a05ac0618083010e1f0c2b4859d0b660a5414b82af03c200b410f826311e2219c40288f90422168c80f426384c618443c987990de249ac2068831108243143f247c38e0605ac3e187fd018620042d985a321251f0e381816b0186022404387c3208e42142d988ef0af6424a3e1c70302d6030c2d9802d043e1f0c3e290928eff1a5c3bf47c58b4621923e1c21120391de6478854710091c0e38187790ab2150c3fe47798e06203429e816b0ab6151c47888990912440a381c7030c0a24243b3c55910191c0e29e808d0ece152c2ac87030ff11d9e0b5853d06820234402854f11ce1c0e2ce86cb89da141a267c60506831934311433f89220c5689582de825b19342408624811b21fc046882f10e21f7c0b588d50276339404380851f2d023609682d3011a05ac66f8089010e0d0441588cd062a229c19f88f8862b236447c88cd093e20ac657858d048e23343188495062a1b2c1058333195604ec3ec832f0c920dfc2cd82af108a239c0f9826c899b15842834341918e0d04197816b0c9a03041ab8bc4868305ac06180c1010a12ec1a08f9b11aa04ec3ef434191aa12b446f419d805a087a096c12d10b6020c042819d19a61f22133c8b90999067609d885d093e20545e386310186030404284bb10b2101c256865b1a9612c2096c16b10b621c43e4813b025a2052046c16b033a32f404687c910b604ec096c087010a3e5c1238864811b05ac0ce808d197a17f41a084cf04ce23242c9883b0112020c096841f0f8504b62f88631096a1264343879324d2184c07b8469037a04b2133c5f10106021c0168085094604ec16986311f2e3b0479c8267096a1a2418b82eb043e3e1a267c19d02d632f41a082d30be218c4041801b010a161426784a3027612d43658ec11e721a2413283171f020bac9218f86899f023446481bd0c8e190c67043418fa2133c2fe816b0112021c1a087cf067e1f5a1a0c3410be218c40448087010a166c3e987d70a96091c3088f97208a1e4c2478498899f1f4404480830f8e133c250841f0f9d133e1a082d30bfa17c431884b509321a1c3c9840d05c2133c309861103c203dc3e984690a7a113c2f4850886f706f41c3433f848e0fec822408d81060214669819d011a0dec19f44cf83e610321bdc7d1093e17c4318834109321e4c25a868706f50fde1fd8bce86f71f1c2fe8a7d24d10dd607b8874868316343eb433f898a1f2419783f6811b06742f88631094e02345e387a3225e216c09d840710b102360b5819d0bfa129c2f886310112020c03c8087010a164c25884990cbe1e4c309846d11760b4c2538247062a3e5c7a78edd208a0d0419f808d02ae03c421384ce833b05ac041802d010a207c10f87e1033a205416985fd010a04ec79c8f8705d60dea1b2c7930de249a20ceccd30f8905ae66f830b121206740b58767102a0b4c00d802d010a087c3f087f5197a1f143bc836506ea07fc408870301ee046c17086ef103e486409d8317196a32cc7c282351c651de63f082d30bfa18c43bc88210c9e205c40f84a319b91de60448083094e1de42c28829083e206a3bcc5fd0be212643bc879314fb03dc309887588d21152427c2e10d0e1e7430947f586f20dcc40b87f49053162c41448178b0a19223fac76714fa0dcc1b4802d043e2054169863118ee1f1438180f7103e128c3bcc5f10922) (ReplayFast.packedGroup 6 0x10e0e281ae804b22e4268400382b206c403280d11ce60a4c12c8003008638741bc82a3053a049445780d902fe03a40628065004a012c38482eb0d42471c05b86bb053e0694187815302aa052471e404b80ca3a24025838b1062187c09288af02fe0a8c65580e90792016c74381ab060a0db42b7856d09da02bc0d2831100ca3a1c665807d0f820c6c3db87b50d4a1ee2057c065000a02ec00c8153014e0a2c05741ab82fe03a4032805b0f760c440d581a5098a0fe41a18e6b118e4aaa1bcc065036205640638379085a16d4750437980ca06c406881591ce60a4c12c8003024a22bc1ad82a3053a03640bf80e900ca016c7448e870716012c1c292ab118e39ac1bc83f980ca00940a98155150238f21c2c2bb0f650de607486c0808705640d882a300ca0344739829d0526096409288af01b205fc00180e900b601ec021815b0622069c26286c10687019406380c50856130474e43118d761adc8e385a9075a043a068c1b105260964092800307920194457883102fe187c5be8bc510362f1c12f8359050a3874021815b01a21ae2151c06700ca39820d8c159079e000c1498259024a019c151902f079e0f54850817f01aa0f241e7800101d2016c30f86eb20c606c4117829d0ce248a43d991e903de0eb434d42a3879e3f1a149c159171a328c0ac828d88b6230a12cc065117a39f20acc06920f6056444c8069024a0962144c2b906c5096685383d92131056644c800300d20a4c7df828d1f7605645e2828906f105660348f4101d2019c7d7803d1d96033c0ac82a30d02025412f86bd1f56096467c42a382b201a47a080e9007a1a320acc0691d96033c7a080e900ce3ebc01e80c5017600940a9815902920c3c1888fc103160aa417587090a361a8411580b71f560d0c1ac82c304be09d41518fb4862300940628149061e02ec034836915023ed41fc82a380ce01a47d781c90546033c03d805b24761b5c36d843b0d0a10441ce8fc4851b000c03482931e8203a40338faf1132031401281b1053a19c490681ef0e123f041888153051a3b2c0ac8a8102923ed41878850851b000c44c829300d23efc18881531e8203a407b80671f5e06c433881ef0e123f0433c86ed23420a7411780d7079202ec00c80a704be0b041ac828d1f960f6c7e2428d80ce01a47d78065051a3eac13f8fb502561b248f9428d818a0a3437c431180d23d0407480670d6a3eba149c311070a2264001806900ce40c47b49065052606c21c2c3111132000c034806720f640c47b480e910360d641b48cbb25150a4e07482928623226400180d5018a02ec0348067004a00640a9815b02aa40c47b48eed1f4205fc053814904be0c3c1c2923304f23fe48248cf9038a0a8c1884385804a03140a4830f00d23da4033903120ca1d8c0d8822f0a3619c484a920d15022074824437980d201941c283788ec701a4012829d05520a8c82e8a812081196623d84de88cb17ec23286590ec529f623d812a8d7b006435e48c780fe072420748bb8a0e1fc62f484528007000c0328e7d00061fc2457c0651c8920c603480651d1e32ac74f47f18fe2231a174c0651c59000e174800300d241ec08f8f268fe3047c001409984d2026226ac7990c290ba603488bb09aa0f2400183cf07aa1fc4033811f1e1e3c9430f82e910623c623f8cf5b023e3be2174c06505d21bae5be837990360de437547bd848e43221e8c68705c90dce2fd86128007135403280030f7a0dcc3f88e9b113212ac0328457169622bc08c83d0913301a40328e8e8fe301a444c8cb514fa3da483284590fe12d2e08c84d89133019c1e990351ed620c483448718c22450c170483188c21fc611787f08007000c1b9c069118e3c9c1e98f2a8007000c1b987bc87a31324722437386e6206a001c06900ca000c1e88e7b1cfe0f2c73c43d180d20f423dec069196e0f4683d83d3210d000e26a800306f2206a001c0030956192408c84db10360f24032836910621ef4651830b16fa0f423dec42b00ce016c1e98fcd206a3dac84b80d508c21ef444c4831879201a44188cb306162df2418c4ab00d201947218e91169638a422c88ae87a30f441e98e9e89ab329c66883d3195e20c443884d5198d1fee15187fa998f331c8434cd1995e20c44388ca709aa01a4663907a8cff0a8c8f944d58c9e135433f80691036419233fc64f07a6206c83444d580ce33441e783d3206a429432780c509aa3f347b5867f05ce0bac1aa909699a332d41178808999f0f2c7444cc78232137a65bc0651cf9329e4388ca7196d330e1a78e82835f08a40d74cbf82fe06aa65bc06900ca3a8c74983cb1d152f1605d82c68007031c033806500521974001839a90e311ec418ccaf10622f140328e7d1062047c65748318792031c0628871098220c2438c0c7018a019443884c11d45235e2e582e090e321c44148cb711ad32f63c986f1195932ee1759094996f11bc4574cb580d2019c8184cb3a14e0f748554caf80d23c9c46383cf1e46329e06380c5098507360e681cb08bd231e0328e1e90e3019426288c71c3e13144148871194d32ae1e68e88994f231c0328e7d023e231c651c0651d35327e272858909fd31de2768508903f207c7314bc78ade15b4276850c96fb02ec2b7859d058d231e4638b7d178b047c45e4b7d96fa2e361e983cf21392df6414887114fb)) (q (ReplayFast.packedGroup 6 0x160c2ea831486c30ae488e832b07e60ccc04b88b91b2e0d8438987711b430f046414d9781ee0ae42c6819f02f2022c6cb82729b3f0ae419586e10e2a431c139824301160c740bc8333033e0d826cec6510c92366e2cd8d4e9b3318bc63d4d9784161c5c1ae4d95891244026c9c1e519fd36362ab83109b1717f46774d898a7a142a6c3c593159d36162f485ed072e44841ff8d838b3614326c0c4a7094a261a568c59315a135fe2568c629af716442c98aa89aeb321c63d8d7515a2164c31785f507e635ea6bec5fd172135ee258865b179e318a6bcc453089a03dc23487ac9aef11b46314d75893e31ea6abc5fb19dd3556229859b0bd613c41cc8d550cba03cc0648d57029531661cb839908a6113407b846918b216143d6c7ad0b8e17444274c598a1a141c0f0853d1ad5217e87487930baa217a282cac118fe07cc2a585930a0a03dc62c4d738b9620ea62cc45508d2316454085fb0baa43a26b8c055014d35be84f90a9079e3a726b5c8510c2935a6199866a9acf129c24f89949acb040c22a4d6395a2165c6494c1188da11c46084d5f887e125a6aec1f303da26f2381d12b0e05356e081845298db182427a85ee934307cc0f689c2932f265c63684a31341265e24f84a7132d2c9658984a116493566068831c9a8b17a42ef8d449aaf10840b684529aab095c88c4d539aa6250c2518b249aa7127c25389408f5b17c43d64d4f9a9e127c2528c3896f72e0c24f8b7a9aa317c43954d4f987e12846374d4d9a9a2f6c2508be69a9b127c2528bd89a9717ec62a4d438bae350a6a4c49f122d303e2388c0e9a8f17e42fd8c6092db25ac24f896c9a8b087429d473b8be21cea46bc5f1092244ac226845308d203dc46b8cee8b5b068c2d64d43a2561a341714d41a1ce183a69fc0f7195934f656181e5147d34ee252899c8f5b33bc24885cb0f5934e62fc8c489a6f079451d4d3588de2c72699c1e913a934c61668a8081b311fc227404381b2010a697c4a9123134ae6958c3f1a5b12a44d14d2b894a129c4c44d29990212946224d279a4e2c4c25489429a4f1294253893c9a4b17d43ba47bb8f76095a691c5e10a6d3486182851a8cd719ac3084d1f85aa0c924efc58913be185a681c2af1a0534760f686d0936f07cc0f689b69a3706d40bc47bb89e21eea68bc6871a2d1d8616686d90ec134660f490e89a2f172c16f4d15806a095a372c14b0dca0c82689c5f5067d34460f689c49a1f0b34300845e9a1b0ddc1724d058bd64482671cce3219d1f4631987d09a07067c1b14d0183e633fe16682de8f9f0e5c3e743d187a212d267ec58d0b16296a3bac775096933ee19382d506960c7a678c2cd19e133e60d186a899ef0abc1484cf58bf62642393c6650d16068c1948323063a04d4199872706c2022c15782949887162c2c48c4299e7450c3074cf183c20b7a677c5f50e5533b631982d50f611b960a586e499cf18b4272858919cb443427f4ce3859a2182670c4470cb9337e05f865c99b749a417082cd169133560448cd3a19a1132668c101006d33368a18614998f17f45bb4cbd81920d52337c4ad0cdd32ee2f885f3167132de0d184d0996b11c42378c5899670cd43aa4caf8006227a44ec00311392f1e5e3850e995711fc2264ca78bf61b023aec74f0eb9328e09a87369263163c4984c4181ee0b825a5c33305dd00a60148b4a9847192c3244bc58b1e31725c6d2a30c252df62fd8c5e8e4b16243924b4b818e1972540c8610c2920d615d883494271e4c3084a11866644da498c54b0dd5242e24c84910f2644ac46b86109173157c27688b8918f157c36548bd8abe216410f85349173181429848afa2560b9244cc6ef05bd214629c8792906b32b4418c7ab06c5048e2a981228b5b0d8c2d68610903b16245f7481b85ca44ac3a847c9804208123e3c54b21d11f061d7851e8f77074428647b98c1e1ede2fd8b228f6b32f486747558eaa433a3d9c1fd0a191eb689582e08f3f017c3d6476b8b1e12d23b1c00310691c262f987088e7f075c12e47098c5a1624384471d8c621cfa384c4e50ed51be62c78c908dd723ec30a46db8bfa2b922fbc5fd0bee0c0c57246c98c5a2cfa360c46d0e551af62c78587166d1aee0d180248a0b163c2824115831a045234fc2a50e3910462c7841083bb17ac0ee4099808a026234ec2a50d3d176e031869c825b0c2c09643c18b0e0f022d3c53f0f3d147607185a6801301f40408d45223a350c03f8d39254a34d40048d4f0bc6176c28e46b98c66053c0199189019219740cb800a8333066405b405b8a4a016a35ac04f0f8d1a963198cde8d3701f403f87368a3b147429d88f48d1b03dc229468583e609c2340c0f705c9146e16a82fa882307b466643f9833e0abc1c343b78c860e1622685df0c490de63be85be83bb0c7c192832903b90d5e0e78222868717ac29b431b816a0ee2188c5c50cf61852174c5ed05fd0a8e0299242853f0e2c1db429383921f2212cc5870b22163c62041638a9a058a0d8cc270b4630a20d7c60909da14c20d5c5430ab2284a0d2c1631846156450841638ab6155c52241598946058a0a4c4f5006d04961ab835501eb0c9c88c40d183ae095a05bc0f5229102be05780b7124a07b449840b783ca07a44a240af9216246c0f9890c80b717742f185e90097076411040038006056417483cf1ecd) (q (ReplayFast.packedGroup 6 0x46431243c187f60f022bbc5770ef533f63168c9a8daf0b343a1443b838e10ec36b923a962f13b42854a6599fa2c5c53240dd82e605dc06e80aa99db18bc3168c6a8f5f13b43d7472b8c5a36622e0c5c10d0e0b7c2e885cb0e55335666a858b0b1a2a9a66acc3b0b322b02397c72f0c2133462cd80a10841316615b826c987f0b342fe82ee98270ad41ae441d8106022420e4be5810a008c18f42db85b60c723aec49f0eb92f3e2fe85f9171d2c0e2368b028ebb101c256875c939b0404229458189d2168c2c047b98bfa1cea014c6dd00510f9622686430f0d025e59584ad164500a60818097117a1154234802916662dfc5a086c911be17c424c87930f720db62ab8559139902762f886ea812f025c32880970b360cac08181b508aa114c0bc85e90bda0274286850707ca04a4956836d06392c5e2cc8b1696ff129424f8b10863f0c7c190808705b52d9e042808706410b6e16c82db006d2b4627881de8f2f129426547438bea442a314c62f0c5a2faa309c62f0c5a2dfa2e0c79d0e8516be252849f16cd122e2fd85fd16e50c563d1912f21b100a625c802884cf12041858628805300a40b6c58715a100a62458315005205b46a78267082f1b7463e4267918e18bc2fa832b092a12c42f3865f18b2105c1338c3307f6319432683c118c2157c2018c13145e156c85842678c5e1e8c897832b04cd105e31785f5092a19b42f385af083e30cc1fd8c6517ca2adc15c83c10f061704012841718c214f42d0819f011613b4302850b0a664a7c0bc441f8c5e1e8c8978267895a101c1338135226905b618a80290b36107c0b6849f0c5e166c04b85f5065618cc258865f187e12b4309879718c9184e32881030c2505b60508083012e166c1958c7d11a205b21bcc46d08e2304a18accd1062a353c1bc448f895a1d745e74379918e18b41bc8d4b19dd0de6463862d06560de461983fb0bea12542d78025082e067c0458cd502f10de63168d56862b166c014841f0c1a025c3288ced19a218b42fa84910f2a0c542fd8378862b183404b865111860284041859b118e123c18a85070a7a331c39d4ced8142020c2cd88c7093e234424783150a1a141c5c081e10a7a34c266ac0f70f59334663d849f1b3217d4258865f117a127c6088c599afe132a202c05f08091b162c38d8682db123c309850d02da1b12620c55f0c4d30fe195859b083e132c234844d08aa17a42f6816d2242143246fc5871af5235e2c98a76918f11a46b248bd8206218623f84548f77040c68d46c1887a175c620448b990e2b0c2c6862d18de00a42fa832b0d82322462d843f0916353c61f8495096a1e8c1fd85e70d0e44bc24e83c1026a320c276855f0a160784890878985960b7a245c32b190e2b0c2c6862d0b36025c20f88c70c2616c4641816d0b46122a360cc87158616343168c6f005217d419586c11a9e30fc24a83fb0bce0f0464184ed1586321c31685f50b1a1e8c89784910f2a35e421e85ed21b2316c09a85fb2242362430846c18c1a236c46f859b012e107c32880a1062a123c5c2850d059a17f40f0886106f1186e1a58d20891f17a427884ef19a2114a246c1e505bd122e24584950cda16f429e85071a0a143a245c48b216a12347d1448b8916123c7d3461388aa114c30d8786872f10f422643798c261844234853d0f110d8629b85330872444a171c59b08c5025e2cd87d0805300a404b837907fe00d4010848119a9025e04b82e300520cac31983f315a62af424f839706c229ec2fe87bb07fe00d40108cd508d21b0430947bb957a0fcc2cd87bb0a0e14f430886c18f261d3c5e78ab6872f2b4c32886490b3631641ff409785c644746ba862d0bea0fcc2c6809706f2102c21a88b91a9e235a1bcc32b0c66166c3dd86490a0e186c2268455084205b46c240979aea0b8c04b858d065618b42fa83f306f212d43d18687225e0e5c5e78c7d170217f43604397917a0ffc1cb845301ee32b45bb48bd8656166c3dd850d03c233fc5bb4379893e353c63e8d151701025e2c6911d065618b42fa83f306c222f404b88b906f2235e24a87a30bce44bc1e08c79179e31821bcd11d117216341f9849f1a9e2fb463c859b0f760ae42d183c10a0e1dc429e8378917b0d842c6832b0c5a17d431983f30ca219242cd83ff072e33b46ce84950bce235c1e08c9885c72b0c6ba82e306c24474195862d0bea18cc1f9858d1a7a12542f38d9b0f2e166c20583ff086a00d445e8da09b3717d431684b50d0e32245c285fd059a1cac1ba82e09b2f03dc22a4c419882114a69ecd7505c60cac3198d3d1b361e5a6aacb7909422da269ecd7505c60d841958c891a9e2e1468ac5fd0b361eec16685070a1a14f40f0920e97e707540ff43618f520d8468a83fe8f7717a46aa43618b360c563dd87a885c72b0c5f98d3d06c218b42fa858d096a1a1c1958cff1b2e2e1431685f50b1a125410590c704861e8c89784b50d0e0cac1f982d5062a446417181350bae12746374d978c5a18cc32886490b360ffc1cb88d719110d8619586331b3a2fcc69e83611b2e03dc45783f30ee60f046a78c830b36231a6cbc58d1b2e44ac67f8b849b2f367c2f6845286c30cac16a831506c20c7412190c7115e1b821b0c333115e0d8236ec4811ac90d8615c9140862b0b542c6832b07e603dc6cf8361063a090c86386dd0af2) (ReplayFast.packedGroup 6 0x2b8c0f28a749bd707b40f48a5297e7014c5f94c8d8a9e151c6464dab833a032a46dc03f11b507560ea871a98870cbc0ba4a119d26124c74648db846a01ba18bc2d3062d2346029820503fe230e2ce8506913f192c26f486989da49c20ebc1d7043d10c62188391026d217e19d85b680b7016c5ab850c8edf10bc26542f380be018417944f38ede1724279476f90be18423b0c4ad0edd06ce2fa8760807306cc1a68038909f07c4206484989461262375c5f109521baa0d4c5870b22288a04dcc43192216546254051871e10940318081030a06a4955805123ea480c200923b0276026a41ac08701060a3c3f043b3884a0e3c1d948299be61c4a3edc5770a3d1ca619b835c825b167423140c7818e000c23f889e821f1ca4295810e818f031c032812b033e04b44828dab105104b646188db08da0dcc3cd865f1b561dbc46840c79bd6212406388c31bee03dc46d806702061f6c09689050bf6213c1b982cb059a1e74434868b060a0c0c508888c825b236c0968309111a21a440481a3106937de46d806908da2414414811908b2115c2648f40818f230c6f588db00ca031c2368905025a040c87f8130818f230c06380c5098237dc0348f61211e116c83f4df780d241f42308f5e9beb127c2654895800622526f9c7011bd937c609d840681b3040c06c4def9a7e11426f6c2cf062d37ae001889f0bbe32aa33dc67b0c2137a631882cf08bd379e3788631059e1b0422f42ef85a60cd41774de580d2019c3048ddb0bd60c0a6f1c59d0fe21432386c0a50e192a662c48a9884cf193413346178b12185a04cc0d30131375e2ce8dd6997717d465d4dbb8c6636ea6f0c60721ad0fd604083f48cc3017c33046698c9e19a2078c07d01e120c641892688d63128424844db88ee136a0acc1590d6249a26efc5870b22312a5f2c25d052d09d613a836906412dfe6318c87095a31ea371c32b010a021c06086e317c9036e06d80aa964b2dfc5924ddd89de141a6edc6090a6d3766252841e9baf13c40fd85089b7336e45fe4dcf8192102c005426d848e09b2130c26106b9123e24f848e9b9b18bc3188bba9b97111c2294bb79b962edc2508ba89b97127c2528ba69b9316642c68bdc9b8b090c3694dc3810a021c88c4dc181720b0a37fc6490dfe05d26dfc19722911c7e018871e9b7700d401891492306032432e800a8d5b11ec22a469f8bd2143209fc0eb027e1ab434f4db997960cd45c94db78b3209ca6dac9f313fe0cd45054db183ca10326d7cac3157a12b455b47ed80061fb26d6c4a509a136ae46d88d1095a230a0d6c17902ee06b48a4471d8bea1c726d2c2cf059a2d1a6d1c5fb186535de2fd8a2e9ae714e43be4d578b221e0a699cd470c211b4619a86d095ab084456a4d1988f611323e3c7c70b9620ea653cc2908de318a282c43d0a091546272855082df113422a8447194e190c210841902de441c26c4ca789be135c0b791070835321658c84a116552cbe1218b2e98e3177c2264b319662359259bc44708992cc623d8028965f0fcc2c14aaf8ade14c254cc4e50afd26f62fd866a8d0b182429944838b461f0220bc6050c96120c8a241238c96120c26f4029824600a464081230dba00a420b8c91137a1a1424f8c70937b11b462e46858052048c20b8c5d00521b740918417192217ec59b86011ac633ba20bc1230052105c24f8c74882f048c01484170b1a2b2220bc4170c5a048c014841f18bd141607b844e883f17c465344178052048c36e8c94867f17cc19f4123824617b46ad4123883e105c09186dd190a00a428243158c5a128418a44f39ae613fa091c685083e105c2c484e509e62abc2fd8123137913ce34284e50b12107c20b81f31b46316a0a4c4f302911a1620b86dd1911107e342841f082e2c7423788bd160d22962fe88a48d0b105c597841f082e298458e85fb1a65107e20b86dd1661105e20f84171aee346220fc4171a3211c4236841f0d0a127c3178d57117a2a626abc58908d217cc0f984912256365c1724d199a32107c34284170052127c3178da51566358c6ab4da58be6165c6d24d19883e1a1420b8589093e18bc6d585891a3136ae6ab8ab69a3317cc6d248a589ca162468c441f918e2cfc342832b0b12127c2f9841f1645135626a84fe8d0b105c0148d63165631ec62a84e50bf6048c51c44178dba105c5a0849f0c5e369c34281350dba127c3178da70be61e8c897840718c91a162f9832b22322b4c12184b50cea1a1404588a49b3f16246cf4d198aa634626d3c5970b122b3a6d2c1f30b8113562be84d499d333a430a4d338b12275469985531b3d1d862fe87609b47152c2fd90e8926317cc4984da18416090c1364d9f8c1e33a68738ce89ab31ce420a4d3383e634ca28dc2d51ab2146a6ceca1d094228c2050c0a102f1169e34b85a69a2307cc6884d9b859a180c34c4d119a2229a26ccc4991b131c4c1444d8783da0dda6c2c5a31679358e2c38d6286ef33fc1bb8ce8957718bc3168aba907720ec67446e98dd217123bfc77f0b891806317862d18e1148627486010b46084429047cf886a1f3c32e433f83e60cfa673c5f319cd35fe2ac82bb062135ee2ac89e294070ae415b8a029af310cc2054d75856e16fa69ec559056e0c42698c62f0c5a30da690c4890616440a68dc1e51471345618486269a0b034417a831c8ef7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ac044811520463d2c810849308c222b20cec0c106aa021c0429003205204547c841418a7a21640a0816b099e00aa0a0c0c10a7a216404380850fc204942f0819c81eb08cc11d82391fa902362ce87c480a3023407a80510ef214f42008859018616cc0a041c98b3610720a0c02d044205043fe8883057639ca0a0c1c9028239920e4c5150a2640c20a0c5171d2903d604680f500a1043e043808505aa0c8a07ac0b90a7a0b2442c8778811b014407a853d1cb206ba028c53d039201445cc8051011a021c042853d021e00ac3f5832306d20a3c2f0834111e1043e6528050811b02e400d8077059214f4690877880a314f4028808d018202e400d807706aa3484484408d80a2023408780c100560d3a087c08d00a203d406180c10106021c042853d06aa04942db828f064e178472988f1021e0d041b587fd198208c43ea8e171c6e055c720408d80a200b429e821f0182021c04283430249014607a8089010601e404380850a7a02340ed84c10f7e219c47c888b064a077443d83cd066a38e47338e191d0a39bc7128249048e092c0698425071e0614077805107521cd41fd86ab012205020eec087010a0c840ee864704050c9607a88f90c5a222c4338087005a021429e88f1044614d429f887b064a0c843f588450bd6191c195882b0a121f642c688cd03c2128c3ba453f879a0cd428b8e5a8a6b331428b8cb88a63129c35d44c181ea076c26088f7051f030c2dc802d04460a3c73a44c1818616d445c43cd810e021473484c11c750a3e28b810e8407456463b41db840614c41e68083010e21ac19a8535105e16741478295109a078419887df03b604ec46a4535866a24040438247207e0ad440643cd8a7a21fc043808506421fac3238645079914c60468890879b02e400d802d00ee12240ff877684070234101888a811b020c04387e1011a1674196829484072014433853d06b20f3443d833504050f3601180c1018602e46d586a5010e021419287eb061a17b42f08bf31495080e1ac80230182030c05c8dab0a7a0724478830d1919072605c80230182030c6d585b50a6903d607a820303910d0e2f0834283bb021c042832503ba348a101c0c30182008c05c8dab0a6214f41e682028a63181410140f581ea14f40e484018c0e02e400d80770912345207ac0f5040714fc47b419d86160d02087c0c30b6e043a08ac31310fd043e01682230112397c043810f1cca144c477410f9caa15ec73240f58182021c042819d01ea1784304812481eb14dc101819d0a2203d40608089010e021429e8e590a6217ac09282e70802043c74c84610fe6153c45b410f810a04542bd8ea5021e38fa08ac087010a045471a44019002153c47143cd81862082101c5370a2203d404480851c4238bc715849308560e3c10184010e66478c1da83cd1c4d080e0448e2b010638542098e26833b072429e82030c0a030c0ce8820821f06140778461021e176a101c6050172020c00d8087005a021429e88591a3e0c2431186430c8a0b2414a82030cfe399c00d802d040a021c04288ed10fe203442681ed1c620c4c72447e1810e02143f047eb810e021419483208fc30c9c190411581de0454736467f8106021c147867f0a9e238c412824710ed19fe4008835048e1faa0e4ccb111cd03d63fc80f5039214de06180c1098513061898e828393021471d80891cf103d60428e3b010e39a40448e8d0186030429e860501ea188c32585b509823a5450888ca81eb020c05c801b010e00b429e80f510b2081472781c904cb0b2414741c98106386c0438e6904ca37043f082371ce103d63028511010e00b4042853d043e14dc2f581c901ea05aa0e4c02d043e397400d8e63010e39a411681c923ee19fa0e4c0871cd207240428e3b0106386c06082650ff61a741878cc28ff339ac29fc53f0a8e1fe273cca111199232e2bd88ca9ceb3a5428a8e5c9cd71ff400d802d044239741168e63840a393a72cc0c30b69394e0438e6901123a3474a857b11f222e44774e4d88fa11523f8c7f11b05390e316858b095212626c3c5891b0d35066a086169c6718e46fec5531bf938a64cc84a718dd25b64b684a709462f9a70ec1b502061e9a5dcc6331771257e25284a912bd1ece2ce87b281530a5c06f80a89acf13c40fd8d8298d7359c4cf84a318d5384e31685871aa1384616880f905c1383e2538498822303a408841cb838a072c16f4217838a08ac10b4e0d8bfa2e5467f4d5d93aa2cb40f48a609a6f357469b8abe9c17175416f4e078b1e13ca17bc59705ed085614e8214860718241814e01859e091c18c472f89d2168c2a1872e9bff168c2de4cf7866a43241ae824319ed333607b926908d2333217bc1f309e507662f7853b03b20bdc10f4dfd83da13ca6fdc4ed1bf3166c2834cc98b3a1422281c77f0a05120e2a28482903f332440f8e5299933324117822b1fe133267ee8235201d1d7e02e805f00c638a2273c1cf0e35036e2fd84ad0ebd013e02780da812b10fc66440158bfa3362003c26901a6005400386c72406134c04a809903f212a42c784e7073e32a26fbc59b0a1d323683885172025292e5258ff720b208a480e4a4b949608dc116900894973f8c1188fd6948329046468a450a7e292a4edca4513b607cc4e14df383ca07a459c467b8cf61712520c5590a96150c5204deb9bd6) (ReplayFast.packedGroup 6 0x1c647dc905f0022047478b48cba19a07621ddcf6f05421cfc1e38f56871f097c39f81cf043e0b9c1e380e10d6a0e3c1dd88cb054e0a847d98edb2086004408e8f129197232c14d904f1dc63edc08e80111e29232e8378ee91f7a04740088f1c87771cfc1e383ba871f014c39f807716ae073c10f8511017e0f1c1c783bb87763d4414d8f5887771cfc1e382a705423d321c7c0b501660b9c22d81130d461cb41dd8389071e197485982a7209911862309067054e4102230c29b0542412a1dad183119607621b5c3b502250d0e0c6846106d60d0a0c5c17f03163f0a202c07d0809232e86d8662853f42b414f90a291930ca418e48bf8bf6331a45cd0cd08a522b61c588b68e7f1cfc5ab44518bd2114239fc73f115922de031842d23c9228e3ef84508e7f073c110805311450a5639f8294915b073c1d948a3839e468a086c17f021906be0e781af04090d6e451845b06b64192451cf6308b64252450c9c3057228221dac42d0769224612f82a29117014c102488380260e9a397c5f90e5d22062528d2e90ff18c45e5487b9d3e16ec7394805900a258a0f5cd1113ba07a40f54877a4da0902439c59f084121ae6d38ac70b1a3242433c1e10819216e1ca853a909b11342f48d8286bf04d41af4845866226c241dc62f0c622b9a41ac5f30b1e3272417c2bb1a3920ae2fe8870905317c448540e181c2050a412c4ed08650d7e414835e9043161c59f481f8b1237f2399c58f0e6520164028972903b2ea4253895a862f0cd418b480d8a9613ca402c33512ad1da62f5876890030b3c0f686688ffb162462647fb965a25140d18afa8ff320745f847f38b0e26ba3f5c47115b11f863018b928a2712b428947df81fe041401b434388560d0a136c58d04d9025625080948f0f06f453e416f88ee05ba371c47f0f0d00e61828038832300bc371416982d20642334c589107517062fa85c0830f11ec334413f830e04fa1bbc58906ed1f662fa8d9a8fab164c69e46e380361b8a3adc4a50eb50f4e02c913a86e3109426f436786ce0dc432442e98bbe0ba2161c7d505860f4c66747d5a14e42641ec8e8e8293041c08081488f7f1a343d647ab8f5600a237ec4810df91eae2cf87d08f1f129c248478b861207da3c3c10508a11e062c885bc83bf08740ef475592c21842363c4ed1b05134e2cf874c881f164c2484269866a0c5c0aa875483ef158c6ca40b18b263162022cc990b46326a003c229038a0184134804500f61b1c003920309a6103c058809903ee0b44254859101f21d0a3bcc0930952438413947778b32383a290c5470a411dd60f68d0d08211db625389288ed3012c17f4767809e04a23a9c5fd0e7b17c48c6473383da15f235dc63105a61b622bec5f5092a12d42be86870d751b0e2cb81f30eca1bc435dce0b09fd15062a085f9241d0e561ca91128d57193c39e45cd80b2015c0bb44fd8922173427e467f8b2a162c649466381e6052a0c8c0f30322052a313c5f521e9178624486070c4d176e2e690e88b730cc40b945b383da28e22c0c05900a604ba29fc4a90ed914de068830286ff190c323837e8a6b177c2f682fc8a2712842c583fb1ab20252260c5870b01113e2d185450b7910ce2ce850c884f1e2c6c944258c86106217dc5eb0bba0bea20bc32f07051006086917f11b50f8e10882178b46293a039c217007e01ca00fc3e30a5a007c1e243d585ae351463643cd81aa01c21dcc19903b10ed6351872d07710ece029820509da23421b5d11102250d0e23083b8868343342f74073a2fa01ca192c43319c10c863b48dec862b304c3d5848c85eb113c3a9878e858742741e78e9a854b2e2c5fc8335178508b6194822c851f3ca42098eae84eb05fc22d8112821304243614233887204da116c323032e0c72101cae114e607cc5c140f5903e08b407a8203103e08b407a8e4a8463272c4db8a04845b207c11b8239045a395a101c2311c8d07762c5831480471d9c011416b8b6a06ba042c32d010a0c1413a816a804b129401241db8c6218b443c418fa19e44b48644171848e02240418087010a024c7708ebd07f604ec43c41578106021462141418f0e1d2a060c47708a9014602888a3093e2282028c4a1094a2322011c18f0046233446c80510046063c46c88cd093e18bc06180c10106021425f81411de23e947029139033e055c0b887d880a312b445f402380a2030c0178023026d067604180870c86191414b4023818600bc0289113018214f423e8e590c0a189c061802301720c246d5883f0a65063e02880c3005e24248898417026d06161938dc28283161c47c41158b2626aa067c4a719f1014602880b9121205040ce80cf05921fa2067c80d022a050405c82c3047208ec02e8089010601e400d8087005a02140ff818f1fc63fac7bf8fe91da23f7c11082f5084a0e3c1ea80cf0a223d1c7f283b5030a0a94331419d822a181c29e86450f01045608a880c831f02e400d802d031d045601180c1018602e46d58141003600b41aa81150fd6063e16181ff01e9045629b81410046030406180b91b5608cc0ce83550112021c04281151f063ffc7fe849310e6220419a885a822b050401180c1018602e46d58233033a02141aa818f00ba02240418079022a3e347c58ebb1e6a3e2421383d5019e11841528663076504560a080c106aa08cc01180c30172)) (q (ReplayFast.packedGroup 6 0x88611082fe8fcb008c29e8ddd02c6141c278836a8443033411047bb865e1eea3f1c0d10c3514de16a834b0a6e1ea23efc0af094e02d2372c0290dc91e7e09d81dc8e7f129459943eb8e7e0faa3c3c0a308411de62268763888e0dac22a47598c122cdc1b0438b8716114a38cc54b0e3106fe0df80ca8eab03cc0a742fd85aa0d2c17e47338b321de238ec591038100962c880248e33156452346fd88da28aa360c6090a66376c2dac3bd0b691ade2ac8587148514962538b068987149426189768d6302940ba46af98561a166128b0d0b1e37f450b4661973e12945cd44178c9e06e420b437b8c9e0dea2d4cba3066a2d8a2d2c5f3195116862508c028a83129c39e416582ca1272292c4a309523002261c4a112e912ee4ac84a7173d121e24384a9094e300a243c979094a25d2241c58f0b0e3082230c5910b1e301222bceeb2106104c83b442b895a44e2202ccff195a078407b83e488031b040d940db893e036a1f6cb03160d0f963d38d0303b10f4e24f8b0487772c1c2528b0084c30cc413043b98bd217b442d43b5816e05ca1d9c1030d5906fe0df84de81bf17ec39e40ad81be02b2001c00311710e3e00188a28717000c1e94195800606521b5c0030fbd0526001814886b7000c3ac43438006334a16dc00305b50c7e001831e8197000c0654037800600da1a0c00321990c0e0d18288855b068c42042a38a9e1cca131c35d04860abc131429f83da138c1668d0f1131033e19a80ce852b0bdc54d428d9c661cca130c59f014a0a5a0dbc62d185106be2b68508834b18bc87640c78006020c66940c581ae100200cc21d0d09000e00180190616000c06280c681eb13a42414003818e000c0db853d035e03d400c83050fda1f8c0d287e704c20b34140c0f710e106de00181b70fd909f61678540840f16540e041af9006000e0d78003113901962c3809c800706bc44a81af0bf6031c00c806501ea1e1c18280f700061d8c42982cd0ab221c20d7c1af018d06f632781bd040d098600c84850d5d04be2fe867a818b121c06240f588f6031600c8065037a04c2033c54300cd02ee2ce90f280d30cd413090c880332024034888d0576156400c88f300ce23f2034c12f018a0c2448240678bf209f200cccaf018a182400c8561102d006609780c500d20c24446801911ca1fdc2ac82bb0cd617ec45a4019911a202415d8809025e03140348309111a006442181ed06ba1c4c013c7650de2382c208401980ce019405d82c9004e0064102880901ea14f4446880900d2163c6fe89bd107101a6404888d0576019c062860900d20ccc18185eb0a7616846578de50ac214f40978309051a210c41e88390b1e0a02146c0c500d20ccc0138019195e37942b0820501760b24063848511d207b47f48f47051a3fba140c5fb0ea903160628cae84fb161c2d18754838318bc35841b780d2019423f83ec818b0314097830d0246031a095c2cd10550316095812f0232031405d80c1038104ae032847f020604ac0db80c683b30cc4052859f053104be0ec8caf018a02ec032847f025e04c408181c083b332bc0d7c48500d201941f441a78b0e37fa0d2c5fb0bfa215a0ccc54d1839062e2fc85fd13d904be032812e82fb36f43c141638b3622ea089c56508fa0f9431040f18c0e1bf2074c5210aee16fa073c5a50b7903862ef87c2819b13c40e78508816b34dc6ae40b382761c7202fc09716650046008854b034900460b181a50a9e2852007c1cf16ae003c00f83b2801f014c39f80770e16073c029873f043e01dc5ab80e10d6a01940d785250166004402f86090a220b9c066800f1e863f1c7678fd11ac2116c1c583cb00f610b41a188b701e23f3c0c58f7903b2044c0cc400f88d2182428882e7019a02fc05e80e7016a12ec87b811301d2116c13a86a30e5a05f4216800f0f3d05f685183cb053d03a62888f6f1d6e3d9c03d83cb115a06040be8f6307723cf205ac46909b202d422b842b181a22c41e5879f1ecd039e17384c5099212ec05acf6d217e3bc422d842d00f61e7a02fc0530e7e01dc00880bf017a03847e4805f098a132425d90a880bf014c39f8077215a02fc05e805f085e130c854405f80a61cfc03b8b57039e087c0d780111ed203847e4817f0d6a3bb403d805f0166149430482e7019a0f1c3cf85a90cc2101435b80e701d23e840d38cbf1e4e054c1ad811b0769004605a827d0e7e073c10f82e701c21ad477690a71f9204747938891002102d613e80530e7e1ad40e7821f05ce038414080b5024e3f347778f2b03fe097c00840b58e7e1ad477580530e7e01dc0e7821f01c2033417380b304fa0a0403d80b51e123f44074842d0cc206341268fce816b01ec39f80e1039e014c10f82e700ee033435a8295085a224405a429582fe19840748f1e8503046c08e908684fb3dac0938f5c81671cfc1e380b308c2014c03b8b5700ca073c10f81af0a4a0a8c140827d254a182435a8295022702e416a834081670a8c39f81cf043e0b9c07086b504be0eec15680b3016b42ec7e88ef3023a004479740b3816a02cc173845b02261a8c39687e521450ab61dd873f16ae073c10f80b30a220b9c1e382a1055a116c1b583cb20c50ab61dd873f039e087c12f82e7078e038435a82ad00a61cfc03b80b9039e01945ab821f035e0e3c95285250c12232a156c2a1055a) (q (ReplayFast.packedGroup 6 0xe9631685fd0b1222d46a8849f15ed0e36316850a85e7365c41440ed995a2bea00bc5fd0c221e4c3788cad1c1a01243c886fb059a0bcc3b8862d0be21624272873113be078c07687530db2384446d84a3071a117400b84450ae611bc1d246bf8b0e1d4a076c0490c221e4c3b8862d0be2139439889df03c61b64076838d0d7e2152104c3410bda23a412a820916962322034ccff003a01a448d8d93116d01a64e0806913f525360f68cfe925327ac4da82f7138d225630a87950c5a17c43c7809d112a24a44f48905121d24a6272858903da135248ec1e101ee1fc248dc5fd19fe19ac1148c3e844700d41114917856e2a2a3dec9b30f7a2722080c10702020d6a489c7f11b06041c08081c906b5242e583855116252416253809c8dfb26dc11881e914ad143e00e85f10dfa126444a850f05ee1e3a480cac11b5a2aa247ec4a30942262241ec029107a2b0a47ccaf91a022a3247bc5a30f0123ce6938498879f0f3c74048f183c21c323c7c9350f1e2b82477cab10f7a2eca476c58d1c1d23a61a082551021239e5ba82f714e1239658f8551161d22b60ae828889f722b44c1440199c613ec20048e387860e4c22648db8bea390a46cc5f51bd11f862fd87e08bb7171c2ed40db88da036a397c5870e5d23462778df8919b17d46f347478c5a1d1a27ec5f309f91c9e25387268bb718d42ed444f8b0e113a039c22b00e50bd605b82f4919717d468742dd8c620b7216dcb6705b503d62ff80f4917717c417b84e514e229ac2fd8de69173163c2c38b868e1b0984597870c916f0cd454248b58c2a1e4c378862d09ca1002458c4a31621228e5b784a912ad22464d484a318e922364b184a317752206714849f0946268a3f2c4a30ea51f5e2fe860f0d6f1e642a1c66d2195143e49384a714e5142e45f873c883f128c2548c3686e736042d084a918750dc608185b8844318c43168b4c835731140a0c4a91351007600e88bd0355045e2fe89e6803b045c00e81ab0c1a14f40a087a4822f088429e801d0356045c2ac854b0282223208bc47708aa0fc41f3911d022e0dc2110c01d0ab206ac401854b003214f40a089eb0d6e22020a0c4770282030432183f1022e137a00ec01d167e161c316850f0fca349c2ac89d5083e274200ec5590a86006429e82210fae1f941b9801d114508863eb853d035613b428581e105c604b446f85591162156400c853d112227a41108a3c912306ac2ac886101ee17c42e082e508da44ac50c871d144d1f5e00c81ab0a961f5c2ac88b50c0222444f548b58a96161c64947e58b361f92458c2e31139228e4f68a49044318b4110489d913a228c48948ad893e2612451c4a1122d227625484a31435226604a8b2a844317c425a8d8b059a1a1c234822105bd216e2fe8e128faf1f5c4a284a716591f5e44a847f08aa03dc3da885b0fad22565c184a712a522466c584691b2e1b5a446c91b0952287a440c6d701ee0302287c54b0ab2143c2a585591102214c51d4881803222fc2a58e131925216e25388578946319a429c49f094e264a421c5e9139a0d6a41ec7bd177d20e64a6858b12a920266718af88bd717ac25384a916d11c664408a1d094e244a37ec6fd14ea162453b46fd8b1a165c5c345eb929a12944a845a19b02267a287c6fd14750dce48e84a914410db62548d3a83570db40d540cd83c203321b6c0230aae0dcc38c859d0a7a375c2768cc91bba1ecc1a0850f03c20db44048ce30ab217aa1b9c5a10aae14f43428dfb06e620e22d0c3b310790dce1b985a1182920e641c85fd0aae1d640db85590bd6354241ec53d0aae1a146fd84c3107920fe07b927c907b155c41c8aa30aae2c342ab81b70be21d6425a86871b26285a41cc557101120ae4158a970b162a82415c58d0b32302226ec24d09b9205609d8e00901300646bd47598b0e164c55047198c1a0042372c247031d1b06318862d15090e2e02b805902f10dce252849f0aae3002110c1e1102d05ae29e859b02c637dc080838a819b008c29e850b0bd213bc278836b08a500762c38591188d006638c853d044200640d580c108ee1d2c40b8c710bda0fc4007811b05fd006638c822108f613b4011853d00320074430874b020a0dcc1a0401d8b3a13b429e816b10121d6200cc0230a7a118c6ee801d019a00641a0850e86e7087436042218dca0dcc0d5822102362182110c6e5102a0dcc0d58719001e11fc1108c71229a0ba45f94817907e142a372c373035614f437248158e3214f41b981ab0a1617a465542218a7a16741108506900718b45274033806600848a8859d10051b2e2fc8acc8357155c0d543738e320dcc29e86cb0dcb11fc1f846cb8a7a13b42858609001e16d640a85b50a650fae1f5850a86e71c64276853d1186205c29e87190d9620ac88f80c903c2166c323858509da182438f915106c2087494f81ff00ae1154234872b0dca06b441c837306d920e62ab848686e717c4248879505ba0dcc5da482ba2a20332372c7a90dc9205e38c816b8a7a2c5a066d11302d500662768609019a006421c88148d971c6429e86ca90134a7c22a450f86d649f200ec01d0a1e0e2e29e8ddd0046141c2f485e30bba0e2a401c0230a7a0d6c28347f782360fc23f6c305069a0be2110c53d044117ae506846d141d08862f582208a1f14f428742218bba08823f3c4ad1905) (ReplayFast.packedGroup 6 0x38340f085fd0c221e4c3788cad01ee0e942ce8405031e1e6c32f89af190e0fb60d183ec880b11fc228850c87db30446d643a5831e005c15082590bfa0074308879b0cbe0e944c38c3b1862068c2368761186d0e961d284a90b410e962fe801d0c221e542f881c1132a17f400e86110ea61e542f881c10f36197c6298ced08da32da150c18f002e17f44b78bdd0b22007425486290e79063e00b85fd003a0e9430887930f3a1bc4345818f080a2cfa0c7c3b3074a005c150859d0bfa0074308879d0d161e4c380879506622cfc70681e119ee31342c8860d0be207045dc818e8543005c62680170bfa007430887950be219fc0e08c7a830716443c08dad0f2e17143b782a10306464a1d2c01717c60e941d98bf0874b005c4438889110a054c2fe801d08da183c3cc879b0cda197c1d28bdd02060fb421dc7f11ace10060fe800287db005c5fa858f003a17f430787930de22cfc33d82af19e207621d2cdad0f2e16443c081830b8a12bc150919286bb18443c987710eca0c5e27288f1193d0bc62c6809c83f312a4250896a80870fec02140ed8886010e3988a990e4a0a9c21d40178bfa183400b804308d207e407682f10263166c47c83b3061a04c422a42f18c5a007417883ed117a354c2b940ed83f2010c2fe801d062e0ecc0764317803a18b417883ed117a349c35f42f188e234d2169c2d308e211bc61742d397fe11b460141f9808600740d9c4690bfa18443c986f11b2e32b2084c60d0ad9022e2c586ea8087005c00e860d0086022c23d83b30212166c22a88f9061a04c60988420821317f4076c61101da1e4a077c93d09422502076c5f11292390c58c408b8086005c076801d01162ccc2c3862d120a35fc486408b81de166c2fe801d0c221e7434587930e021a3c08187f103c21084432808b00521ef415d858706ba09cc19a8a5481df161c2fe801d0c5a2c9439e40438bfa007430887930de232b407b86ad002e010c42d85fd003a18443c986f1195a03dc70681e10fe234aa021c5fd01da007430887930de232b407b80171c1a07843f884f70c1a054c021885b021203bc3198029031f167432890f2821303b42fe801d0c221e4c3788cad01ee38340f087f109ee054c021885b0c721e6433687010c5a0424014818f1bb220f20c7d0cb14fd04262fe801d0c221e4c3788cad01ee38340f087f109ee054c021885b0c1a16745db86510fa103be5d284a51761010e70685fd0c221e4c3788cad00920b343c886fb0e021b9419a8317031e246c17880ef038e07e408480fc802f17f400e86110f2a18b42f88043118e005c0d986bd128a12442518b26836717f400e86110f261bc43168cad01ee15cc430868508de26342518c50802f00740768043118e11a42fe86110f2218b42f88589002e0e5c16582d3089a115422381b302161d4c1d284a314be22944e943a58bfa18443cc866d219624920d9c9370fca2b9a021c1b300860ecc2fe82ef9122384a0d9c04308f617f4076801d0c221e4c37887910c5a18342f8858909ca367c1cb81b30596113422a8447020614140858753061a0b14057905709460ae452f410b82060ca46e1845d06d5010e2fe80ed003a18443ce868b0c5a0e946b187530802010c0858a630ff60a22085c5fd0c221e7434587930de232b4429899b115a2afa021c40101da0e946b1801d0bfa18443c886fb0f3219b42ec87930e0200a447788bd0d0a039c3eb80f51046298c54182cd1c1a32cc1778d8d0216010a200c3a5003a1b6400e802908890e9600e83a508022cb458f80db164d1006076801d074a18b420085870bfa33bc19ec85310ae266a085c33d02160bc2200c5fd0c221e4c378879d0d1618b420285871a5233ba1d2c5fd0c221e4c378862d1a8210041d28d5312610e962fe8d9f03c2162431686110f261bc46a0840109ca1dc43b2870d117a0e94342890b0aa223943378b108db318b42fe85891b3e1f7c3a944458c5a162422287528a0b18b43a985fd0c221e442f88397116a0b4c49b84a315cd06ce656850503651496292893a8d771aec6078c568d7711bc61244458bfa18443c985f109ca22d46ad843d0d762ba424f8ae6874b22d459240ed81da1b641d2860d061a007442a847b0bfa18443c986f111da1ee4843846f08891ee642a847b0bfa18443c988ed11f21ee42378af512d2236c5eb48f98392359c3bc47b98bfa18443ca87930be2161c3dc88f91c86128c5ec48f992ce07044b547b98b0e18b43dc485590c203dc31685fd0c221e4c37885870e7a32b442a893891db1bc4578896519fe236c0f0884d179923a621883e8916f0ca422e40ed8db20e9407643978c5a13941cb845e81db007423d8d970bfa18443c986f10c5a17c40768cad0b1224e424c885589462bda404c62d11d91fe62c384988db30e9400e86d88263461492281308db325b42fe86938c5a15ce2c3873c88bb0b6412a9119045a198a222caf51516364c50043a587660e92006c00d0d250e961d288bd16b90e961d2801d0bfa183c081844508ba1fc40f0880888bb161c5ed87950be207045f34445803a17f4307879b0cbe040c22287f103c2338c57b8af5095a37d2222c62d0bfa161c6a68d50874b00742fe860f0f261dc43788765117a0e945e88bef0ff2139464f855103c22f6c38688f8874b00741d285fd0c5a161c6a8849f17d1)))) (q (q (ReplayFast.packedGroup 6 0x1ef634287bc8eef26cc4868777139d1ef638c8dd301391ee60c3800c8f2f0fb423784c28f1f25dc237898a8edf1e543c985f10382390c60b846f18a51546698855109310db60d3836c8e4b17c469884988b5b16442c985ad152d1bee37d847116051bee58e846f160d1be65b892948db3161c46b426592be207205cc5930b2229fa043c6d91141020e043808301720992054c08701511b9613d84168db30aec36c422d845a052a2e6c54f158d03762e680dc8d271a4c6ce46d9856e2a4a35fc9fd0a9e2f0208bc5fb022d1af607b835c8d7710c41f346af920a3544252892a8d27127c2528a1a8d0b164c2c889b88cdf161c37c45a78b4e1242280c5f30a01198e2378471116518a62e4850e8b5f23a420c45ad88e22a9a2d0d1190cc606b618e8197223102ae0d680ab017a452227ec4fd190502a605482908aa3128c2538c348a1f17cc672450ba51e31d2282c5a3191d13f663c84ad18c1115e6448c7d095a3192044c0890106115c44944518c7e114400544d99eba41cc175901885db05fc17644d5812636da1eec4d909aa0f741eb8e88851f0a3c79044d989aa42841ec8e9e89ab427474d83db217105a60b484de89a313b48a987ae895f11340e4834088bb00841e141719136224c43688190f9a05c444b44518842102a20fd07b114e39f2202c089083510060e4884287db30b4251898086bb0d743f8424d849a1362169c2d3074b129469642d38c720b4c27d8905094630d21aec1c90b36372c21080570006359c05380bf0cba44a2077c0ef095222c2150c2a10952128449642a19256128c552426b84d612a4250895c84d72e9c251895a840717ec6a584a3094226020fcc1f917b2128c4b3418f9292128c5954131933a128c63440eb9232128c51840698bf611b439d40178b222db2006c017172201a400b800d0766183423d81311146007445f869280d301a400b8b8a80d3005c00e80eb00d21e4c3b2818f193d03ae45f801d002e03ac006847b076617c4308879108aa11341cb85ed088e042c44682cf15c903ae00b801d001a11ec31688b90e7a17ec1798adc801b0a8400b83a5001a0a84135862d003a005c30a87930de218e42f880eb04060d6e20084a7093e253a123c1c90fe2360c07f810506b5080e08180290fe20784101849f15c210345a3420395be03f62068b4481d707243c986f10f2a359c432838d06d603dc2778d8303c20b943c7400d8542005c1d2835d0542005c316801d0c2a1e4c3c887950a1e00a40758153001a0fb2075c639093e2dec1018ce8801b1c04378840515c629d45a48cdb1c02213c12380eb0da603f419c800c880b22ec56f43ed96aa22ec56b435d854209ac00b801d06ba0e961d283ed080325442518b7887db127c253894f074b22f45ad435d8c7222541d286150f3a1a2c31c83ed06ba2dea1f6c5fb02060f9436d8b7503c213ca1d2c6150f261dc431c8b5316aa129c27284d511e2252a181c2b704d90a8600b826b060618b400e82a116b60b8c5e78572871b10046f14303802e18b400e8303071a2e0c2c4848b0e790e36236838d0b122dd2181c0170c5a007445c809c84d7005c104826a85430074032c62d00c909ae00e801704d60a845b4846d16c90a86316858b0a1509ae00e801704d618b404e86150b1620e43cd8b5116d2197c65b426b8c5a22f45ad8064841316bc6aa418f9bd624a2034c6110bf6239c36d40178412005c2fe801d167e184416688710f2603dc3788cff03c21fc400b801d031e17f4308879500d217c41d9841f0749063e0c780690412183423d8130831f063c46f801d0e561d4a034c26b002e063c59f85fd003a18443c986f10f3a1a2c3c886fb0e0201a45488d93140d09ae00b818f167e17f400e86110f261bc467f81e1059a21c407b8209005209ac3f8837284d7005c0c78209167e17f400e86110f2a0b3443880f70f261bc467f81e100520a843cd865f06060fb42cc826b0fe2007466a85ad130d0fb62c28ac11266068c3f88405105611c448043038bfa005c00e86110f261bc459f818f04120b3443880f70f36197c67f81e100521e5415087530606364c3178a3486072b0449987f1155221841f642a18be22a443f88bdd1b9207045f542098bfa007400b8b3f059a21c407b86ad002e063c1048b3f05420b3400e85fd10e203dc308879d0d1600a422889a5158a0c0c63f44518bfa0074308879b0cbe0bdc5608933094e068c4308c1109a10a862fe801d0c221e4c37887010f221bec3ce868b00d1082600b820917e909a630887930f2a1d9427e4209802e063c548801d05ee2cfa0c7c2a1002e2cfc0c782cd0bfa007447c846910e22474671418f802e063c150845d0bfa007459f82cd10e203dc43084af0d5a2cfc16685fd003a18443cd865f0f261c04438860d04121abc65a826908a22ef2104c5fd003a18443cd865f167e31ac104858f18fe1aec65b4209803a1d4c0db8cb5003a38340f084d3033a0b342fe86110f221bec2cf87bf0f0e0822257c01d0bfa18443c986f1134a253448f445d967e2fd42fe801d0c221e4c378894d140d0a8615085fd003a18443c986f1002e2cfc656844581ee1ab21d2c9870e3a2652150c2a1003a005c59f8e0d03c217f430887930de232b407b83a50b3a10143cd865f031e11144c38c3b05a611462538cb6888b0a8400e8017167e) (ReplayFast.packedGroup 6 0x6342ce83310ada08220c6c191007200740418d470c221e4c0c68dcd0be2237c0cacd4f093106360c6802883230ecc041418d83220aaa097c62d194d03162f887950ede07043c74083803a17c4062812f1a8e18443c980830e561cf41d2819c810700e42c288df01060652097c0c5007200746a386110f3219b40d4812f0e9617a439584330e7a0634150412f818a06a400e8d47035e04bc31687970e7906be6a386110f3217643c985f1194e18b4721873d0986264407a89ac835316140ca869f0e9506562c88587025f30c42378c08818b007430a8793032a03140d4812f1a561c92097c0390b0a237c041c50d010617a427884ef025d06a60ca801d0c2a1e643368d470b2206a4316836d013906a61b9872b1aa1065601c801d0c2a1e6433680c50e9617a46a3872b0866237c39d8195031b432c0fc40c5803a18543cc85d9018a31346198c4901ea302a062c049003a18543c987990cda0b9c2f88591018a390c6ff89ac818b16446a386150f221d043cc866d0b561e4c3788b3f18c626bc64b8c2903520ebc2548e110b9e0f7c23384650b8217140c680c483531bac4d7419d8aa213ea0cac2a1157606a20b8c62d18c504062c385911861034621f88d8809f0cbc1828218807300e445e804e81770ed4229405b8bd20404229404f807205f4024805b0696013c00e830501a216746a380bb1425034628685dd0bd2178c3b440bb9b9a17c469580ba80b700e40be804f00920074182847f102e0344157811700b634ac16b405b8b3a016c21941178f522dc417c40d186fe1a7c22640bb91be1262027c0390e9617a421984770c9e013c25b8cd7173206fa027c0390e9617a42868647022e012201cc60d033a034403780390c9e03442348b99096e135c0ca84de80730344234804902e2013c05d8039020606d417a85b8809f03442348049060a040c0da87bb009e04ca0b8c60d033a05c2037c37900de307a0b8c04901a211a40c3860d035e45e40d984ed03be05c43bc41b38c1a11a42b6881682e3198c0b841af80720c1431982d519f606bc1fe87ae81a318340ce80d100920cbc1828103036a1d9c0bc400b80160da412940d181a213b4219804901a214dc46f801d1b9a061c11040d18c1a06740248187003a237c69581b30f5233ec12b80d100621fb40a542d78be2373446f878280b7016c17d42b18c9e1372110cd2b0139077e16b81de841314242f18648836737346a3873a835f0c9c1a5851b06fe17740d741a98d961cea0cec59d178d045e182837a80df11bc62d40498092067403783b30c26005c00e85f10412126439e8793179e04b408b40bb8b3a18cc05d419d80de012400b801d0f7200a41108209013a11a41798ae1117a1faa0c5c4a50f05045e5ad861481770674879406f80de1ee42fe801d0be218443c986930352200c24c40a98b0e02a2056c117094a127c552406f803a01bc0d987b9009201bc00e818b015a02ec0cec19d055710cc0808de2831717f430787950eee17c446f80290d82045c0c58aa5093e33720c5c4a519b9045e55c81c1154d02b62f18432815316445d5406f803a17f43dc8b190e7e045a00bc587002d0126024800d01521ee402480ad02fa184c2f5806f11be2f3c66e40ad8bfa01bc05684690f72007430887930de2062c15885fd0c221e4c3788d9311be0a8455d873c831717f400e8d27022f2cfc364857280df02b4234804902fa1ee400e818b0c221e4c3cc866d022e0aac378801d00de0ac621985e91bdd02b6024800d015a02a6196859d086617a427784f1015101960328b3e8557279448788db13dd02a637180a9025d045e4e78b3f11ee2762056c01d0f7202b42fe860f0f2601bc37888df022e16f41508abb013905f62b08b16815b237c2f886150f261bc40be80ad055616f453b892711b629ba155ca53126a202459f417d936a27a4487880913dd04be23f838e815b1bc42f880ad0b7a2b0449788db154d02b64a18b130127390c59f406f8bfa237c38c88030e790126024859d0c1a2f1a024c7b9055605f4157801d0be2012423881b7090e01bc6ab8b5880df11c424381b70b5a1d4a024c7b900920aac0be80ad055e0074037812f14e62da44a881e501263b52097c5fd0c221e4c3788d9319aa1eb2037c06f025e2b82155c01d0f72237c1588049055618dc35742b1803a0aac02487b90b260ac23bbc5fd19e6364a155c7b905550ac630a91430b7905f602487b9003a0ac446f817d0d5e1ddc3d6c7ad08e206dc243875314d91eb64978a73154e12a43a9862f15711dde15b81e51fd91abe30a87930de216f43bb8e030d5e02723bbc92f14e62a9c2548e031b1505f600e85f11a4e0aac0be82b714b211c453042b18f72012400e84690c2a1e4c37882b111be16f431bc77708d218543c986f10b7a1e6433685c50f5a18dc357c5eb0bfa1aba3d6c469013a17046e98235024e332a3bbc7b9158516f60f28d930bd61702158c4690557007408bca651a4e1b2404e406f8b222c4a024c0490f721a1438c801d00de18bc0db8e0308e228c2037c09d0ea627a423889e2809300743dc84690f7a045c093801d0c2a1e6433687930d0a1c6400683590c1a17c43df856d0a221ddc3d685c1013a384c02485bd1996171406b806f056219c46d491a103ae0aac6c847bf803a1a1438c8e0901391dde4ea86c90eed)) (q (ReplayFast.packedGroup 6 0x98c369435f814a0cc43d38177033e0d7a2decb710c3516b66dc81ab054916ae2c385911811053e81a9069045e3a6a055c0ab029d063630887950be21cf4207818c8aef15dc4ed45a7871607fa083c107068115ce4d085728aef15cc6f989a114cd15ce5228df3158d114601080050c661ad403b80bf22b611422a9c01d0b8915463028c408a3712d468b873c8a1f181c18382fc87bf18141ef436189da157c302915906c1083615b820c8a13007470640b183da02c4370912b0d2e12342ea8410841b0794136820d1b610ee61dc85088a1b17cc2fa8b088a17163c1524509940a0adc5474229961a10345d1421383fa07ec01b4007838a08a4003829d0425095e3218420842b07140038229042908c612b823115f6079454744fb844e0a620a4c14908a513d63e7866689e3142c62f44df8b1e169a26ec83f0e850f462fa81e507a1136e2ad85c483d307a44f844d783c20b7225bc5f507a112ae0f084679b0600e2232c1e10d8e00e21a7d289069d0a1e14382c48897112c4dd82b91401112e15d8916810737dc0414431972a0b92215c44b07d10f7e2af862287730aec15c89be876b0dec1bc874a874b0954089439f86f6040c1c6438f88fa44f21bdc59d09e207ec28643798bd21ecc1a043758c5e10aa1a1c47b06850dce218841886db181c16b4369894631ca0b1c16309e237e20b1c8d106d6058a1b2c24700710c962fd8b1e851b1514146431f8b262e5c6ba42fb948215a47f842f9858a00442b78ff085eb153c49042f3a48a16ba08bc34b022e182417e42d78c964352169cb3f03da2cfc0f989c0853f04ec6f6428d834e15dc07a427d82aa101a134c1f3017717cc05d425789ee1bf2110c6bb0289077e2c785c483570034050c54b014102ee24887030a1d02860a082211c3a05040da80a107660502050c14116620504197860d09ee028412b88bd1ab602ec2ef85e50bd217b4064923f072a2aba050c22103be1e4c3b2814102ae0cbc0d581e104ae0284001845322f208944084257820605020efc6150c2217f40ef41ab993e2cfc17b81aa844308842348d650281088603481e11c0e0882129c0350f91088603481e104ae1852101c20100d1077e5c2846d16ed06a623f876319550506006854b0281051e34884770e96030426f8325230a106a0a0c141028e094c2c4862d110208820a0c141028e1624316864f0352134c0ef85890c5a088444682030bfa352c251895683bf1b6c0ef41a98352094e0a386db0b1218b40efc18f0e79051e0a082530b3e26bc0a386ab190e163c25381de828f35f45e48147190e1844253827c828f1f140a3813b18f5094e27b8b3f1ac60bdc6fe89c0835306a46888e0c83530bdc53d40eb81d6129c6a4414189ee152c12981410352050456d85fd0086078430882578f2608663b28c9f167d06a62a989ce8283010c0f08595101a1e842ca804303c206a40ce4043807205040218c448283010c01c81410072010c14680190b22317c2fd86010e7906be1088b348087010c2c782191631010e02184a1095226620d4c4a91291010e14681a9003206bc14680190b2a0c3c2f882f709e6059413481f5073e1cac39e87a30bf615e44c888c118c6315407c8042835f16540d742038c22139416941a983520a3400c8257095209ac10189af19ea277a0d4c28d0032165457780ef0351080e1d08d2b059e130c10182810181095e2ca8dfd0032373412b41a98c6206a2146c069001909a62f882690b92171c654427d906a1e4a0efc8bf0e561cf20b2c8290b8e1744438411389ea077a070c0e10225031e251816480ab015406342098bea0a7a073c58701cd03ce0bc80f31b7d06ce2ed828c83572a1413e8aca83070adc3994069803a06cc01c81ab00d208240c18a25103e31320c1c67f02a60d6416b880b100e28fc0c1846d145d060e25281830c290b5e0f682d709ca1f1a16bcc8718c6036c63d4209988a18046408d29041101a60d581b300720b5c6958a25100628fc33f806885af00e416b8dfd0cfe1ff216bcd2b188a180464082098cfe08220d5c3b303550b4e3c988cd0f2106ae0d582530365095e6bb873c84a7163c6fe8a251006248c254822190520dd404e41ab8072291c1d98039188a19fc30081ab16fa3372034c069145d08666fe8a24841301a462f41b380722cec4ee8b190aa606cc1048b33094a054c423884b06b21edc591861108da060e3cc879b0cda197c0c14209836600e459d89dd1632193c0dc8b3f0f6e154c4ef8cd907421e4c586874f1646136c255889883f3193c3e8834b0dca1ea20dfc069164506ce58c8949095200e459d859513ba154c0d7c6c903531edc39e419d8bb618a439e41698fc61ea2097c54b0ab226fa062c2b70b8902b608d8454811327145238d0113b900e60418825010605f401c4049883e022201cc01d11be00e4097804908d235943cb8203018a1842024c5f109221cf489585cb0bf628bc55b848d164500e646f801d0c2a1e4c3ca86f10072373404e80ad08f60ecc22a826b033a03ba01cc01d009200e404184ed11be18cc16a87af088e1cac04e850d0c86191c0b4802905a505a623d8455020604140b481f90542080c18f82b91ad1067607b8364832302fc38583b8831b16445554083831a22f404140ad8be202745db8b25015a36c4349418d8c1a00e404181910ca2) (q (ReplayFast.packedGroup 6 0xf9e316887501ee01bc234801d062e078414a858707ab0934591429588da17ec2188b32842711242238213062d045e18281168283115407b8165164501be0a083b300dd05061f6814109ee01bc234801d0c1a17c420b85fb08de18443c987910eca0a544d78397193e0b2c0f0804312fe051622685e50bbe11540a3814510e644743e7805507ce0f542b44295894631ec251801d0bf618443c98765193e0784021846908aa11bc2138147052a2c12213c4690bf6115400e86110f26113422385f10f220e5c16584e502162cac71988cd13f1105e1f68469003a105c27284270946352c59b86110f261e4422684550bda2c6c17b88cd155a042c5d7442787da24fc719891487db01bc213842d13162634250810d07d910b625484a3185a0434628442780de11a42fd84270086078422a80f7113a03bc4288cd8884f04344484417931e128c629440f8c7213ca037c881117a01ba178c8810e5600746d782f116fd0f3643a830085630ac44f443b9881a2efa0aacded02aa49a21d8cb3f003a327a1d3c2cd0d4e32b21c6c2bb0546163c26386e886d317cc359427d84fa1d821b0c0190c210d2e00e8610807b161c2a3803c8643163c2a683a10a0509261248868863717d431382dd096a0abc0f086891b8a0a4218bc84d00710bee303912685f3157c89342c783c203dc3f88038856327840d1890e818b17fc06240338066094a0f3c1c90875058e0e48162832f1ae431f86410c7a36ec2d382850dfe065c379820503ce373a137c59304dd09ce2528be083f30dec1c641b983720d2c0fc841705620b1a12bc305212109362f8851a8497162418b42498abe0d848a8859d1bb905864328038829b173c0a6415f8bea103c0f288ae82b3354c03240918bfe15243e0408f87f6162c09d8159064249a40c086f50dde1bdc2f3912f243218ec86c849b0e6e059c2e98441088609241258091011e15fc217873482b709342cb81f3057209cc2fa815f05ca056c0b08d9882bf1a1c37884b50e26057c144424d83e6165c2fa86e10cea082c895871705ca0b7c14485d102ba12d20a3c477028e095c6b8918504990bd615b81e510ee1232149cf1f0c3e3caa130c1e106c908c60f682bb0482009c3674133826629e20f8c4e50a0107a62af85dc805b163c2f98490803700b400d87e903fd079e14185cf106d07162548599092106766f589c7136a07cc4f5418583d6291c56481e5167505de2bb8ff6826707a45c4412f97fa32240d189b0822337e40e4805a821b0d742cd847b020a2cdc47c80e98842029c66f841881b7007406d40df866202940bb8260818b0ec4275851e816319545c740af8b1e0f6428140898bea109a039c01d01bd00f62d182bb01d1004e01e80730162022400982f7015a163c05785c90efe13fa057c58f0cf502b615c82b7139501ce10080b10112004c2c7803d00e6381c52b82bb05f222f44928a5f09460672039c4f3136500f60f580138162022410082c5077202bc062856f002602b418682e700e63ea408c81211e163d1c725803d0bf611b4308879d0d160d8c0608bee807b00f41e481110a5619dc544807080e702c404480c50ade004c1dc8072815b0ee410082c51fc601ce11883630e261c5437887950c22172c2fd886101ee0b8458f4013818a15bc2b480af077202240588201058a02b409780731c9604cc7a383c9079a19cc28c867103de043400983a71fcd04ce0208fe680e701cc0f389bf03e2275a039c07301aa39ca039c3c90a2204cc0c280731c4639dc738852904ea116c72b86a10d4607148bb872d0636086a039c511079a01cc33881ef052614a483382751eb10a4e7a482752015061628885270a5a39dc0399010826739cc1e48511079a01cc33881ef030a04cc296900c830b10b413a870f1ea504ce1e686730a3219c40f790611eaa220c086412f833e11a410082e70bfa0c343088fe302661e6411880f70cda04ac8658a62815b0ee41629055015e11a405640c587720224162906c815f0ee405880891ac60c42044c0b11976004400c830d025e0b142a583b91b66152c00c855913d6164c05784b50d0e0222057c2011fc622f405784a3146502c605880c50b9a270a062c2c5010e08042bb82f91fc60c340588d6d10d603143d28cbb096a438c16e81850d1619d434382430d7e0454144827305ca0b54199815b063a0cac17a89a6818b0da42a780c5117a2482062c4a3146d02c61628201010e15dc17c82fb10d632ec0628623010e0b143108ad3010e0b147f1830d01622bf436184cc816329442428fef098a0b9c1e485110c52128c23a874922ee2ca436180b10d9e0a4c11e46298bc622f44a345e38d86178a311c087040215dc16282f910d632ec310836986d222f44d346219ada1e0a062c2c50402021c2bb82f91ada21ac65d8623092a18843368ac7018a2912311c8bd132d18861628201010e15dc6b6886b197612542be81850cda432c533461b8b0e164c560418594122bf41518bf680570614015460188ae06ac27843358be61e320bbc1770486328a18cd2690dde4864167833104c2076412182af063220c409a819f0d61098e19a82628bc71df486545dd8c0a18822edc5870e8d173e2f1859d0b9e141a176c2ed068d173e2e785e5000a46b435a45cf8b3a10821afc5910a61098e1af80f724d21bbc37892190e26) (ReplayFast.packedGroup 6 0x132a130c6fb1666031c3cd865f04c2219404b8d530995098637d8b33018e1e4c2f8853704b620ec2c98499093e1f544e9415996661bec0ac825b94ba036c52f4159803221940ac41bf818e1e4c2f884990c5e020a063c019018d06ee0df8aa282fb00642388310811f09342e385d1241d0026004808e81cb002489240cb80121cd2011c17d09da1584461826f04b6141c32183df04c2006401182e3051a087400782cb077a10242979195055203941a680cb253e06ec09440e58c8e190c1bf838119ae039432942cb8ac213b41f542a9810e0a1c828903d20a6416c77284130af6312a146c56109da18242da426f89da15840be860911860b5417f821d03fe11fc2c042618ac2422a11ec683152a0aec4e2423183da285a10dd079079e4202107c11f083d072e1bc844c836715a41da856a820332f40cd40fd83ca040206fc1b506e1024667f80fc80db037c38883e4807b28e40368c7d007a30640708c751656020c5c082cd03da153c3348c7a810701b463e803d1832020c1c78bec81072cac0418c79012231d42718a390a9e163c20882bb0efd02460368c7d007a038460c4083807a3064036878b18f901b6595803d183201b407b886080db020c00e82e50d0e1e7403640838106346c55e40838106156451c4083810631d401e8c1911aa0dec1bc8caa810716cc0d98a3880db352c308403d807a28e41188c7d0aba18543c9876500da31d459581ed193e31ea036ca39046231f42ae803d0c2a1e4c378806d0106078467f8b2a810708c41b28c7c80db08c463e83c9039601b42b6808280db28e41188c7d0aba00f430a87930de22cac0f0840d1776072c63c8b81022e2fb415d8009147208c463e855d007a18543cc926b047a083c120806d0f261bc420685f90f221d042ec88cf15022e3433585d50bae06041a492e318aa0ea4048842f227d072e5c086090a2208c463e81cb04de0d920e5cbed165628e415d823118fa157401e86150f3a1a2c3cc926b0f261bc4420926f0302098401dc23d081a072c15483490076086a137c1e1147208c463e855d007a18543c986f1060a2cac20682fd177508c62408231147201cc5f682bb051a2e04165864b03d231d4595826f03da1b441908bbb09a630e2165ca3900e62fb415d803d165641a41188c6f1472156c0398bed007a4a2419d84bf1c0642dc85c838d0abe31d2146c03d0612421a138c32b184508c662a8c79051a31ea057c03919a21004233403d807a31f42378c54807b11a451c803d18ea15540398bed015e2caa01eca3908d201cc5f68231170231542358c6f0c9607a463c803d18f508c66f08c6f08d63152057c2bb03da02bc118426f96560b9c1378481059a0d6427b8abd03e628e416282010a9a280c17a80af1fdd09be0d58c7c80ff164c0d1807e82cf0e441cc853a82c30b2c445415d8a9e3092077c6071a29020607b80de80ff383c6c4407d803a35ac077806480f72bfc3558aee8013059c3c983c311fe01f400e80090ee61e5406340098c5a01f40048359001a17c4040807b00fe161c47585830b92175440583610f261e7434786f10d1609bc416884b05c2210424c82df02ba07840b087dc80f318b43fc400980fa00241a5807d0bf62312004c88f00f209c43c988ff065a01f405087710d2a020403d807f0c5a161c2c1801d0b9223ac004864f11ba1d6c45588650a821f72004c009106d09c603e80a10f260fb4475877100fe02042c3858309c201f425586f10d1e09c41f3881284e301ec03f827087db01f405087930de21a3c03d807f10c623844138593167e32b4163827087cf33fc4074079911e1e4c03c83c38b1e1dc4398807d167e37f43ff40798f2623ac47f87710e021bc403e8079010201fc2c3872f0b0623d42ea884b10161a6c246887d105a18cc16a87a904aa09161bc87ae82cf01f400e80c780de185203ec0c711ba09143ee88d3094601f4040807b118a10fc24e87570cca11140b340c7848a1f741e1807d010201ec469888f0346031c21f88c484bb17cc3b5424587860ecc1228029048a01ec03f888f105a21f41f3884a848b219446e88ab00fa020403d88d3118a1d6c39c8406801300246dd863304ba09121f3c69b0e0a082c13743d588f201ca1e1c385120d0ed623e8072870b120403942f789ee183400941bf8b2e06ac00c82f7166606fc24f8b2a837f2cac31781be864b0fe40c542cba5720a6214ac2e5104105be0b7803684b312d43a18687059e0b944fe81e5150d08b66ef88650d89088e3f08c6482e33a7481b822f20d505be0e981d1045a448a0b2c6d5086e1b7c2b19104828b2b545754073861601ca082c223078502262c9808882030adc26a40738c9a0e12037c165030e05940378469003a01cc0b88105062e07840a0810107a9050647c83b301d104160828587178904160378469003a0502039c06f020a1cac039410588de00340b284690c1a0414241810d8b5623e43ac4105820a096465083b511bd04160b7844d0bda04340a240e9966e0d742cd810501d105960378469003a21d407b8325167e05941f3846d0bf60a5443881e105960b3c18b8bbf18fe2cdc085859715810f9e03780f7003a059431a84690b1e31740808a2d11f2057c559432590ea03dc037801d0c5a0c942c4873d02ca1eda192c3e70c5a21d407b806f003a161c39e81650649))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c1628dc6827f2f541c2803a822b00f4251849f12fe0ecc60f410d8c6609c2012cb0d004a2f54323863f02ba3094321883715460564086815d184a166c60585f519fe44ac38e803c821b191c31f815d184a190c41b8aa30572166c6058c290bea16140db8b63142e0794086818305aa06542eb803d094243940ee84b7027e04520aec15d154600945ea818b0bc5065615a86470b0a0c5416f83330dea368418e418b8a9e285a0aec59f036e302c50b82a301fb128401e4025804a30a2028c54f1001009601d830b0c8600ec0128c2507be309c0288547142d0096012803b04ce14f40dd8a16804b062c50b81950a8e2e8407e80250b3a057207ec59b02b9009654f802516be2c2c6c986f5041600ec0398c0701fa25ec23c8028832b062c01d853d0616133a0c5c19500a3166c32386430c7e20dc50b803b00e616140db8b0d1546302c2fa82b7031601420caca17004a30945868d8716c5009650b81950b3a143461286470076167c42c853d060e01cc23486430b0a06dc0dc81db1812009460d41db8076216429e850f174606ee4008b0c83730f5401d4195942e00ec287810d98522c345d1820d1545014623c8c1e807730ac2f881b7003a00ec11f805109321d4c3c980c717210146615805100760654612847b021906560db81818356031c1b4879280772c34615803b041e309201dc195185601445868639003a30a40dc800d17aa0b9c06387930f321e7450b86f124d619b434582bb108249bc2df8067030200ec23281b0837304ac5b180c7142e1e4c37881b903c2079401c8865154506e60dc8228832b25fc05cc4a3007901460dd81db00a2149443283ba80a3065461281db037630ac00e80b910ca00e4028806f03c207ec6b583790d1902e6615801d032a30940dd848706ba03dc03780b91ad5076e0ca8c25037630ac12080c70f261e54378824b04a2121c0ed835d01ee056417242518c7217c401482610392094402d80971b06219c5df42618072219c33042518392016c6c181e1081a2e72125c1bb07a62cca120c195184a30ac00e8b63161a04ae70682c7025506ee6158241003a17c40db8759093206ea120c195184a30ac2f881b7047e09045b080c70f261bc424c85ab03ce03dc05c829484832cfc00e81b70ea63834095891d0b5508fe00e85f1036e161c03c81bb8e7a1e4c2fe80c716c5065661581b70356031c3c98369032a30ac0dd81ab018e1e4c3b88765003a307c61484a7049625fa0cacc2b0356031c3c984f70be206dc2308194841f38cc50b41db8eda2a720acc1e5142d04462b68110814f126431a862d014e2cfa048c7930de21e542f881590e3a0242054c821081a02a20bbc20102ed07363178848838b17c447d80c683230a1403440f3865e03cc621418f804615b20c4c591011d05f64108ce30db1056667f840d168504f63788631081a23ca073c3b9166502e60f08246804b0c9401240ad859a17f428481e10072007414087f0814f006404740978c5e1b9a032c59303ca0b7202bc44704a100de10782c28047182401b805704be05a430680230b36029c06387930de20194276846703c20b9407b835d0047008c01b84ed08ce078402b825f00ca031c00c8b310f3219b42c9808f0986227415b84da80af00dc31984ed0c120b542f78057021e022c1bc405789da119c0f080650032015c04b83b311be0a84047409780ae00dc03284ed08ce078400c8097005234aa02bc023006e18cc276860905aa17bc233859b00ad029e3e883b30ca1015e31986090842015c0ff821d03222cc4053409791be023a045c1fb0749020e2e7808c806f019427680c70f261bc423381e1006e022c17280f706ba031c3c986f103c2103400c80b90105022e03280c70f261bc4276846703c2103401b8097003207240ed887910de1f2c037808a812f13b423381fb006e078403280c70f261bc41bc80ad0c56173c06387930de2103413580a90032093201bc03706622194276846700ca031c3c986f103c210343cc866d0152025c1cf40ad89da18243c485ee812f006c1578552806f025c0e48065018e1e4c37884ed08ce078404b91510e3e1e2466880370d02087430484ed08a6179427a9128812f01bc03280c70f261bc4276846703c2103405c85c107662eda011c06509da031c3c986f100320b8c2318585004622f423381e1081a020e135808e8047118c32384ed025a119c01185610c120b5468284d1224214cc45e923f07f9019603282e3025a237c0378019167e18b40418a5b0dd622f4492408380ca031c00c86b701060c140114083967e18b417180c70f2a17c457981c5117a24e2032c4ed08ce031c3cc866d0032019404180ad012e13b43d981fb08f612ba056c06516462c3458c8aff13ba11bc2c88d7e812f29a42c980ad0b89020e063879b0cbe019437d8b330f2a17c404b807b02b2164c05686c902fa0f4c248407b84de2cca032c35909da119c0f080c70f3219b493587930e9e1e4400c85f104c2193c032859d011a05343648b3f10420004591884713ba2c34041807b163217ec11f824101ce10fc1fd90d9053a073415e813d190a1d3c34a8d5f082a06241ce83a3019501960c7806f00c9063e276846704c2078406387930d1e2cfc0c781b913ba29a41818aee80cb00640324261818e1e6c32f8b330df6098404b826f964a) (ReplayFast.packedGroup 6 0xd4483a8ff503da0a9203ec03d0c5e0d6c24f8d53067a03ac104813080f707841a8862f00f641d428584b680f70d5c02ac35120ea3e6c80c88051b6a04ec0a24049805e11f402487f71c9901260178e4d0236046423e807301ee038400d853d0ac622042d784b9007a18bc2c2859f0402012402f8b3f030a339c3fd8fac809312dc36b819c805f015445e8049007a006c23f8861089a03dc21e802f0b0a166c2cf807b132e32ec31784b10f4612d4248865b24321a1c03e80ab010a0b9409981f309f21f6455a4085817609a404281330c062ad2055cb33128e2bb46f88b20810b1e8c05d826902662b3c166839680fb324459c89a717822054563407b807a18bc03e402f90c203dc02a8049003600bc042807b1b4a122c00e887080f7021400d8055005e06ac430841907e6012423f844d087a03dc01e849f00f6180424b87512256336a03dc02f007a127c042886100f603dc317801b003a04ac06d8a7102be279a042c02f00aa2ccc45e8d530be201ec20c83f308fe113421e803d00be06942c9825a805f2d0401788bd00aa265c430807b08320fcc23f844d087a03dc01e8573010a206c24b408580aa115a017c8bd005d01ee20e81a906f611fc226843d10c203dc02a88bd009200f4317801b00f606ac45f806f003a0cf45c5873b0f6a208203dccbb007a18bc1118997193619bc64a84e521d601665a082cf1795015645e84770182016402a837b02290156024801b037a0d4418685ad20e5012645e804908ee030408a8873116e0152024c03d0c5e006c02485850b3601ec03ec1ab00de007419e809c80f7265c00d80490b36161401e862f08fe113465d843d092232545a08c6519362e4c27287d8809300f4317841d0092265c22b802f08fe21840d4844d116e10f420c83f3092e196c4358cbb0961012600d88bf035617c420e803d0c5e01bc00e860f0f2a00bc19e8861035222dc6b18490805f11fc017401b88fe22f4017801b040211342f685e90bca177c430804900b2087408984f5083610948b4840307fa004c67d917880b32cdc1b580550809012600d847f117a00bc01b864301e2004c5208569060a05dc0378256806f11fc45e82f30841006e23f88bd005e113459b88610b3e006c20c85af0cba046c064853510c211fc1108b37089a17b408581b306a5006e23f859f083a1de422685ed0bd217942ef821d09ea1062007c00f0212006c1e38053027e00340ff832d0fd2014c1a081cb023a114a007c7b90212006c00780530156078409f8025006200d40e881d303f6155c03b80bd017e1cac32e814b2252049469588df011e17dc39e402f91f203a200dc13f003602ac1ae802522520f8401b4017803a18543c986f119c606dc30985eb002e1cf200dc0ab0212078400d86ad01ee01bc03e401b801a04fc00e810903c2183400d84ef117e18443c9879b0de2197c02488c30ada114427788c3088e00bc01a802508a6072c234811f083e148c3c4807a8093006c8a88108803704fc00e8059015604240f08025117e18443c987950de203740fd801b0092444c06181f8809312e401e85f11ade017c67f871d16dd006e19680ff06d6443c00d9113010a012206ec01d01b901660558109027e07f402c801d0d5a037601e8d2b0c5e22fc0c640ab827e02ac00681b50206055c0fc40ab801a0cbc0b58109076606d408180290716037438f80aa82d704fc08481e1004a0ecc432816b005205f45998e0d170905f60be8dcd08e2062c04e417d82fa11c430d4109827e00e436381091bed06de2e585fd05be2b9209fc00d0142183409f81b700222e2c0c28e0c827f04fc050860d097213c4008856f217904fe1d9864f065a06dc050801d17160b342fe8e0d10e2078407b813f008506de0508b3a83631514012407b80be01ea036c06d063106562cb833e831312a40c1c01d0311050623d814082bb007418b8ccd0fe1056e0458244804f07b40134159848e010a0a3c1fd03f616743e286a5068504fe86f927c822b051c060410d8b46324a01dc5051915009608a8c2702b2009401d824900762c340ac8a17027e192c01281b7184a2d8c23c807317aa20bc2d4810d0e9a25fc0ad8aa282b3056409f836d0075056608a8c2700760c1c50b8b0d02b230945ea81ed02ba14f42c782bb004e13320aec03b05f604fa0acc03b027e181c17c413f961a045409f803b02b20e145e9413f827e00ec0ae863d01e1057609f803b02ba21640c1415d82ba060e0ac8bd482bb307c01d8a170a7a0574612813f004a06dc326850f21e20a8c25384bb100225f20aec03b02ba04fa0acc115184e04fc01d815902bb157c24080ee82b3056450b8c250b1e0aec013854f09990566012803b03c221a40c1406d81ee01b209fc03b070a2f545868b63059a307c0db815912fe057409f8d130317127c01e413f983e2c340ac897f02ba04fc0c1c231184904fe5b182cd183e04fc012803b036e21a42af84ed03c2344c2528df9181505762c8875910ca302a0acc1590b0e30a20acc5f5036e383c38982ad142d04fe6138115961a30a42c3813f16c604540db87850bb2148450b413f985213a409f81150a22009401d81b7161a17d450b81b10a8e161c03c85db096a1df412186870b7e0abc15d8bd5065a143c14881e1045104fe09f8aa305720d6408a8511036e16c40d88a170a8e)) (q (ReplayFast.packedGroup 6 0x8c01e800b0006003c05781e1002a0034306802f018e1e4c37880e70f2a17c40548096801f003439580151102002c06387930de2000c00e815900de02740f0800e801b002c08b800c801f012435e82948017003400a8003003a1834007801b007207840218037003201bc3058d330f261bc400b800b0f1200ac1bd805b06f217ba01bc003001e006c01c804303c2005400e8037005201bc30a8091003100de0218bcf0006003c00d803903c2005469588df006d010e001800f002a0074096856100de010c17884b908fe430a021c8bd001d006600e8d330f3219b459f8019034e2c5201bc01d0e7a023c36440199b0a1e02006c60d002a00340018651006e006402680430b3a00e40f080c70f2617c409e80a70e9a0992026c59d0c1a194400680c70f261bc43ca85f110ca00f401c81e10fa2025c07340198032161c5fd4019802a161c643800d018e1e743458019108200dc02681a30fe501362c8858710ca3132024c03903c202a201bc23d02da01240064015802a00da024c0c70f3219b42a94037800600e40f08019007a1cac01b83b311fa01342c8804919d62b92024c591009101365b78c4d0bfa20ca01bc003007a00e40f08019018e1e4c3b88023006e013459f83c11679013601e85910e561284024c01d049900de06387930ee21bc46268b191892103403384c1175a0aec12187a917bd009e1ee8024802b000c00d8043001d000e00a806f0006317c2fd82ef1925005600c800319260ecc01b813f171600543c9874f0036000c0138c44806f000c1d98c81007a127c6498587037d009e03e8c5e803300dc00c84c5004e00a400e85f11006293c4e289230b1a20242a087930bfa031c4f94037949e00dc00780c70f3219b4013808500e600942278a4c806f293c00e80190be2006c03786150f2628942528078804f02144ee8027001e031c3c986f1006e27fa013c04913ba009c00c801b003a00e430a81e10f261e6c6b586f10e9e197c01e840d122209f44fb404993ba009c00c84c508d211c42368025062e006c00e81e10e32023c00d85911431009e45e8027007207844ee8019001e031c3c986f1081a27d42528182804f183400d80488033006404280270087006c3068054804f013400c80c70f2617c40138093139d009e013804303c2021400c80c70f261bc43ca85f105be0b942e880f70a7e28743f7927d08f6084c01e8685039901360138922806f10340f0815d0071006600c8027876628fa00cc019001a27740268027003600dc0344027804a04242ab80268033003400c80850106051c03440858006291a026c0bb027d00de0f08037015a06244874037939e02b44f2401980062ccc00c8a3a804f078470689f2803302b44f440038be2000c0d580c70f2a081c01e40038032028406387930eca152c001806903c2327c6264019835600640018c4c8033000c58c84e50032000c5d680c70f261e440018da31199006605e8003001a031c00c854b0f261d9464f81e10c2e009c3cc85d90f2200f402684e50c5a152c00185f1186622a458c8d39189210fc0f1845f01ea168c16880c501c9009e021800d021e0b543198609006e009c5ef4037829217ba013c3a50086043c063879d0d160ca40838341013e05e40cf884114490066001800d018e1e4c59f80271445000e05e80370b3e06ac0018421014a030a001c0bd10ca02f401b83290356043c06080c70f26167c00181e10a7203dc6e5845308421124051816e800702f42cf80370c660ca40d582d5021e006c00c84f70c1a0a640bd80a304aa0d04001844d023a0dac01287b1023e0dcc04240c38b3e0b54194842104f20c8c0d683fd0b42114a042c567043500de01b8dcd030100de06081ab018e1e4c37880c3081a07b438080bd006e00f43c884a301a202140d580c70f26030438086f1017a00dc4c840d1807a128c272891e8187030406181ed017a21946e680d913f6162406840d9807a128c48840d1838a06aa061c1ab003203040378dcd081e24c2001c41d000503060d580c70f261d941d881e10ee22cfc2c480bd09ca1c342f885891292073401e40bd85ee028406387930eca006405e81eb193d02f617b80a1060a0b4c17b80a109ee183400c82011fee15bc05dc01b040502ae1598728810b17ec068404f838200f2005c3b3065e18cc31f863d007a021400581d9052206d40278383070e4854391819b081605cc08d84bc801706d41b8832f010a06d405580a50bca0ecc00580d90d69002e927800b02520efc185819108ad02ae31f863317ca36ec0ba4085865e06d4042863d036a18cc1d9832f02a60d640278383242a4564079819b014a09fc20580ab068e0bb41be836f077e0e6c90891bb00c22d3c1a240ab836a18cc197863d0706013c1c3811b24aa05ca042c285032e05d2005cd79001502062fa87a280fb00f4278809480f7167419482d503f6095456887a90df101ce08782d50c66056a02fc2c307d2009202ac18f02c501260078023022100de206926903c20202017c1110037006c017847d0f86177c726864b0ef6048a00dc02f0dba00bc23e80730f86111c2f6843d1c9a038400d8049076e07dc02a810b006d015603e803d0c5e03dc3aa805500be13c427e85f5066a138c26f88cb03da27ca02ac07d097200f403d8085044a0152042c351097202146da9074810b) (q (ReplayFast.packedGroup 6 0x46012803d0126045400980150572005c008862f0006016c0748039019a1cca00bc01301d6003c00a862f0bea150c24a4013802218bc00480e9017a004c01b80170f0a19b404385c4802700440098543002f006c001853d036237ec05140138e2e03a405e80030c5e12542fa802f0512068c0a08b328023004402a80bd0942000c00a800f00b6244c0f0840d0dea082c15c826d00310046032800e8007005c00185f30012013402d85950022004c02480a50159004e0088039001202f4001801700b6165404280250be6004c00a80350142015400780590f4612643a182dd004600a407d80f9225e1c4c0f1843d007a0cdc08880c10165004e12f8012802322f400180bb005a003c015803d01ba005c037862f0022000c04880810b4a1d04026804901162daa016c017000602bc02d402b8012043c00783b30142005c04d8025000617cc05e84b509621a2c343865700723844042805b00aa02bc16e8029015604440f181f5067200f41fa8414802f00b400783b3004a03a4050800300aa0164024801900da005c00a40118022003c001801900a201a2008c01101d20152008c009002600d40508011017a000c04d800f0076000c2f980a1092244ac0794029896a1a24248912b02aa1aa2012c00900cd008e16784dc8023004c011801b0021008e0118025001200d4050859f017a000c007802b005200f2015c0bd0012010c04e858f063500a614f92190669009600480350142006c05e8063001e008c033804d0072036c01283370672000c2c7825d0afa1a2c34381e303ea044470880ca8047002401a8054802f062c0ca40138026002601e8029002e008c1d980bd0032003c3278445010a00e4034805500a20024001814d00b500a600b80230032003c2228633011a000c272877500d1008e00a8029008a005c011860902d202f43178445001e17d404980a68047003c04980bd0c5e005c222802280530ecc00b402387a200aa00bc04d0052008c01e80dd002e028400780490bea022c24f80e7060204d409d809301be00e2014c01700a9008e00d803d002e008c00c806f01ba028400785f50f46016c89783fb1abe013200bc113008a0c9c00b800f0112025401e8097003217d401480bd015200c436380030122139408580e521d500c606e80970032006c01480bd03c200c402b80030122042467380c50602027a02bc01b0b3e10741ae807b00ae0daa04ac0450052005c044801b012e0064007825f017a0c3c1f983e1012a0e242238b371b9600f407b811d01ba1d7c07686c703c203fe2c384b681db00642fa80030122045c3d181a503ea15e4076409587e6011401480170112167c20e8019017a0c9c31980950cba03fc36380030e12090c16d836702f503fe0148031221e0d0407f8452822f17d404884911a86069204ac59f0f0d022601180970032003c2fa8029017a1e8c897804d00b600f406e8094802f00a405e8113001e005400b8069012e022208ac5f5001d044e01e830501ba12e484440458b62061c022803d01ba12e485f4065802a01a4032805482230afc0d08362821f00d400940c189420ce418980c0821b1f6c0d340c187ea1272056c0c1007900ee151803a80f70f8420c40738fce318201ac073006a00b604b8003005a1a5c00c84e5001e10440344073801e00642c38097006a00e4033808f0b3a02f42fa8785015a12d42f382d500f601cc1bc80a30982090c3938d19009102b601a800f0bea02f400b82cd012e124469281e1007a02b42708432805b02f4016402b8dae00aa085c2cd002d042600c809703e100c601882d9224607440d6814a820f3a5c2498e9c81eb17d4252874301ee0f32079c85d00d103ae250805a81d30ecc01440e781161d72014c035005102b631780a901ca1a6201ac3b3006a016c024801d0006013445e80ac806b1eac70e8650803b0064316803d10ca007402d84a1001e17d4258865b006a04d486c80e5887e013201ac01d007a219400c803500b61284316800f0bea12d4345806700d221040cf926f0666070489587f50b7234fc00b4035807a0ecc25c83b30032219407380e901ca037402d83fb215e0ffc0758035043e059a075c4350815039605180450b6222f407240e98f5201cc2de40e78bbe356a072c5110ada06c486040d381a63c6a06ec049095a0132037c49f094201ba038c3c900e101d61e4807481070f24041407d879201f2012c3ab0049036e1d6802481b30f6401240d187b60092063c3cb004903161eb802481870ebc012408b88d6009203dc08b00f5030624f8374817b02e401c40bb8a9a0092057c3a1004901b62c4806d009207840c582dc815b006401283a10a2600f2001c0031929016600180588153000c11140a780060962052c003025d028e0018c988143000c43f40878006021a04fc003033102760018844808b000c022409b8006026a04bc00319f9024e00186c48123000c337408f80062422042c0031205020e001847280fb000c23a407980062c82037c003187901a60018a5080cf000c5fe405b8006313a02ac003179501360018c648093000c6444043800625c201dc00313f900e600189b0806f000c533402f8006251a015c00313e1008e0018dde803b000c11640198006326a00bc003172500560018ad2801f000c5a0400d821a00ea005c6b5078e0582001c0030016) (ReplayFast.packedGroup 5 0x1dc05f80c722263c9a010c00300523c6c00c8f2d05263c8406c8e1f0d6a3abc0638f27003e3c446838d090042014c7868707042900a600180171e420064796829301b2387c0638f270a3a008419d91128033001c79080d1018a387c0938f2a80230384001400b802e0402003c003000e00442b2856300163fcc0118029211a00640f6800c8033000c014908d000e00442b18019167900a600180070022158c2d84011a116008c00b800b1fe608dc11c9055044e39f2005c003000e07dc005400f80e215d4041400b8006001c005908b0aca003c1ab90191eba094c24490870052422436f907b08b60042014d0191eba1164008c5b118c242341f180b0801f000c0038dd50c0e12242c086cd040a073c174400b8006001c29e85e1002e00cc1ab8f5d2032002c82a885f251242341aa851509b22e3a005c003000e16ec84684890466421c83d85170021001e00184810006005c00386050aa21894321864500521ad400584fb0006005c00385510052181431286430c8a002c7f982d7210e0b1405a800f20a9002e0058200805300a48434007a10e001c014c0291cf9001e00b802b005e40640188ff3000e0b9c1e28cbd09b100c601583c5017e050a017c003003e03bc08240078d6a3bac6e88dd3005e038c3e99055211a16ec003402f8056117403b402d887216da015d07b210e031c83b402981b241da012c4810005008e00180230dba248a011c017004627144ee85f51416007451f803d0c5e01fa011ca4f0b0e200c51789dd0bea007451f8023144a09cc32d83f70079008e00b8a2f13ba17d400e8a3f1416006c432808b0a62248a00ec025148e008c5128595003a2772012c00301c2000c325802503d229340d88a2f0bfe030c527821709d20432012c4790005008e0a08a47003602ec00b800313ba37844f9864b1416293c1bb81eb09a627fc356826301ee248c65680b90d0e00f4317825c803b000c32580f113e611142fa8cad2256013a00cc5a3167d005e1c28002802b041c71e4013a136124c7cf401188b63182007c08b0895002644f8003802601240018015017a0044004803500720154007847b11f2016c2c88009002200d405085f5004610f401e879f003100560088003003a219402d808f00aa03f400180110b22003c26b82aa802700440018013003a219402d804d001e028402c8591007a12b407a40138022000c00480130036016c1bd803500ce023c01c800f06f202842fa844d08d20d7a009c0bd00060044009805b0392359c0f3837901ee1134234824703c20064316805707e600f424780ff00f1004e0048011006a019c02680390142022c00785f506bd)))) (q (q (ReplayFast.packedGroup 4 0xc240018563000e187408c801f1f6232ac00b900d058a000400d82870506192200dc017201a0b1412f80d506764a24000801b007e01c4338920d0056400401481c7069e0c3c91d85b7054e40ea015c27b04ee1922014d0250bda097c80088c9038e1a7405b8f8e803f000c2b18224803708947ed400d801e008c00680030456158c2b2853d003e006c2c785c504321df200dc1af15c50036011822b001e35cc29e81df000614f42e185630aca0032007c00f045e008a007c003002e035c00c800708fa0384014871b09ce08040e181d11b22363c81a825f20020a6c00780750612046408186710cee19e444f8fb1241a15c437681510562093c91d807d01060b043018587019e0e9c486400f8006038400384e70e360744800829b0402097c23e903504a6006c06b82af00020174035823b2072186430e856303aa00f4145842b205e102476c8165026e0104819841302e2108c00784b3027100a6011823b046a3fec7ed80218006158c00180070612089200fc0030612001a00cc0031c9a000c00380191e5a0a4c79080c71e4e036470f801f1e2200a478d829d0d6a3abc06980610c3200840908f091df605fc015839307223ca4147802f1e5e149c016402f9a161c84214867d008e026412f8bf31e1900ae00180191e5a0a4c79080d91c3e) (ReplayFast.packedGroup 3 0x36716801b1c8a00ac74d8e61000e00840068033086e3a7401e807308b21324108800f16e50036003801f001900ce59b813680433a6c74783ef08b6007c0418c610e8a08440f782748037046400340138032046c0034003800e006408d80028023004c84f40038032000400884e71ca2000c739823700423a7a001c011000e139c007822503ae000c3218645003600cc14b4017802e0ac2019c017252100c600b833a8007100c001402f8c96000a016c619000500ae23e80028053005c164401f8ac6000a00dc0170589003608f83f080030004006400f8612000a006c00300d612241f840018006003c00c8007001a)) (q (ReplayFast.packedGroup 2 0x474d80030032001c00e800b001a064c750800f1d3a002408c8e44801f00ac010801f222e00a443d400d8032001c002802b07de10ac016801f0095002e00e802b1d36001c730801b1c8a003c081801705d63a1c004800b1d39002622c84c91451000e0008019000600ac009800d00360022010c4370065) (q (ReplayFast.packedGroup 1 0x46c08f80270046001c016811b00be0014081844d11c60f842f6803d0a5a0e5425c80c900620ff40a7801101b20052000c019000e046c0008e2d0056) (ReplayFast.packedGroup 0 0x4a115407b800700320464000802f0cb1000600080070032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32999 : (runProg 6 (evenMask 217) (s32999,get4 s32999 0) p32999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h75 h76 h84 h87 h90 h98 h104 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32999 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4176 u84 84) u117 117),(R (R Z7573 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5118 u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5655 u109 109),Z1893,Z1893⟩,⟨(R u57 Z3033 57),Z6672,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4440 u109 109),(R Z7752 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R Z5227 u109 109),Z1109,Z1109⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z5842 u63 63) u127 127),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3375,(R Z6846 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1392 u75 75),(R Z5352 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2585,(R Z6140 u98 98),Z2585,Z2585⟩,⟨Z3591,Z7059,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z713 7),(R Z5003 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1655,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1655,Z1655⟩,⟨Z2741,Z6404,Z2741,Z2741⟩,⟨Z3829,(R Z7310 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4228,Z7598,(R u65 Z23 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5143 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),(R Z5694 u117 117),(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨(R Z3118 u122 122),(R Z6748 u75 75),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z291,(R Z4524 u109 109),(R (R (R Z7810 u40 40) u98 98) u104 104),Z291⟩,⟨(R u7 Z1139 7),(R Z5254 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2356 62),Z5906,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,(R (R Z6877 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z589 76),(R Z4919 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1497,(R (R Z5388 u90 90) u107 107),Z1497,Z1497⟩,⟨Z2635,(R (R Z6204 u75 75) u98 98),Z2635,Z2635⟩,⟨Z3641,(R (R (R Z7147 u40 40) u98 98) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z772,Z5040,Z772,Z772⟩,⟨Z1724,Z5527,Z1724,Z1724⟩,⟨Z2825,Z6460,Z2825,Z2825⟩,⟨Z3868,(R (R Z7378 u40 40) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4296 u90 90),Z7636,(R u1 Z39 1)⟩,⟨(R Z996 u28 28),(R Z5178 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2100 57),(R Z5739 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3199 126),Z6782,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4617 u63 63) u107 107) u127 127),(R (R Z7848 u40 40) u104 104),(R u71 Z324 71)⟩,⟨Z1203,(R Z5294 u117 117),Z1203,Z1203⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5992 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3489,(R Z6922 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z621,(R (R Z4944 u90 90) u109 109),Z621,Z621⟩,⟨Z1565,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1565,Z1565⟩,⟨Z2668,(R Z6264 u98 98),Z2668,Z2668⟩,⟨Z3716,(R Z7195 u75 75),Z3716,Z3716⟩⟩,⟨⟨Z808,(R (R Z5069 u84 84) u117 117),Z808,Z808⟩,⟨Z1814,Z5575,Z1814,Z1814⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6520,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3967,Z7454,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4352,(R Z7705 u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5201 u90 90),Z1077,Z1077⟩,⟨Z2207,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2207,Z2207⟩,⟨Z3324,(R (R Z6813 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z365 71),(R Z4679 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5320 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2507,Z6060,Z2507,Z2507⟩,⟨Z3530,Z6976,Z3530,Z3530⟩⟩,⟨⟨Z670,(R Z4975 u117 117),Z670,Z670⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5450 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2695,(R (R Z6332 u40 40) u104 104),Z2695,Z2695⟩,⟨Z3762,(R (R Z7254 u28 28) u75 75),Z3762,Z3762⟩⟩,⟨⟨Z864,(R Z5089 u84 84),Z864,Z864⟩,⟨Z1853,(R Z5618 u107 107),Z1853,Z1853⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4124 u84 84),Z7503,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7578 u28 28),(R u1 Z10 1)⟩,⟨Z917,(R Z5125 u84 84),Z917,Z917⟩,⟨(R Z1919 u109 109),(R Z5659 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z3059 121),(R (R Z6683 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4456 u117 117),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z5234 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u76 Z2288 76),(R (R Z5852 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3384,(R (R (R Z6858 u40 40) u98 98) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z509,(R (R Z4732 u63 63) u127 127),Z509,Z509⟩,⟨(R u76 Z1430 76),(R Z5357 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2608 u122 122),(R (R Z6151 u40 40) u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3609,(R (R Z7077 u40 40) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5011 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5497,Z1659,Z1659⟩,⟨(R u62 Z2777 62),(R Z6420 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,Z7323,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4240 u117 117),Z7602,(R u65 Z27 65)⟩,⟨Z971,(R (R Z5158 u84 84) u107 107),Z971,Z971⟩,⟨(R u7 Z1993 7),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3123 u122 122),(R Z6757 u75 75),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z295,(R (R Z4549 u63 63) u127 127),(R (R Z7824 u40 40) u104 104),Z295⟩,⟨(R u7 Z1146 7),(R Z5264 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2368 62),(R (R Z5934 u40 40) u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3445,Z6889,Z3445,Z3445⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z4925,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u126 Z1535 126),(R (R Z5395 u90 90) u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2646,(R Z6220 u75 75),Z2646,Z2646⟩,⟨Z3647,(R (R Z7158 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z782,(R (R Z5046 u63 63) u127 127),Z782,Z782⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨(R u56 Z2831 56),(R (R Z6475 u40 40) u104 104),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3876,Z7400,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7668 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z1038,(R (R Z5183 u84 84) u117 117),Z1038,Z1038⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5746 u63 63) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6794,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4624 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5302 u63 63) u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2461,Z6008,Z2461,Z2461⟩,⟨Z3501,Z6937,Z3501,Z3501⟩⟩,⟨⟨Z646,(R (R (R Z4951 u63 63) u90 90) u127 127),Z646,Z646⟩,⟨(R Z1579 u63 63),Z5425,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2676,Z6280,Z2676,Z2676⟩,⟨Z3730,(R Z7216 u75 75),Z3730,Z3730⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5074 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1818,Z1818⟩,⟨(R u57 Z2939 57),Z6532,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4064,(R (R Z7469 u40 40) u104 104),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4366 u63 63) u127 127),(R (R Z7723 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1088,Z1088⟩,⟨Z2242,(R Z5818 u109 109),Z2242,Z2242⟩,⟨Z3331,Z6822,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4690 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R Z5333 u90 90),Z1353,Z1353⟩,⟨(R u57 Z2518 57),Z6076,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6991,Z3547,Z3547⟩⟩,⟨⟨Z679,(R Z4982 u107 107),Z679,Z679⟩,⟨Z1637,Z5457,Z1637,Z1637⟩,⟨(R (R Z2714 u84 84) u120 120),Z6352,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R (R (R Z7273 u40 40) u75 75) u104 104),Z3780,Z3780⟩⟩,⟨⟨Z877,(R Z5095 u84 84),Z877,Z877⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5626 u109 109),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u121 Z2961 121),(R Z6616 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4132 u84 84),Z7515,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4192 u90 90),Z7587,(R u1 Z15 1)⟩,⟨Z926,(R Z5132 u84 84),Z926,Z926⟩,⟨Z1924,(R (R Z5676 u107 107) u117 117),Z1924,Z1924⟩,⟨(R (R Z3093 u28 28) u64 64),Z6708,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z265,(R (R Z4468 u63 63) u127 127),(R Z7764 u28 28),Z265⟩,⟨Z1124,(R Z5243 u117 117),Z1124,Z1124⟩,⟨Z2308,(R Z5858 u117 117),Z2308,Z2308⟩,⟨Z3390,Z6865,Z3390,Z3390⟩⟩,⟨⟨(R Z517 u12 12),(R Z4907 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1459,(R (R Z5365 u90 90) u109 109),Z1459,Z1459⟩,⟨Z2613,(R Z6172 u75 75),Z2613,Z2613⟩,⟨Z3614,(R (R Z7102 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6431 u40 40) u104 104),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3858,Z7329,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4256 u90 90),(R (R Z7613 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z977,(R (R Z5165 u84 84) u109 109),Z977,Z977⟩,⟨(R u71 Z2016 71),(R (R Z5721 u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6765,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4595 u107 107),(R (R Z7835 u40 40) u104 104),(R u7 Z309 7)⟩,⟨Z1187,(R Z5279 u107 107),Z1187,Z1187⟩,⟨Z2412,(R Z5964 u75 75),Z2412,Z2412⟩,⟨Z3454,(R Z6901 u75 75),Z3454,Z3454⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z4931,(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨(R u126 Z1546 126),(R Z5401 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2660,Z6236,Z2660,Z2660⟩,⟨Z3663,(R Z7173 u75 75),Z3663,Z3663⟩⟩,⟨⟨Z788,(R (R Z5056 u63 63) u127 127),Z788,Z788⟩,⟨Z1779,(R Z5552 u107 107),Z1779,Z1779⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6492,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3881,(R (R Z7418 u40 40) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4319,(R (R Z7689 u28 28) u98 98),(R u65 Z63 65)⟩,⟨Z1047,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R Z5790 u107 107) u109 109),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6801 u40 40) u104 104),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6028,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3512,Z6948,Z3512,Z3512⟩⟩,⟨⟨(R Z651 u109 109),Z4959,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5432,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2680,Z6296,Z2680,Z2680⟩,⟨Z3737,(R Z7237 u75 75),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,Z5591,Z1826,Z1826⟩,⟨(R u57 Z2944 57),(R (R (R Z6549 u28 28) u40 40) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4092 u109 109),(R (R Z7482 u40 40) u104 104),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4388 u107 107),(R Z7734 u28 28),(R Z163 u12 12)⟩,⟨(R Z1101 u30 30),(R Z5213 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2259,(R (R Z5824 u109 109) u117 117),Z2259,Z2259⟩,⟨Z3351,Z6832,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z401 1),Z4704,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1364 u28 28),(R Z5340 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2542 121),Z6100,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R (R Z7028 u40 40) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z700 u110 110),Z4989,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1641,(R (R Z5473 u107 107) u109 109),Z1641,Z1641⟩,⟨Z2722,(R Z6364 u28 28),Z2722,Z2722⟩,⟨Z3803,Z7294,Z3803,Z3803⟩⟩,⟨⟨Z881,(R Z5100 u84 84),Z881,Z881⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5634 u117 117),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6636 u40 40) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7520,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4208,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z942,(R (R Z5139 u84 84) u107 107),Z942,Z942⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨Z3106,Z6722,Z3106,Z3106⟩⟩,⟨⟨Z270,Z4496,(R (R (R Z7798 u40 40) u98 98) u104 104),Z270⟩,⟨Z1128,(R Z5249 u107 107),Z1128,Z1128⟩,⟨Z2318,(R (R Z5868 u63 63) u127 127),Z2318,Z2318⟩,⟨Z3417,Z6871,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z584 76),(R Z4914 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2626,(R Z6188 u75 75),Z2626,Z2626⟩,⟨Z3619,(R Z7120 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z5520 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2792 62),Z6445,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3862,Z7334,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4278 u90 90) u107 107),(R (R Z7625 u40 40) u104 104),Z35⟩,⟨Z986,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z986,Z986⟩,⟨(R u71 Z2022 71),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),Z6770,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4603 u107 107),(R (R Z7844 u40 40) u104 104),(R u71 Z318 71)⟩,⟨(R u56 Z1197 56),(R Z5285 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5977,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3470,Z6918,Z3470,Z3470⟩⟩,⟨⟨Z606,(R Z4939 u90 90),Z606,Z606⟩,⟨Z1556,(R Z5406 u90 90),Z1556,Z1556⟩,⟨Z2664,Z6248,Z2664,Z2664⟩,⟨Z3672,(R (R Z7178 u28 28) u75 75),Z3672,Z3672⟩⟩,⟨⟨Z800,(R Z5062 u84 84),Z800,Z800⟩,⟨Z1790,(R (R Z5562 u109 109) u117 117),Z1790,Z1790⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6508,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3919,Z7435,Z3919,Z3919⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4336 u107 107),(R Z7695 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5196 u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2196,(R (R Z5798 u107 107) u117 117),Z2196,Z2196⟩,⟨Z3320,(R Z6808 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z342 7),Z4668,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5315 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6044,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3522,(R (R Z6966 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z657,Z4967,Z657,Z657⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u56 Z2684 56),(R Z6312 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3754,(R Z7247 u75 75),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5083 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R Z5600 u109 109),Z1833,Z1833⟩,⟨(R u57 Z2948 57),(R Z6572 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4116,Z7492,Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z194,(R Z4408 u117 117),(R (R Z7746 u28 28) u98 98),Z194⟩,⟨Z1105,Z5220,Z1105,Z1105⟩,⟨(R u106 Z2280 106),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3357,(R (R Z6840 u28 28) u98 98),Z3357,Z3357⟩⟩,⟨⟨Z446,(R Z4716 u117 117),Z446,Z446⟩,⟨(R Z1388 u75 75),(R Z5345 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2564,Z6120,Z2564,Z2564⟩,⟨Z3570,(R (R Z7045 u75 75) u98 98),Z3570,Z3570⟩⟩,⟨⟨(R Z704 u110 110),Z4995,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1650,(R Z5481 u109 109),Z1650,Z1650⟩,⟨Z2732,Z6380,Z2732,Z2732⟩,⟨Z3823,(R (R Z7302 u40 40) u104 104),Z3823,Z3823⟩⟩,⟨⟨Z887,(R (R Z5107 u84 84) u109 109),Z887,Z887⟩,⟨Z1877,(R (R Z5642 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u57 Z3020 57),(R (R Z6656 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4168 u84 84),(R (R Z7547 u40 40) u104 104),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4182 u84 84),Z7575,(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z5119 u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,Z5656,Z1894,Z1894⟩,⟨(R u57 Z3034 57),(R (R Z6675 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4452,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,Z5229,Z1113,Z1113⟩,⟨Z2285,(R (R Z5846 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3376,Z6849,Z3376,Z3376⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z4729 u63 63) u127 127),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1393 u75 75),(R (R Z5354 u90 90) u107 107),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2586,Z6144,Z2586,Z2586⟩,⟨Z3593,Z7070,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z714 7),(R Z5004 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1656,Z5488,Z1656,Z1656⟩,⟨Z2744,Z6408,Z2744,Z2744⟩,⟨Z3830,Z7320,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4231,Z7599,(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R Z5144 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨(R Z3119 u122 122),(R Z6753 u75 75),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z292,Z4528,(R (R (R Z7811 u40 40) u98 98) u104 104),Z292⟩,⟨(R u7 Z1141 7),(R (R Z5257 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2358 62),Z5910,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,Z6878,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1498,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1498,Z1498⟩,⟨Z2642,(R Z6208 u75 75),Z2642,Z2642⟩,⟨Z3642,(R Z7149 u98 98),Z3642,Z3642⟩⟩,⟨⟨Z774,(R (R Z5041 u63 63) u127 127),Z774,Z774⟩,⟨Z1725,(R (R Z5531 u63 63) u127 127),Z1725,Z1725⟩,⟨(R u56 Z2826 56),(R Z6464 u98 98),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3873,Z7387,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4306 u90 90),Z7639,(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5179 u84 84) u117 117),Z1023,Z1023⟩,⟨(R u57 Z2102 57),Z5741,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3201 126),Z6786,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4618 u63 63) u107 107) u127 127),Z7849,(R u71 Z326 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5297 u63 63) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z5996,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3493,Z6923,Z3493,Z3493⟩⟩,⟨⟨Z623,(R Z4945 u90 90),Z623,Z623⟩,⟨Z1574,Z5420,Z1574,Z1574⟩,⟨(R u56 Z2671 56),Z6268,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3722,(R (R (R Z7197 u40 40) u75 75) u104 104),Z3722,Z3722⟩⟩,⟨⟨Z811,(R Z5071 u84 84),Z811,Z811⟩,⟨(R Z1815 u107 107),(R (R Z5576 u63 63) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6524,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨(R Z4052 u84 84),(R (R Z7456 u40 40) u104 104),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4355 u117 117),(R (R (R Z7707 u40 40) u98 98) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5202 u90 90),Z1079,Z1079⟩,⟨Z2208,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2208,Z2208⟩,⟨Z3326,Z6816,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z366 71),(R Z4680 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R Z5321 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6064 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z6981,Z3531,Z3531⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4978 u63 63) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5453 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2700,Z6336,Z2700,Z2700⟩,⟨Z3763,(R (R (R Z7260 u40 40) u75 75) u104 104),Z3763,Z3763⟩⟩,⟨⟨Z873,(R Z5090 u84 84),Z873,Z873⟩,⟨Z1854,(R (R Z5621 u107 107) u117 117),Z1854,Z1854⟩,⟨(R u121 Z2958 121),Z6596,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7512 u28 28),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7581,(R u1 Z11 1)⟩,⟨Z919,(R (R (R Z5126 u63 63) u84 84) u127 127),Z919,Z919⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5662 u63 63) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6684 u40 40) u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z247,Z4464,(R (R (R Z7761 u28 28) u40 40) u104 104),Z247⟩,⟨Z1119,(R Z5238 u107 107),Z1119,Z1119⟩,⟨Z2297,(R Z5853 u117 117),Z2297,Z2297⟩,⟨Z3385,(R Z6860 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z512,(R Z4904 u84 84),Z512,Z512⟩,⟨(R u76 Z1439 76),(R Z5358 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2610 u98 98) u122 122),(R (R Z6152 u40 40) u104 104),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3610,Z7084,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5021 u107 107) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z5498 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2780 62),Z6424,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3837,Z7325,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,Z7603,(R u65 Z28 65)⟩,⟨Z973,(R (R Z5159 u84 84) u107 107),Z973,Z973⟩,⟨(R u7 Z1995 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3124,(R Z6758 u75 75),Z3124,Z3124⟩⟩,⟨⟨Z296,(R (R Z4551 u63 63) u127 127),(R (R Z7825 u40 40) u104 104),Z296⟩,⟨(R u7 Z1148 7),(R (R Z5267 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2401,Z5950,Z2401,Z2401⟩,⟨Z3446,Z6892,Z3446,Z3446⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z4926,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2647,(R Z6224 u75 75),Z2647,Z2647⟩,⟨Z3649,(R (R Z7163 u40 40) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z783 u12 12),(R Z5047 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1767,(R Z5538 u117 117),Z1767,Z1767⟩,⟨Z2837,(R (R Z6476 u40 40) u104 104),Z2837,Z2837⟩,⟨Z3877,Z7404,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7672,(R u1 Z44 1)⟩,⟨Z1041,(R Z5185 u84 84),Z1041,Z1041⟩,⟨(R u106 Z2166 106),(R Z5748 u117 117),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3302 126),Z6795,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4636 u109 109) u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1235,(R Z5303 u117 117),Z1235,Z1235⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z6011 u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3503,Z6939,Z3503,Z3503⟩⟩,⟨⟨(R Z647 u109 109),Z4953,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1580,Z5426,Z1580,Z1580⟩,⟨(R u56 Z2677 56),Z6281,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3732,(R Z7218 u75 75),Z3732,Z3732⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5075 u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,(R (R Z5586 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u57 Z2941 57),(R Z6536 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4068,Z7472,Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4368 u63 63) u127 127),(R (R Z7724 u40 40) u104 104),Z141⟩,⟨Z1089,Z5208,Z1089,Z1089⟩,⟨Z2247,(R (R Z5819 u109 109) u117 117),Z2247,Z2247⟩,⟨Z3333,(R (R Z6824 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4691 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5335 u90 90),Z1358,Z1358⟩,⟨(R u57 Z2521 57),Z6080,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3548,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3548,Z3548⟩⟩,⟨⟨Z680,(R Z4983 u109 109),Z680,Z680⟩,⟨Z1638,Z5459,Z1638,Z1638⟩,⟨(R (R Z2715 u84 84) u120 120),Z6356,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3784,(R (R (R Z7283 u40 40) u75 75) u104 104),Z3784,Z3784⟩⟩,⟨⟨Z878,(R Z5096 u84 84),Z878,Z878⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5628 u109 109) u117 117),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u121 Z2962 121),(R Z6620 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4136 u84 84),Z7516,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4195,(R Z7588 u28 28),(R u1 Z16 1)⟩,⟨Z938,(R Z5133 u84 84),Z938,Z938⟩,⟨Z1931,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1931,Z1931⟩,⟨(R (R Z3094 u28 28) u64 64),Z6712,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z267,Z4472,(R Z7768 u28 28),Z267⟩,⟨Z1125,Z5245,Z1125,Z1125⟩,⟨Z2310,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3412,Z6866,Z3412,Z3412⟩⟩,⟨⟨(R Z518 u12 12),(R Z4910 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1461,(R Z5366 u90 90),Z1461,Z1461⟩,⟨Z2619,(R Z6176 u75 75),Z2619,Z2619⟩,⟨Z3615,Z7107,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z739 71),(R Z5030 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6432 u40 40) u104 104),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3859,Z7330,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4260 u90 90),(R (R Z7618 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z980,(R (R Z5166 u84 84) u109 109),Z980,Z980⟩,⟨(R u71 Z2018 71),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6766,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4596 u107 107),(R (R Z7836 u40 40) u104 104),(R u7 Z314 7)⟩,⟨(R u56 Z1191 56),(R (R Z5281 u107 107) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2414,Z5968,Z2414,Z2414⟩,⟨Z3456,(R Z6902 u75 75),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z598 76),(R Z4933 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1553,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1553,Z1553⟩,⟨Z2661,Z6240,Z2661,Z2661⟩,⟨Z3665,(R Z7174 u75 75),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5057 u84 84) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1787,(R Z5553 u107 107),Z1787,Z1787⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6495 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R Z3903 u84 84),Z7423,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R Z7691 u28 28),(R u65 Z64 65)⟩,⟨Z1049,(R Z5193 u90 90),Z1049,Z1049⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3317,Z6804,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R Z5312 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2487,Z6032,Z2487,Z2487⟩,⟨Z3517,Z6950,Z3517,Z3517⟩⟩,⟨⟨Z652,Z4960,Z652,Z652⟩,⟨(R (R Z1603 u87 87) u127 127),Z5436,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2681,Z6300,Z2681,Z2681⟩,⟨Z3738,(R (R Z7240 u75 75) u98 98),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨(R u57 Z2945 57),(R (R (R Z6551 u28 28) u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4100,Z7489,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z164,(R Z4392 u109 109),(R (R (R Z7736 u28 28) u40 40) u104 104),Z164⟩,⟨(R Z1102 u30 30),Z5215,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5826 u109 109),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3352,(R (R Z6834 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4706 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5341 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),(R Z6104 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R (R Z7030 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4990 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1643,(R Z5474 u107 107),Z1643,Z1643⟩,⟨Z2723,Z6368,Z2723,Z2723⟩,⟨Z3805,Z7295,Z3805,Z3805⟩⟩,⟨⟨Z882,(R (R (R Z5101 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨Z1871,(R (R Z5637 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6644,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4156 u84 84) u107 107),(R (R (R Z7526 u28 28) u40 40) u104 104),(R (R Z4156 u84 84) u107 107),(R (R Z4156 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4212,(R Z7593 u28 28),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5140 u84 84) u109 109),Z943,Z943⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),(R Z5689 u117 117),(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨Z3114,Z6724,Z3114,Z3114⟩⟩,⟨⟨Z271,(R Z4500 u117 117),(R (R (R Z7803 u40 40) u98 98) u104 104),Z271⟩,⟨(R u7 Z1132 7),(R Z5250 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2319,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2319,Z2319⟩,⟨Z3422,(R (R Z6874 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z586 76),(R Z4915 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1487,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1487,Z1487⟩,⟨Z2631,(R Z6192 u75 75),Z2631,Z2631⟩,⟨Z3620,(R (R Z7123 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),Z5036,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1706 u98 98),Z5521,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u126 Z2815 126),Z6448,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3863,(R Z7359 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4284 u90 90) u109 109),(R (R Z7626 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z989,(R Z5172 u84 84),Z989,Z989⟩,⟨(R u71 Z2023 71),(R Z5734 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6772,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4608 u107 107) u117 117),(R (R Z7845 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R u56 Z1200 56),(R (R Z5288 u109 109) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2449 u107 107) u109 109),Z5980,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3471,Z6919,Z3471,Z3471⟩⟩,⟨⟨Z609,(R Z4940 u90 90),Z609,Z609⟩,⟨Z1558,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1558,Z1558⟩,⟨Z2665,Z6252,Z2665,Z2665⟩,⟨Z3675,(R Z7179 u75 75),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5064 u84 84) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1791,Z1791⟩,⟨(R u56 Z2885 56),Z6512,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3923,Z7437,Z3923,Z3923⟩⟩⟩,⟨⟨⟨Z88,(R Z4340 u109 109),(R Z7696 u28 28),Z88⟩,⟨(R Z1074 u117 117),(R Z5197 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2198,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2198,Z2198⟩,⟨Z3321,Z6809,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4670 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5316 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2503 u110 110),Z6048,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3524,Z6971,Z3524,Z3524⟩⟩,⟨⟨Z663,Z4968,Z663,Z663⟩,⟨Z1614,(R Z5445 u107 107),Z1614,Z1614⟩,⟨(R u56 Z2685 56),Z6316,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3756,(R (R (R Z7249 u28 28) u75 75) u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5086 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨(R u121 Z2954 121),Z6576,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4118 u63 63) u127 127),(R (R Z7496 u40 40) u104 104),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4416,(R (R (R Z7749 u28 28) u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R (R Z5221 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3359,(R Z6841 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z457,(R (R (R Z4717 u63 63) u117 117) u127 127),Z457,Z457⟩,⟨Z1389,(R Z5346 u90 90),Z1389,Z1389⟩,⟨Z2570,Z6124,Z2570,Z2570⟩,⟨Z3572,(R (R (R Z7048 u40 40) u75 75) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z705,Z4997,Z705,Z705⟩,⟨Z1651,(R Z5482 u109 109),Z1651,Z1651⟩,⟨Z2735,(R (R Z6384 u40 40) u104 104),Z2735,Z2735⟩,⟨Z3826,Z7307,Z3826,Z3826⟩⟩,⟨⟨Z897,(R (R Z5111 u84 84) u117 117),Z897,Z897⟩,⟨Z1879,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨(R u57 Z3021 57),Z6660,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4171 u84 84),(R (R Z7559 u40 40) u104 104),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4184 u84 84),Z7576,(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5121 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,Z5657,Z1895,Z1895⟩,⟨(R u121 Z3046 121),(R (R Z6677 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4453 u117 117),(R Z7757 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5231 u117 117),Z1114,Z1114⟩,⟨(R u76 Z2286 76),(R Z5848 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3378,Z6850,Z3378,Z3378⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z4730 u63 63) u127 127),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u76 Z1426 76),(R (R Z5355 u90 90) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2590,Z6148,Z2590,Z2590⟩,⟨Z3594,Z7073,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),Z5005,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1657,(R (R Z5493 u63 63) u127 127),Z1657,Z1657⟩,⟨Z2772,(R Z6412 u28 28),Z2772,Z2772⟩,⟨Z3832,Z7321,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4232,(R (R Z7600 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1990 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u122 122),(R Z6755 u75 75),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z293,(R Z4540 u117 117),(R Z7812 u98 98),Z293⟩,⟨(R u7 Z1143 7),(R Z5260 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2362 62),Z5926,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,Z6882,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z591 76),(R Z4921 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1499,(R (R Z5390 u90 90) u109 109),Z1499,Z1499⟩,⟨Z2643,(R Z6212 u75 75),Z2643,Z2643⟩,⟨Z3644,(R Z7150 u98 98),Z3644,Z3644⟩⟩,⟨⟨(R Z779 u12 12),(R Z5043 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1734 u42 42),(R Z5533 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2828 56),Z6468,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3874,(R (R Z7389 u40 40) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4308 u90 90),(R Z7646 u28 28),(R u1 Z41 1)⟩,⟨Z1027,(R Z5181 u84 84),Z1027,Z1027⟩,⟨(R Z2105 u42 42),(R (R Z5742 u63 63) u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3203 126),(R (R Z6788 u40 40) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5299 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2454,Z6001,Z2454,Z2454⟩,⟨Z3498,Z6925,Z3498,Z3498⟩⟩,⟨⟨Z625,(R Z4946 u90 90),Z625,Z625⟩,⟨(R Z1577 u63 63),(R Z5423 u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u56 Z2672 56),Z6272,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3725,(R Z7203 u75 75),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R Z5577 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6528,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z4056,(R Z7461 u98 98),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4356 u117 117),(R (R Z7713 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z5204 u90 90) u117 117),Z1082,Z1082⟩,⟨Z2210,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2210,Z2210⟩,⟨Z3327,Z6817,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z368 71),Z4686,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),Z6068,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z6982 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z676 u30 30),Z4979,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1633,(R Z5455 u107 107),Z1633,Z1633⟩,⟨Z2706,Z6340,Z2706,Z2706⟩,⟨Z3776,(R Z7262 u75 75),Z3776,Z3776⟩⟩,⟨⟨Z875,(R Z5091 u84 84),Z875,Z875⟩,⟨Z1864,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1864,Z1864⟩,⟨(R u121 Z2959 121),Z6600,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7513,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7583 u40 40) u104 104),(R u1 Z13 1)⟩,⟨Z922,(R (R Z5129 u84 84) u107 107),Z922,Z922⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5673 u107 107),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3071,(R (R Z6688 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z261,(R (R Z4466 u63 63) u127 127),(R (R (R Z7762 u28 28) u40 40) u104 104),Z261⟩,⟨Z1121,Z5240,Z1121,Z1121⟩,⟨Z2299,Z5855,Z2299,Z2299⟩,⟨Z3386,Z6863,Z3386,Z3386⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4905 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2611 u98 98) u122 122),Z6160,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3611,(R (R Z7090 u40 40) u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z723 7),(R Z5023 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R Z5499 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2781 62),Z6428,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3839,Z7326,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4251 u63 63) u127 127),Z7604,(R u65 Z29 65)⟩,⟨Z974,(R (R (R Z5161 u84 84) u107 107) u117 117),Z974,Z974⟩,⟨(R u7 Z1996 7),(R (R Z5717 u107 107) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z6759 u40 40) u75 75) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z297,(R (R Z4592 u107 107) u109 109),(R (R Z7826 u40 40) u104 104),Z297⟩,⟨(R u7 Z1149 7),(R (R Z5277 u107 107) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2402,Z5956,Z2402,Z2402⟩,⟨Z3447,Z6895,Z3447,Z3447⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z4929 u109 109),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R u126 Z1541 126),(R Z5397 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2649,(R Z6228 u75 75),Z2649,Z2649⟩,⟨Z3651,(R (R Z7165 u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5050 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1770,(R (R Z5541 u63 63) u127 127),Z1770,Z1770⟩,⟨(R Z2851 u63 63),Z6484,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3878,Z7408,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R Z7673 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z1044,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1044,Z1044⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),Z6797,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,(R Z4644 u109 109),Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5306 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2477 u64 64),(R (R Z6012 u40 40) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3505,Z6940,Z3505,Z3505⟩⟩,⟨⟨(R Z649 u109 109),Z4955,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1585,(R Z5427 u117 117),Z1585,Z1585⟩,⟨(R u56 Z2678 56),Z6284,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3733,(R Z7227 u75 75),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5076 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1821,Z5587,Z1821,Z1821⟩,⟨(R u57 Z2942 57),(R Z6544 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4076,(R (R Z7479 u40 40) u104 104),Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z160,Z4376,(R (R Z7725 u40 40) u104 104),Z160⟩,⟨(R Z1098 u30 30),Z5210,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2248,(R Z5821 u109 109),Z2248,Z2248⟩,⟨Z3335,Z6826,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4692 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1360,(R Z5338 u90 90),Z1360,Z1360⟩,⟨(R u121 Z2535 121),(R (R Z6084 u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R (R Z7017 u40 40) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z683,Z4984,Z683,Z683⟩,⟨Z1639,(R Z5460 u117 117),Z1639,Z1639⟩,⟨(R (R Z2717 u84 84) u120 120),Z6359,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3789,(R (R (R Z7284 u40 40) u75 75) u104 104),Z3789,Z3789⟩⟩,⟨⟨Z879,(R Z5097 u84 84),Z879,Z879⟩,⟨(R Z1868 u98 98),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u121 Z2963 121),(R Z6628 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4142 u84 84),(R (R Z7517 u40 40) u104 104),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4196,(R (R Z7589 u28 28) u98 98),(R u1 Z17 1)⟩,⟨Z940,(R Z5136 u84 84),Z940,Z940⟩,⟨(R Z1945 u40 40),(R Z5680 u109 109),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6714 u75 75),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z268,(R Z4478 u107 107),(R (R Z7777 u40 40) u104 104),Z268⟩,⟨Z1126,(R (R Z5246 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2313,(R (R Z5862 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3413,Z6868,Z3413,Z3413⟩⟩,⟨⟨Z519,(R (R Z4912 u84 84) u107 107),Z519,Z519⟩,⟨(R Z1469 u30 30),(R Z5368 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2620,(R Z6180 u75 75),Z2620,Z2620⟩,⟨Z3616,Z7117,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5032 u109 109) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5513 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2789 62),Z6436,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3860,Z7332,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4266 u90 90),(R (R Z7623 u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z982,(R (R (R Z5168 u84 84) u109 109) u117 117),Z982,Z982⟩,⟨(R u71 Z2019 71),(R Z5725 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),Z6767,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4598 u107 107),Z7841,(R u7 Z316 7)⟩,⟨Z1193,(R Z5283 u107 107),Z1193,Z1193⟩,⟨(R Z2425 u63 63),Z5972,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3458,(R Z6905 u75 75),Z3458,Z3458⟩⟩,⟨⟨Z599,(R Z4937 u90 90),Z599,Z599⟩,⟨Z1554,(R Z5403 u90 90),Z1554,Z1554⟩,⟨Z2662,Z6244,Z2662,Z2662⟩,⟨Z3666,(R Z7175 u75 75),Z3666,Z3666⟩⟩,⟨⟨(R u76 Z796 76),(R Z5058 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1788,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1788,Z1788⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6500,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z3911 u90 90),Z7427,(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4328,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1054,(R Z5194 u90 90),Z1054,Z1054⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3318,Z6806,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z5313 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2490,(R Z6036 u75 75),Z2490,Z2490⟩,⟨Z3519,(R (R Z6954 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z653,(R Z4962 u117 117),Z653,Z653⟩,⟨(R (R Z1604 u87 87) u127 127),Z5437,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2682,Z6304,Z2682,Z2682⟩,⟨Z3739,(R Z7241 u75 75),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5081 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R (R Z5597 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u57 Z2946 57),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4104,Z7490,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4396,(R Z7738 u28 28),(R Z166 u12 12)⟩,⟨Z1103,Z5216,Z1103,Z1103⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3353,Z6837,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4707 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R (R Z5343 u90 90) u107 107),Z1372,Z1372⟩,⟨(R u121 Z2548 121),Z6108,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z7037 u75 75),Z3568,Z3568⟩⟩,⟨⟨(R Z702 u110 110),Z4991,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1644,(R Z5475 u107 107),Z1644,Z1644⟩,⟨Z2729,(R Z6372 u98 98),Z2729,Z2729⟩,⟨Z3806,Z7298,Z3806,Z3806⟩⟩,⟨⟨Z884,(R Z5104 u84 84),Z884,Z884⟩,⟨Z1873,(R Z5639 u117 117),Z1873,Z1873⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6648,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4160 u84 84) u109 109),(R Z7528 u28 28),(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4221 u109 109),(R Z7595 u28 28),(R u65 Z21 65)⟩,⟨Z958,(R Z5141 u84 84),Z958,Z958⟩,⟨(R (R Z1974 u104 104) u110 110),Z5691,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3115,(R (R Z6726 u40 40) u104 104),Z3115,Z3115⟩⟩,⟨⟨Z288,Z4506,(R (R (R Z7808 u40 40) u98 98) u104 104),Z288⟩,⟨(R u7 Z1135 7),Z5251,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2320,Z5890,Z2320,Z2320⟩,⟨Z3425,(R (R Z6875 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z587 76),(R Z4916 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1495,(R (R Z5383 u90 90) u107 107),Z1495,Z1495⟩,⟨Z2632,(R (R Z6196 u28 28) u75 75),Z2632,Z2632⟩,⟨Z3632,Z7127,Z3632,Z3632⟩⟩,⟨⟨(R Z754 u75 75),Z5037,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1713,(R Z5524 u109 109),Z1713,Z1713⟩,⟨(R u126 Z2816 126),Z6452,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3864,Z7367,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4290 u90 90),(R Z7633 u28 28),(R u1 Z37 1)⟩,⟨(R Z992 u28 28),(R (R Z5174 u84 84) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R u126 Z3195 126),(R (R Z6774 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4614 u107 107),(R (R Z7846 u40 40) u104 104),(R u71 Z320 71)⟩,⟨(R u56 Z1201 56),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z5984,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3472,Z6920,Z3472,Z3472⟩⟩,⟨⟨Z618,(R Z4941 u90 90),Z618,Z618⟩,⟨Z1559,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1559,Z1559⟩,⟨Z2666,(R Z6256 u28 28),Z2666,Z2666⟩,⟨Z3677,(R (R (R Z7183 u40 40) u75 75) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u76 Z803 76),(R Z5066 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1797,(R Z5568 u117 117),Z1797,Z1797⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z6515 u40 40) u104 104),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨(R Z3939 u107 107),Z7443,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4344,Z7698,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5199 u90 90) u107 107),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2202,(R (R Z5803 u107 107) u117 117),Z2202,Z2202⟩,⟨Z3322,Z6811,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4671 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),(R (R Z5318 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6052,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3527,(R Z6972 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z665,(R Z4971 u109 109),Z665,Z665⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5447,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2686,Z6324,Z2686,Z2686⟩,⟨Z3759,(R (R (R (R Z7252 u28 28) u40 40) u75 75) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,(R Z5604 u117 117),Z1838,Z1838⟩,⟨(R u121 Z2955 121),Z6580,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7499,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4419 u63 63) u127 127),(R Z7750 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z5222,Z1107,Z1107⟩,⟨(R u106 Z2282 106),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3372,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1390 u75 75),(R Z5350 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2581,Z6128,Z2581,Z2581⟩,⟨Z3574,Z7055,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z707 7),(R Z4998 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1653,(R Z5483 u109 109),Z1653,Z1653⟩,⟨Z2738,Z6392,Z2738,Z2738⟩,⟨Z3827,Z7308,Z3827,Z3827⟩⟩,⟨⟨Z909,(R Z5113 u84 84),Z909,Z909⟩,⟨Z1885,(R (R Z5652 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u57 Z3022 57),Z6664,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4172 u84 84),Z7569,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4185 u63 63) u84 84) u127 127),Z7577,(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5123 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,Z5658,Z1897,Z1897⟩,⟨(R u121 Z3048 121),(R (R Z6680 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4455 u117 117),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,Z5233,Z1115,Z1115⟩,⟨(R u76 Z2287 76),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3382,(R (R Z6851 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4731 u63 63) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1427,(R Z5356 u90 90),Z1427,Z1427⟩,⟨(R (R Z2607 u98 98) u122 122),(R (R Z6149 u40 40) u104 104),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3596,Z7076,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R Z5008 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1658,(R Z5495 u117 117),Z1658,Z1658⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6416,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3833,(R Z7322 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4239 u117 117),Z7601,(R u65 Z26 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1992 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3121 u122 122),(R (R Z6756 u75 75) u98 98),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z294,Z4548,(R (R Z7823 u40 40) u104 104),Z294⟩,⟨(R u7 Z1145 7),Z5261,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2364 62),Z5930,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,(R Z6884 u75 75),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z592 76),Z4922,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1530 126),(R (R Z5391 u90 90) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2645,(R (R (R Z6216 u40 40) u75 75) u104 104),Z2645,Z2645⟩,⟨Z3645,(R (R Z7153 u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R Z780 u12 12),Z5045,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1736 u42 42),(R Z5534 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 Z2829 56),Z6472,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3875,Z7396,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7650 u28 28),(R u1 Z42 1)⟩,⟨Z1032,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5743 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3208 126),Z6793,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5301,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2458,Z6004,Z2458,Z2458⟩,⟨Z3500,Z6934,Z3500,Z3500⟩⟩,⟨⟨Z626,(R Z4950 u90 90),Z626,Z626⟩,⟨(R Z1578 u63 63),Z5424,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u56 Z2673 56),(R (R Z6276 u40 40) u104 104),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3729,(R Z7204 u75 75),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5073 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R (R Z5580 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2938 57),Z6529,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4060 u90 90),(R (R (R Z7463 u40 40) u98 98) u104 104),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4364,Z7717,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R Z5206 u90 90),Z1086,Z1086⟩,⟨Z2213,(R Z5817 u109 109),Z2213,Z2213⟩,⟨Z3328,Z6820,Z3328,Z3328⟩⟩,⟨⟨Z387,Z4688,Z387,Z387⟩,⟨Z1341,(R (R Z5332 u90 90) u109 109),Z1341,Z1341⟩,⟨(R u57 Z2515 57),(R Z6072 u98 98),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z6983,Z3545,Z3545⟩⟩,⟨⟨(R Z677 u30 30),Z4980,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1634,(R Z5456 u109 109),Z1634,Z1634⟩,⟨(R Z2713 u120 120),Z6348,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3778,(R (R (R (R Z7267 u40 40) u75 75) u98 98) u104 104),Z3778,Z3778⟩⟩,⟨⟨Z876,(R (R Z5093 u84 84) u107 107),Z876,Z876⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5625 u109 109),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u121 Z2960 121),(R (R (R Z6612 u40 40) u98 98) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4130 u84 84),(R Z7514 u98 98),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4191 u90 90),Z7586,(R u1 Z14 1)⟩,⟨Z924,(R Z5131 u84 84),Z924,Z924⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5674 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z3092 u64 64),Z6704,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z262,(R (R Z4467 u63 63) u127 127),(R Z7763 u28 28),Z262⟩,⟨Z1123,Z5241,Z1123,Z1123⟩,⟨Z2304,(R (R Z5856 u63 63) u127 127),Z2304,Z2304⟩,⟨Z3388,(R (R Z6864 u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z515 u12 12),(R Z4906 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,(R (R Z5364 u90 90) u107 107),Z1447,Z1447⟩,⟨(R (R Z2612 u98 98) u122 122),Z6168,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3613,(R Z7099 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5025 u107 107) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5502 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6429 u40 40) u104 104),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3854,(R (R Z7327 u40 40) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4252 u63 63) u127 127),(R (R (R Z7607 u40 40) u98 98) u104 104),(R u65 Z30 65)⟩,⟨Z976,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z976,Z976⟩,⟨(R u7 Z1997 7),(R Z5718 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6761 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z298,(R Z4594 u107 107),(R (R Z7834 u40 40) u104 104),Z298⟩,⟨Z1182,(R Z5278 u107 107),Z1182,Z1182⟩,⟨Z2406,Z5960,Z2406,Z2406⟩,⟨Z3451,(R (R Z6896 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z4930,(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u126 Z1542 126),(R (R Z5399 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2658,(R Z6232 u75 75),Z2658,Z2658⟩,⟨Z3656,(R (R Z7166 u40 40) u104 104),Z3656,Z3656⟩⟩,⟨⟨Z787,(R (R (R Z5053 u63 63) u117 117) u127 127),Z787,Z787⟩,⟨Z1773,(R (R Z5551 u107 107) u109 109),Z1773,Z1773⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6488,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3879,Z7416,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4316,Z7684,(R u65 Z62 65)⟩,⟨Z1046,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1046,Z1046⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5752 u63 63) u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),Z6799,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5308 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6020,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3509,(R (R Z6941 u40 40) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R Z650 u109 109),(R Z4958 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1600 u87 87),(R (R Z5430 u63 63) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u56 Z2679 56),Z6292,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3735,(R (R Z7228 u28 28) u75 75),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5077 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5589 u107 107),Z1822,Z1822⟩,⟨(R u57 Z2943 57),(R Z6548 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4080,(R (R Z7480 u40 40) u104 104),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4380,Z7729,(R Z162 u12 12)⟩,⟨(R Z1100 u30 30),Z5211,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2250,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2250,Z2250⟩,⟨Z3341,Z6830,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z4696 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2541 121),Z6092,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R (R Z7027 u40 40) u104 104),Z3563,Z3563⟩⟩,⟨⟨Z689,(R Z4987 u117 117),Z689,Z689⟩,⟨Z1640,(R (R Z5463 u63 63) u127 127),Z1640,Z1640⟩,⟨(R (R Z2718 u84 84) u120 120),Z6360,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3801,(R (R (R Z7286 u40 40) u75 75) u104 104),Z3801,Z3801⟩⟩,⟨⟨Z880,(R (R Z5098 u84 84) u117 117),Z880,Z880⟩,⟨(R Z1869 u104 104),Z5632,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6632,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4148 u84 84),Z7518,(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R Z7590 u28 28),(R u1 Z18 1)⟩,⟨Z941,(R (R (R Z5137 u63 63) u84 84) u127 127),Z941,Z941⟩,⟨(R Z1948 u40 40),(R (R Z5683 u109 109) u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3105,Z6720,Z3105,Z3105⟩⟩,⟨⟨Z269,(R Z4484 u109 109),(R (R Z7787 u40 40) u104 104),Z269⟩,⟨Z1127,Z5247,Z1127,Z1127⟩,⟨Z2316,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2316,Z2316⟩,⟨Z3415,(R (R Z6869 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4913 u84 84) u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1470 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2623,(R Z6184 u75 75),Z2623,Z2623⟩,⟨Z3617,Z7119,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z745 71),(R Z5034 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5517 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2790 62),Z6440,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3861,(R Z7333 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4272 u90 90),(R (R Z7624 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z983,(R (R Z5170 u84 84) u109 109),Z983,Z983⟩,⟨(R u71 Z2021 71),(R (R Z5728 u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3182 62),Z6768,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4600 u107 107),(R (R Z7843 u40 40) u104 104),(R u7 Z317 7)⟩,⟨(R u56 Z1195 56),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2427 u63 63),Z5976,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,(R (R (R Z6912 u40 40) u75 75) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z605,(R Z4938 u90 90),Z605,Z605⟩,⟨Z1555,(R (R Z5404 u90 90) u117 117),Z1555,Z1555⟩,⟨Z2663,Z6245,Z2663,Z2663⟩,⟨Z3670,(R Z7176 u75 75),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z797 76),(R Z5060 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1789,(R Z5559 u109 109),Z1789,Z1789⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6504 u98 98),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3915,Z7433,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4334 u107 107),(R Z7693 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5195 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2194,(R Z5796 u107 107),Z2194,Z2194⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5314 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6040,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3521,Z6959,Z3521,Z3521⟩⟩,⟨⟨Z654,(R (R Z4965 u63 63) u127 127),Z654,Z654⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5442 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u56 Z2683 56),Z6308,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3741,(R (R (R Z7243 u40 40) u75 75) u104 104),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5082 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R Z5599 u107 107),Z1832,Z1832⟩,⟨(R u57 Z2947 57),(R Z6560 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4108 u117 117),(R Z7491 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4400,(R (R (R (R Z7743 u28 28) u40 40) u98 98) u104 104),(R Z190 u84 84)⟩,⟨Z1104,(R Z5218 u117 117),Z1104,Z1104⟩,⟨(R u106 Z2279 106),(R (R Z5828 u109 109) u117 117),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3355,Z6838,Z3355,Z3355⟩⟩,⟨⟨Z440,(R (R Z4708 u63 63) u127 127),Z440,Z440⟩,⟨Z1378,(R (R Z5344 u90 90) u109 109),Z1378,Z1378⟩,⟨Z2560,Z6112,Z2560,Z2560⟩,⟨Z3569,(R Z7038 u75 75),Z3569,Z3569⟩⟩,⟨⟨(R Z703 u110 110),(R Z4994 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1649,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1649,Z1649⟩,⟨Z2731,Z6376,Z2731,Z2731⟩,⟨Z3820,Z7300,Z3820,Z3820⟩⟩,⟨⟨Z885,(R (R Z5106 u84 84) u107 107),Z885,Z885⟩,⟨Z1876,Z5641,Z1876,Z1876⟩,⟨Z3018,Z6652,Z3018,Z3018⟩,⟨(R Z4166 u84 84),(R Z7529 u28 28),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4224 u109 109),(R Z7596 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5142 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z5692 u63 63) u127 127),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z3117,(R (R Z6743 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨Z290,(R (R Z4510 u63 63) u127 127),(R (R (R Z7809 u40 40) u98 98) u104 104),Z290⟩,⟨(R u7 Z1137 7),Z5253,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2351 62),Z5902,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,(R (R Z6876 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4917 u84 84) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1496,(R (R Z5384 u90 90) u107 107),Z1496,Z1496⟩,⟨Z2634,(R Z6200 u75 75),Z2634,Z2634⟩,⟨Z3633,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z758,(R Z5038 u117 117),Z758,Z758⟩,⟨Z1718,Z5525,Z1718,Z1718⟩,⟨(R u126 Z2818 126),(R Z6456 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3866,(R (R (R Z7372 u40 40) u98 98) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4292 u90 90),Z7634,(R u1 Z38 1)⟩,⟨(R Z994 u28 28),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2095 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),Z6778,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4616 u107 107),(R (R Z7847 u40 40) u104 104),(R u71 Z322 71)⟩,⟨(R u56 Z1202 56),Z5292,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5988,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3488,Z6921,Z3488,Z3488⟩⟩,⟨⟨Z620,(R (R Z4943 u90 90) u107 107),Z620,Z620⟩,⟨Z1564,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1564,Z1564⟩,⟨(R u56 Z2667 56),Z6260,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3703,(R Z7185 u75 75),Z3703,Z3703⟩⟩,⟨⟨Z804,(R Z5067 u84 84),Z804,Z804⟩,⟨(R Z1813 u107 107),(R (R Z5571 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6516 u40 40) u104 104),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3966,(R Z7446 u28 28),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4348,Z7701,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R Z5200 u90 90) u109 109),Z1076,Z1076⟩,⟨Z2204,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2204,Z2204⟩,⟨Z3323,Z6812,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4672 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5319 u90 90) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2506 u104 104) u110 110),Z6056,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3528,Z6973,Z3528,Z3528⟩⟩,⟨⟨Z667,Z4972,Z667,Z667⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5449,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2694,Z6328,Z2694,Z2694⟩,⟨Z3760,(R (R Z7253 u28 28) u75 75),Z3760,Z3760⟩⟩,⟨⟨Z859,(R Z5088 u84 84),Z859,Z859⟩,⟨(R Z1843 u40 40),(R (R Z5607 u63 63) u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2956 121),(R (R Z6584 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4120 u63 63) u127 127),Z7501,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4420 u63 63) u127 127),(R Z7751 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5224,Z1108,Z1108⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z5839 u117 117),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3373,(R Z6844 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1391 u75 75),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2582,Z6136,Z2582,Z2582⟩,⟨Z3589,Z7056,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5001 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,(R (R Z5484 u109 109) u117 117),Z1654,Z1654⟩,⟨Z2740,Z6400,Z2740,Z2740⟩,⟨Z3828,Z7309,Z3828,Z3828⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R Z5654 u107 107),Z1888,Z1888⟩,⟨(R u57 Z3032 57),Z6668,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4175 u84 84) u117 117),Z7572,(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32999 ok32999)
