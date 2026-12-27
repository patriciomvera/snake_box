import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37492 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162479) (lf 891813890684928012) (lf 155653)) (node (lf 3288653833) (lf 1035933474257109016) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 15435874362) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 1130488178797658132) (lf 17114718443) (lf 17114718443))) (node (node (lf 80999653353768227677749252) (lf 85765799510027) (lf 7674593214670058078230) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 10469457948) (lf 12819243183) (lf 12819243183)) (node (lf 6376054807) (lf 9150593972437638709312) (lf 6376054807) (lf 6376054807)) (node (lf 17114800375) (lf 134702523793446) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704491029) (lf 125351036928011) (lf 855785096081817648) (lf 5704491029)) (node (lf 12886417590) (lf 900814489246040108) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 17046683734) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 1130525565817438282) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 139646433148939) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 8265042165009354391606) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 9150639022727563657306) (lf 15504007367) (lf 15504007367)) (node (lf 3522871) (lf 101166881308680) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3473785) (lf 828744804740546580) (lf 1597575)) (node (lf 8633859947400709554314) (lf 15301640216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 139646433148986) (lf 14966972619) (lf 14966972619)) (node (lf 1958097) (lf 1130493676490096662) (lf 1958097) (lf 1958097))) (node (node (lf 81605370723245044590002182) (lf 819749699509993516) (lf 828755800259641370) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 128653330300956) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839069209) (lf 139651399532616) (lf 5839069209) (lf 5839069209)) (node (lf 2089211) (lf 1130507971483648042) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546408279781031942) (lf 1116998269764829248) (lf 936857586492899398) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 954857684774584364) (lf 12684992669) (lf 12684992669)) (node (lf 140202699612367) (lf 136354877866086) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195157) (lf 765693303332175880) (lf 3195157) (lf 3195157))) (node (node (lf 15033958544) (lf 1144042957273284714) (lf 15033958544) (lf 15033958544)) (node (lf 954873085387358340) (lf 8412670160794827784246) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504023753) (lf 137998641561608) (lf 15504023753) (lf 15504023753)) (node (lf 3547567) (lf 891820483057057800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 7010510426915794632724) (lf 4630683653)) (node (lf 97318390292645) (lf 126450683002904) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399313) (lf 1144042956669141050) (lf 14027399313) (lf 14027399313)) (node (lf 679987) (lf 1130496975293464602) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 1053936877918584843) (lf 7674638258362913259556) (lf 5435957257)) (node (lf 3422855189) (lf 8634103132980131954716) (lf 3422855189) (lf 3422855189)) (node (lf 1794139) (lf 8412697192288196706376) (lf 1794139) (lf 1794139)) (node (lf 1126034063100707004) (lf 1130517867491098672) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 50031738740763) (lf 14630871130) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117039) (lf 8412724198492798189612) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181475939) (lf 9371954912317672259668) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 882787994900283400) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 94563771711512) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 8486511180285328752694) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288176133265261609034) (lf 134703328296968) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3211601) (lf 7305577262904345001996) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1677795333) (lf 9328836632) (lf 7674737328758622568468) (lf 1677795333)) (node (lf 8707709976289488486540) (lf 1144039658134208536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 128655746220096) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 134702523777060) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1053942377423388726) (lf 7305703377987562766374) (lf 10403094675)) (node (lf 105015777091751) (lf 954857684640153644) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 9371999941716876279880) (lf 122610245001371) (lf 122610245001371)) (node (lf 9408965512754617893054) (lf 1130517868430622782) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164980977407000588) (lf 1053958870366240852) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575609) (lf 1035927976698921014) (lf 12953575609) (lf 12953575609)) (node (lf 1603336999258325028) (lf 1035953265466703958) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326251) (lf 882795691481792520) (lf 3326251) (lf 3326251))) (node (node (lf 3691307043) (lf 109955995090968) (lf 3691307043) (lf 3691307043)) (node (lf 14027399367) (lf 1116998268757737530) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 1130494775330652172) (lf 7315693613) (lf 7315693613)) (node (lf 3342687) (lf 8191048000041778364428) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 8191210129628363997196) (lf 548875)) (node (lf 162730942431240) (lf 13422362648) (lf 162730942431240) (lf 162730942431240)) (node (lf 7449747535) (lf 116554004594746) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 1130496974890811412) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049477) (lf 10470121500) (lf 828759098526138390) (lf 95118293049477)) (node (lf 16040452267) (lf 1144000075715264540) (lf 16040452267) (lf 16040452267)) (node (lf 65427317907527) (lf 9371981922920320254016) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783927) (lf 1130507971215212582) (lf 17114783927) (lf 17114783927))) (node (node (lf 85771907383428) (lf 136348770959418) (lf 7231979457584931782704) (lf 85771907383428)) (node (lf 136352328261814) (lf 8486403088396713525292) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 128657491050586) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 1130534362313244752) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1035947770123173978) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 9150485880549023481910) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 9371972933313251541088) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 936845484885409800) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3375485) (lf 6125057704176870785044) (lf 1335443)) (node (lf 1417261) (lf 17046683672) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1053962166686400570) (lf 16040845519) (lf 16040845519)) (node (lf 1941681) (lf 1103478675795738646) (lf 1941681) (lf 1941681))) (node (node (lf 1695889) (lf 11543085067) (lf 999900282681540634) (lf 1695889)) (node (lf 12953460909) (lf 8412670146501176623132) (lf 12953460909) (lf 12953460909)) (node (lf 6510256153) (lf 8486457146985404858440) (lf 6510256153) (lf 6510256153)) (node (lf 1007709) (lf 1103496269324222506) (lf 1007709) (lf 1007709))) (node (node (lf 12215050374) (lf 109960223178824) (lf 1071978769453793374) (lf 12215050374)) (node (lf 69823350956091) (lf 8634031084182186917932) (lf 69823350956091) (lf 69823350956091)) (node (lf 139653010940110) (lf 139654620758136) (lf 139653010940110) (lf 139653010940110)) (node (lf 3211543) (lf 882786895388639240) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 900805692213133336) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404100) (lf 981884780365398070) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040037) (lf 134701180551176) (lf 2040037) (lf 2040037)) (node (lf 3211591) (lf 999907975236206600) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 94560952975371) (lf 828759098391920660) (lf 13221601413)) (node (lf 95119232770189) (lf 1008926169741606936) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 900825484362317888) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 1130511268944838682) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1144008872681259052) (lf 936849888569327652) (lf 14026940557)) (node (lf 20669825044) (lf 819749694074175532) (lf 20669825044) (lf 20669825044)) (node (lf 52232909905947) (lf 9371927884122838220872) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902529118) (lf 134703329247300) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590957989897410068490) (lf 15301959780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139650863194286) (lf 8634103141776224976940) (lf 139650863194286) (lf 139650863194286)) (node (lf 15772459235) (lf 9371999948313946046548) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 738675003700232200) (lf 3260711) (lf 3260711))) (node (node (lf 6778363941) (lf 1116987273641295896) (lf 6778363941) (lf 6778363941)) (node (lf 4899528773) (lf 9371972910223507357750) (lf 4899528773) (lf 4899528773)) (node (lf 131407411962059) (lf 138002265882632) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490133) (lf 8781316788803793485836) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760533807327459983364) (lf 123151744958475) (lf 828747003898052630) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 1144042956669141016) (lf 3288719403) (lf 3288719403)) (node (lf 6241820741) (lf 8265096213702441074752) (lf 6241820741) (lf 6241820741)) (node (lf 2007253) (lf 1130507971080994852) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 109960223064122) (lf 891813892429758502) (lf 12013723795)) (node (lf 105015642841255) (lf 1053936877918699564) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029609626) (lf 123159530176596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 1103492972534120516) (lf 3227907) (lf 3227907))) (node (node (lf 12684861595) (lf 119852807929867) (lf 12684861595) (lf 12684861595)) (node (lf 12953559217) (lf 7379562420672666271798) (lf 12953559217) (lf 12953559217)) (node (lf 15369789605) (lf 1144040757645852758) (lf 15369789605) (lf 15369789605)) (node (lf 3457325) (lf 999889283538255880) (lf 3457325) (lf 3457325))) (node (node (lf 6912663591) (lf 119852807700504) (lf 6912663591) (lf 6912663591)) (node (lf 58829979607107) (lf 981894675969933370) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941733) (lf 1130500272888872972) (lf 1941733) (lf 1941733)) (node (lf 3391845) (lf 828753600296828940) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 8191264172823892541452) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 1026930672914726936) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1053958868151468090) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 1130507970007253012) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 774704907479523466) (lf 85767678558219) (lf 1071957876451164182) (lf 774704907479523466)) (node (lf 8781505959783715651750) (lf 8265042150715703230492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510272597) (lf 116561655005256) (lf 6510272597) (lf 6510272597)) (node (lf 25233924214) (lf 1130514568285077542) (lf 25233924214) (lf 25233924214))) (node (node (lf 954848892909928580) (lf 900825487650652224) (lf 7305793455477668479024) (lf 954848892909928580)) (node (lf 34638576050203) (lf 11543429164) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 126458870415456) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 747674506507681800) (lf 3326221) (lf 3326221))) (node (node (lf 12953297041) (lf 1144034160575987723) (lf 12953297041) (lf 12953297041)) (node (lf 11953868501719538221060) (lf 119858981978166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143526599) (lf 9150639026026098540640) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277119) (lf 108863999754248) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3473789) (lf 7010501419716539875348) (lf 872488965)) (node (lf 59926403964941) (lf 1026937269984591896) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513254010252492816) (lf 1117015860944044090) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007735) (lf 1130507970141470742) (lf 1007735) (lf 1007735))) (node (node (lf 1695879) (lf 94563771711499) (lf 7305658340891777351716) (lf 1695879)) (node (lf 1466419) (lf 9371900838335818137628) (lf 1466419) (lf 1466419)) (node (lf 8120967241) (lf 981894675970048072) (lf 8120967241) (lf 8120967241)) (node (lf 2056413) (lf 134702523875376) (lf 2056413) (lf 2056413))) (node (node (lf 1677910025) (lf 1035937874518523976) (lf 8191246185913173721150) (lf 1677910025)) (node (lf 69823216705591) (lf 1008900880974135340) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 1053958868151484500) (lf 6510338129) (lf 6510338129)) (node (lf 3326231) (lf 1071938082556772360) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 1026906483658555416) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 1053942375477067830) (lf 56630687883331) (lf 56630687883331)) (node (lf 136354878750920) (lf 134701583253512) (lf 136354878750920) (lf 136354878750920)) (node (lf 3342663) (lf 5682263784414951669772) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3892510731) (lf 855785094202769428) (lf 1105927)) (node (lf 97318390243469) (lf 1026943867054456856) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 9150485886046581620800) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 1130525562596212762) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 900819990092513334) (lf 8191237164420267802660) (lf 1204243)) (node (lf 34638307581975) (lf 819749695953223724) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 9150593976835685220424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388959) (lf 134704134553680) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 119857237680266) (lf 16643981319) (lf 119857237680266) (lf 119857237680266)) (node (lf 175926223028272) (lf 9150638997438796218412) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1035947767908483158) (lf 15504007363) (lf 15504007363)) (node (lf 3424553) (lf 101165404733448) (lf 3424553) (lf 3424553))) (node (node (lf 125905692565637) (lf 12214255640) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528713) (lf 900825483422728250) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234498250) (lf 138003608223752) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342681) (lf 6493929530858903093260) (lf 3342681) (lf 3342681)))) (node (node (node (lf 352267) (lf 126452897726488) (lf 6272631657866327261206) (lf 352267)) (node (lf 3154468903) (lf 8264916049926136627228) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1008911876090413120) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 1130514568150859812) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 116553870163979) (lf 1071957877524906022) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 8043645201829859950636) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 136353669906516) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 1130514570432561222) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186381) (lf 123154631229526) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294659) (lf 8412580088802280210486) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 8412724223781565628506) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 855775192826560520) (lf 3391797) (lf 3391797))) (node (node (lf 127005875364007) (lf 128649974464536) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 1053952271081603130) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 1103489670241091596) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359079) (lf 7010528436916257636364) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 6051207677487115059220) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 14227767320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 123151745466426) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452463) (lf 1130525562193559572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647185) (lf 1026906486276390940) (lf 828753601236353050) (lf 647185)) (node (lf 4362477613) (lf 10469687324) (lf 4362477613) (lf 4362477613)) (node (lf 6510272585) (lf 125357748158536) (lf 6510272585) (lf 6510272585)) (node (lf 1040507) (lf 1130534359494672422) (lf 1040507) (lf 1040507))) (node (node (lf 47830836387863) (lf 105558888153099) (lf 999903583229689918) (lf 47830836387863)) (node (lf 11585104751532957843482) (lf 126455380754476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658228184424664121374) (lf 126459138850916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 909804095508938760) (lf 3260687) (lf 3260687))) (node (node (lf 12886179984) (lf 1144037459983581280) (lf 12886179984) (lf 12886179984)) (node (lf 125908377215173) (lf 136351656640566) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 9371999957110039068772) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408193) (lf 882809985133166600) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7674584206371291693076) (lf 1409392645)) (node (lf 59926403915789) (lf 1144030862041055256) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 1053968763756265530) (lf 14027448521) (lf 14027448521)) (node (lf 1007699) (lf 1130525562327777302) (lf 1007699) (lf 1007699))) (node (node (lf 1140957193) (lf 1008900880973791243) (lf 7010555471708161441828) (lf 1140957193)) (node (lf 3959873587) (lf 8412697168098940895260) (lf 3959873587) (lf 3959873587)) (node (lf 12691792315561036808216) (lf 1053952271081717832) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2007229) (lf 1103490772168654896) (lf 2007229) (lf 2007229))) (node (node (lf 32437673631771) (lf 14227767307) (lf 8781587036667273412678) (lf 32437673631771)) (node (lf 96114251527134608588390430) (lf 1144008871808516140) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305041) (lf 8634058127770183745620) (lf 15101305041) (lf 15101305041)) (node (lf 3277083) (lf 765694402843820040) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 1144000075715018776) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8634058111277509328950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 16443179016) (lf 61030076801099) (lf 61030076801099)) (node (lf 3260747) (lf 6493920523659648335884) (lf 3260747) (lf 3260747)))) (node (node (node (lf 581639) (lf 1138712) (lf 999900282278887444) (lf 581639)) (node (lf 130303739076749) (lf 1144037459110920216) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 119859653066816) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 1103475378200330276) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 100064886964278) (lf 8191264186018032074788) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 9371765739143089799212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350219) (lf 8634112164368642523208) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148555360443678942) (lf 138004682702958) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15944730714125) (lf 116554004594699) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 12214288438) (lf 106115691421881) (lf 106115691421881)) (node (lf 8634112179769926238370) (lf 1026943867054456918) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195179) (lf 765702099425329160) (lf 3195179) (lf 3195179))) (node (node (lf 125355399856260) (lf 1053942375476805656) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436416009) (lf 981890277923356730) (lf 5436416009) (lf 5436416009)) (node (lf 9224444022773874507946) (lf 1130484879725854732) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3490139) (lf 6272586616372495335436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1400971) (lf 136348502523928) (lf 6494001593950499291158) (lf 1400971)) (node (lf 7449468967) (lf 100066027552796) (lf 7449468967) (lf 7449468967)) (node (lf 1098995421161226388) (lf 8412697187890150195264) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800631) (lf 1130534359360454692) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190542357) (lf 119855827861562) (lf 828759099868315690) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 9150449846254446313516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 15301640278) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 1130525565549002822) (lf 3547567) (lf 3547567))) (node (node (lf 14832345237) (lf 126450683002891) (lf 14832345237) (lf 14832345237)) (node (lf 13356277955) (lf 109963377180726) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 9371972930014716657754) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522869) (lf 999890383049900040) (lf 3522869) (lf 3522869))) (node (node (lf 1035927981531652230) (lf 954868679756480536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576127045770) (lf 704570) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13503516619794991923246) (lf 1130517865075179532) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359083) (lf 8781415867995595816972) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 936849886958714892) (lf 548869)) (node (lf 3288637449) (lf 1053947873035026456) (lf 3288637449) (lf 3288637449)) (node (lf 5436465227) (lf 15704342586) (lf 5436465227) (lf 5436465227)) (node (lf 16040943823) (lf 1103472078591655956) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 85771235573788) (lf 6494019608349008805910) (lf 9887580933094851559428)) (node (lf 16040468655) (lf 1026906483658801180) (lf 16040468655) (lf 16040468655)) (node (lf 5839052823) (lf 8634103152771341254720) (lf 5839052823) (lf 5839052823)) (node (lf 16712130791) (lf 101166210834470) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980732527781374738436) (lf 126452897726522) (lf 891813893100847152) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 8043681230626878980140) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 123159932829786) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 1130534361910591562) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 139647305891926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 8412616117599299239990) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 9371999951612480929882) (lf 15504007335) (lf 15504007335)) (node (lf 3359035) (lf 882802288551657480) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3539321) (lf 7010438369321756573716) (lf 1204363)) (node (lf 1053937981860438154) (lf 15435874328) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040714443) (lf 1008926169741606970) (lf 16040714443) (lf 16040714443)) (node (lf 1958065) (lf 1103473178237517846) (lf 1958065) (lf 1958065))) (node (node (lf 1187979) (lf 94561892663307) (lf 7305676349792728727578) (lf 1187979)) (node (lf 11879702701) (lf 136349911810076) (lf 11879702701) (lf 11879702701)) (node (lf 8120885273) (lf 954873077937373256) (lf 8120885273) (lf 8120885273)) (node (lf 2056427) (lf 1103489672254357546) (lf 2056427) (lf 2056427))) (node (node (lf 100065692762246) (lf 1116998270033264704) (lf 999907981276201030) (lf 100065692762246)) (node (lf 105565801250972) (lf 8265096202707324796972) (lf 105565801250972) (lf 105565801250972)) (node (lf 123160269373646) (lf 139653412798566) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227925) (lf 792714901499052040) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 1144042957541720170) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 8486457137089800208438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040039) (lf 137998775795720) (lf 2040039) (lf 2040039)) (node (lf 3195205) (lf 936856480001851400) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 85770966892568) (lf 7305658332095684329492) (lf 4630814725)) (node (lf 103915728511147) (lf 128649974693912) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206673) (lf 1144050653250650170) (lf 15101206673) (lf 15101206673)) (node (lf 13651140118577370775602) (lf 1130500273828397082) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5436219409) (lf 1053936880133685292) (lf 855785095276511268) (lf 5436219409)) (node (lf 20669939748) (lf 9150611967044938924060) (lf 20669939748) (lf 20669939748)) (node (lf 52233044189259) (lf 8486484168583169130568) (lf 52233044189259) (lf 52233044189259)) (node (lf 2089087) (lf 1130525564072607792) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 15033491552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551833775) (lf 8486511174787770613804) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778806339) (lf 8634103163766457532500) (lf 6778806339) (lf 6778806339)) (node (lf 3490077) (lf 891795194289242120) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 981879282806915096) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 8634085132875273601078) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609002) (lf 138001863180296) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3244369) (lf 7453151215494289850380) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1677860873) (lf 119852807421963) (lf 8191246162823429537812) (lf 1677860873)) (node (lf 8707709974640019669132) (lf 1053968763756265496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933397) (lf 136352327729216) (lf 5704933397) (lf 5704933397)) (node (lf 9224480056518695862450) (lf 101166076616740) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 1053942377691824182) (lf 7674638259462424887334) (lf 12013707411)) (node (lf 105015777091735) (lf 94563771826220) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 9372062992111659581512) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 1130525565012131902) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873654419468) (lf 1144030862041055243) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575601) (lf 1053942375476838454) (lf 12953575601) (lf 12953575601)) (node (lf 13134568224772871192612) (lf 1053967664244621398) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375405) (lf 891802890870751240) (lf 3375405) (lf 3375405))) (node (node (lf 6912532515) (lf 475160) (lf 6912532515) (lf 6912532515)) (node (lf 14027399365) (lf 13422362682) (lf 14027399365) (lf 14027399365)) (node (lf 1941739) (lf 1103475376589717516) (lf 1941739) (lf 1941739)) (node (lf 3490145) (lf 8781343810401557757964) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 7453376395475658784780) (lf 286739)) (node (lf 1400875) (lf 954873077803057176) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 981901273039798330) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 1130500273425743892) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 954848891969896476) (lf 7305703369191469744150) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 105563585773596) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 9150639008433912496192) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 1103489671985922086) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 139647037456442) (lf 7305766433879904206896) (lf 954848892909928580)) (node (lf 16644571321) (lf 8633977040986658373676) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701915) (lf 136354072559706) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 1130534363252768862) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1053962168901124186) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 9371846809433940754486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 8634112177562782056544) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 1071953475719790600) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3391869) (lf 6272631656766815633428) (lf 1597587)) (node (lf 26941055131685) (lf 116554004594712) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1117012562409111610) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906513073) (lf 1130500273559961622) (lf 15906513073) (lf 15906513073))) (node (node (lf 1433739) (lf 11543863340) (lf 8191210137324945391642) (lf 1433739)) (node (lf 11879686289) (lf 8486457122796149047324) (lf 11879686289) (lf 11879686289)) (node (lf 8120868937) (lf 8634031099575349706824) (lf 8120868937) (lf 8120868937)) (node (lf 893021) (lf 1130517867088445482) (lf 893021) (lf 893021))) (node (node (lf 100065692762246) (lf 1008916276754251848) (lf 7305793463174249873470) (lf 100065692762246)) (node (lf 69823350956087) (lf 9150539918246993887276) (lf 69823350956087) (lf 69823350956087)) (node (lf 139652943790286) (lf 981901273039814740) (lf 139652943790286) (lf 139652943790286)) (node (lf 3227927) (lf 891794094777597960) (lf 3227927) (lf 3227927))) (node (node (lf 3422871587) (lf 10469212184) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1008906378532274230) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 137999715434504) (lf 1876169) (lf 1876169)) (node (lf 3227975) (lf 1071965570347876360) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 94567328481304) (lf 7010555462912068419604) (lf 11074183301)) (node (lf 103915460059277) (lf 1026940568519524376) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 8265042170506912530496) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 1130512368456482842) (lf 2007251) (lf 2007251))) (node (node (lf 1450129) (lf 100064618299446) (lf 999900283352629284) (lf 1450129)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 8412724213885960978504) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529086) (lf 134703463465030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120407060603027) (lf 15435874315) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287656622) (lf 9150611975841031946284) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15369789635) (lf 9372062998708729348180) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 747682203089190920) (lf 3309863) (lf 3309863))) (node (node (lf 827429) (lf 100059450884120) (lf 827429) (lf 827429)) (node (lf 40136939708425) (lf 9371981917422762115126) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 134704133701640) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539285) (lf 6051207673089068548108) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 123154631229464) (lf 7010456384819777716246) (lf 1138699)) (node (lf 3288719399) (lf 1144050653250650136) (lf 3288719399) (lf 3288719399)) (node (lf 5704818709) (lf 9150539929242110165056) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 1103489671851704356) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 109955995090955) (lf 909828290939273254) (lf 14161207443)) (node (lf 105015642841239) (lf 1116987273641410604) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224362949183415074970) (lf 125358553464916) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 1103496271069052996) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 119856096297046) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526449) (lf 105565330604086) (lf 12953526449) (lf 12953526449)) (node (lf 15906676933) (lf 1117021358502264918) (lf 15906676933) (lf 15906676933)) (node (lf 3522861) (lf 1071946878649925640) (lf 3522861) (lf 3522861))) (node (node (lf 88859811120685952352403462) (lf 123151745237016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 1008916274136809530) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941677) (lf 134702523580428) (lf 1941677) (lf 1941677)) (node (lf 3424613) (lf 7453232280287582666764) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 8781559983183671934988) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 1035937872303685656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1117009263874179130) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485263) (lf 1130512368053829652) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 774704907278172292) (lf 85771235803164) (lf 7305766419586253045782) (lf 774704907278172292)) (node (lf 1450033) (lf 8412616103305648078876) (lf 1450033) (lf 1450033)) (node (lf 5839167561) (lf 13422477384) (lf 5839167561) (lf 5839167561)) (node (lf 16712130745) (lf 1103496269055787046) (lf 16712130745) (lf 16712130745))) (node (node (lf 116558702747780) (lf 12885426187) (lf 8191246178216592326704) (lf 116558702747780)) (node (lf 32439015923739) (lf 119858310889516) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 128657893703776) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 765688905285599240) (lf 3162383) (lf 3162383))) (node (node (lf 15100780689) (lf 1144034161448697946) (lf 15100780689) (lf 15100780689)) (node (lf 11953940559313576148996) (lf 123157516910646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008828350631) (lf 9372063005305799114848) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309887) (lf 114361557975048) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 7231862348601457147924) (lf 1409359877)) (node (lf 26941055082509) (lf 1035944469373550616) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076880) (lf 1144037459110920250) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974947) (lf 1130512368188047382) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 94567328825388) (lf 7674593222366639472676) (lf 1695919)) (node (lf 450611) (lf 981870486714236956) (lf 450611) (lf 450611)) (node (lf 6510157849) (lf 1008916274136924232) (lf 6510157849) (lf 6510157849)) (node (lf 2056381) (lf 138001058758704) (lf 2056381) (lf 2056381))) (node (node (lf 1677893641) (lf 1053952273028038728) (lf 7674737355146901635140) (lf 1677893641)) (node (lf 69823216705583) (lf 1026915279752052780) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457348688) (lf 1117009263874195540) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490073) (lf 693636807732150280) (lf 3490073) (lf 3490073))) (node (node (lf 12013838499) (lf 1035913683047514136) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1116992771199778870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 138000118136840) (lf 1925227) (lf 1925227)) (node (lf 3408201) (lf 6051198665889813790732) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 9328607256) (lf 882806691967041556) (lf 73735)) (node (lf 103915728511117) (lf 1035951066443415576) (lf 103915728511117) (lf 103915728511117)) (node (lf 102157552558725185994768402) (lf 9371846814931498893376) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023635) (lf 1130534358689366042) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 12214951990) (lf 7674737337554715590692) (lf 1543675923)) (node (lf 65425170161703) (lf 8264961094718503436332) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357895706) (lf 9371954905720602493000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388927) (lf 138002669437008) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 981870491076804746) (lf 16644104312) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926223028272) (lf 9371999926323713490988) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1053962166686400598) (lf 15504007331) (lf 15504007331)) (node (lf 3457321) (lf 855768595756695560) (lf 3457321) (lf 3457321))) (node (node (lf 94569074278532) (lf 100061329932312) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416069) (lf 12885426234) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234498218) (lf 138004682096648) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3359067) (lf 7010438364923710062604) (lf 3359067) (lf 3359067)))) (node (node (node (lf 614411) (lf 126453166161944) (lf 6493992586751244533782) (lf 614411)) (node (lf 4228243499) (lf 8633850931400998748188) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 1026926274868330560) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 1103496268921569316) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 116557561364538) (lf 7305793449980110340134) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 139652204838996) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 1103496271203270726) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 125351037157387) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 8486367065097252634678) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 9150593986731289870426) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 882796790993436680) (lf 3424565) (lf 3424565))) (node (node (lf 819750800901554310) (lf 139646432919576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 1117002666804314170) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833839) (lf 1130512367516958732) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408231) (lf 7305676342096147333132) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 6124994653782087483412) (lf 1597573)) (node (lf 129204361732267) (lf 704536) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 125351037157434) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 1130534358286712852) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 253963) (lf 1035913685531148316) (lf 7305658335394219212826) (lf 253963)) (node (lf 3288702993) (lf 119857237147676) (lf 3288702993) (lf 3288702993)) (node (lf 8120967255) (lf 126457259802696) (lf 8120967255) (lf 8120967255)) (node (lf 1007723) (lf 1103478677137915946) (lf 1007723) (lf 1007723))) (node (node (lf 47832447000599) (lf 1008911876090232843) (lf 1071961177267748926) (lf 47832447000599)) (node (lf 11585104749883086422042) (lf 128654404042796) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658223678075989245982) (lf 128658162139236) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293455) (lf 675621309442588680) (lf 3293455) (lf 3293455))) (node (node (lf 15033663632) (lf 1144040758250029158) (lf 15033663632) (lf 15033663632)) (node (lf 117111478853765) (lf 139650191573046) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 9372063010803357253738) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440961) (lf 891817184522125320) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 8191093040436098662420) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 119852807929880) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206735) (lf 1117019159478976570) (lf 15101206735) (lf 15101206735)) (node (lf 1007667) (lf 1130534358420930582) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 1008900883859898412) (lf 7231916400593078714404) (lf 3288473613)) (node (lf 12282388643) (lf 9150566931048665137180) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449786155032) (lf 1117002666804428872) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1941725) (lf 1130512369932877872) (lf 1941725) (lf 1941725))) (node (node (lf 32437539397651) (lf 14228217940) (lf 32437539397651) (lf 32437539397651)) (node (lf 96114251522628260181950494) (lf 8486484153190006341676) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709958095056) (lf 9150566961834990714964) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293467) (lf 792716001010696200) (lf 3293467) (lf 3293467))) (node (node (lf 15235080355) (lf 900814488306286616) (lf 15235080355) (lf 15235080355)) (node (lf 927851487757353094) (lf 9150566945342316298294) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076801067) (lf 16845832200) (lf 61030076801067) (lf 61030076801067)) (node (lf 3293515) (lf 828743704692031500) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 116557292929048) (lf 1071957876316946452) (lf 1237127)) (node (lf 6936768500368374268044) (lf 1035953265466703896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 123158187999296) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 1130496975964553252) (lf 2056371) (lf 2056371))) (node (node (lf 3422773267) (lf 981884783653765174) (lf 8191291207615796346916) (lf 3422773267)) (node (lf 11437512780695877238806) (lf 864785690750566444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350171) (lf 9150620998433449492552) (lf 122610379350171) (lf 122610379350171)) (node (lf 1148555360443678910) (lf 1130511271360757822) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 51129237069837) (lf 116557561380948) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115691421873) (lf 954863182198292534) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 1053965465221333078) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 792723697592205320) (lf 3244331) (lf 3244331))) (node (node (lf 1026915284114751620) (lf 1116992771199516696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101424440460528091144) (lf 1026926274868150330) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1941613) (lf 1130488178260787212) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 828747003226963980) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1663115) (lf 139647305891864) (lf 828753600967917590) (lf 1663115)) (node (lf 7449600047) (lf 819740899860201500) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 8486484164185122619456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 1130496976098770982) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677893637) (lf 119852807700491) (lf 855785095679164458) (lf 1677893637)) (node (lf 9076653869361651826838) (lf 9371810775139363586092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 15435874390) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 1130534361642156102) (lf 3383707) (lf 3383707))) (node (node (lf 12684861581) (lf 128652189450326) (lf 12684861581) (lf 12684861581)) (node (lf 13624713411) (lf 7822320307239519846454) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 8634112174264247173210) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359031) (lf 792726996127137800) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 105558888153112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212746) (lf 14630469690) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13503584176538181550126) (lf 1130525561656688652) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391851) (lf 828759097855049740) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155659) (lf 3260783) (lf 1071957875780075532) (lf 155659)) (node (lf 162730942447652) (lf 1116998268757737496) (lf 162730942447652) (lf 162730942447652)) (node (lf 5436465223) (lf 16643981370) (lf 5436465223) (lf 5436465223)) (node (lf 16040943791) (lf 1130493676355878932) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652990688889487364) (lf 900805696709787676) (lf 828755799991205910) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 1053928081825677340) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 9371972915721065496640) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130743) (lf 138001058676774) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 128651921014842) (lf 936849889374634032) (lf 117108525670547)) (node (lf 136352328261814) (lf 8265042159511796252716) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 125358956118106) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 1130525566220091472) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 1008926169741606923) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 8486403093894271664182) (lf 15235342531) (lf 15235342531)) (node (lf 16577847527) (lf 8486529217773582450784) (lf 16577847527) (lf 16577847527)) (node (lf 3391803) (lf 891809487940616200) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3187075) (lf 8191029990041315360788) (lf 1335435)) (node (lf 1053936882281627786) (lf 15704342552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972615) (lf 1026940568519524410) (lf 14966972615) (lf 14966972615)) (node (lf 16040730801) (lf 1130494776001740822) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187975) (lf 864785690750451723) (lf 7453250302382673575962) (lf 1187975)) (node (lf 12953460911) (lf 139648446742556) (lf 12953460911) (lf 12953460911)) (node (lf 6510256201) (lf 8265096218100487585864) (lf 6510256201) (lf 6510256201)) (node (lf 2056411) (lf 1130512369530224682) (lf 2056411) (lf 2056411))) (node (node (lf 10134634630) (lf 1144019867529101376) (lf 1071965575314260038) (lf 10134634630)) (node (lf 1564735) (lf 8412670155297269645356) (lf 1564735) (lf 1564735)) (node (lf 139653010940122) (lf 136355146301546) (lf 139653010940122) (lf 139653010940122)) (node (lf 3277077) (lf 101165002031112) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 774704900767711256) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 9150539923744552026166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892553) (lf 134700509380616) (lf 1892553) (lf 1892553)) (node (lf 3342661) (lf 999906875724562440) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 85763786211339) (lf 6494019607249497178132) (lf 10000375941)) (node (lf 97318390292621) (lf 136347495612440) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 109964048269376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 138001058578458) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 1116987274916986924) (lf 891813892295540772) (lf 1187981)) (node (lf 20669939732) (lf 9150638988642703196188) (lf 20669939732) (lf 20669939732)) (node (lf 52233044189211) (lf 8634058121173113978952) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826975096895) (lf 1130534360165761072) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 85232590831888008332066826) (lf 15033524320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 9150593961442522431532) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181492323) (lf 9150611997831264501844) (lf 7181492323) (lf 7181492323)) (node (lf 3522845) (lf 936831191234035720) (lf 3522845) (lf 3522845))) (node (node (lf 6778298403) (lf 1026915279751708696) (lf 6778298403) (lf 6778298403)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 134703462531080) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342673) (lf 7674512144379207122956) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4899086345) (lf 119856096296984) (lf 6051225692985136201750) (lf 4899086345)) (node (lf 8707709976289488437388) (lf 1144040757645852696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995625029) (lf 139650862661696) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040053) (lf 138001058660388) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 1144014369970962486) (lf 855785095410728998) (lf 14161191059)) (node (lf 101717107859607) (lf 981879282807029804) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 14227783764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 1130534361105285182) (lf 3195139) (lf 3195139))) (node (node (lf 10537361557) (lf 1144030862913814612) (lf 10537361557) (lf 10537361557)) (node (lf 106115557171377) (lf 1116992771199549494) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603340847750348836) (lf 1144039658134208598) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3391789) (lf 909817289648668680) (lf 3391789) (lf 3391789))) (node (node (lf 3691372583) (lf 116553870163992) (lf 3691372583) (lf 3691372583)) (node (lf 114362699792580) (lf 954873077803057210) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906726117) (lf 1130496974353940492) (lf 15906726117) (lf 15906726117)) (node (lf 3514795) (lf 6125057699778824273932) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 8191246158425383026700) (lf 548883)) (node (lf 58827026571307) (lf 109956934729752) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1008922871206674490) (lf 6375989323) (lf 6375989323)) (node (lf 17114718415) (lf 134702523645972) (lf 17114718415) (lf 17114718415))) (node (node (lf 702640716170477700) (lf 954848888546885643) (lf 8191147084731138834454) (lf 702640716170477700)) (node (lf 16040452263) (lf 109961632350236) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907479) (lf 9371999937318829768768) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144050661371723958) (lf 1103490771497566246) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 116558702747794) (lf 139646432919563) (lf 7674701315354766327856) (lf 116558702747794)) (node (lf 34638576115755) (lf 9150485875051465343020) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701911) (lf 139652607492186) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 666609712007053320) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 1144034160575987719) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 116560447045686) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 9150621011627589025888) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 104465953177608) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3416479) (lf 6493992585651732906004) (lf 1597603)) (node (lf 26941055131661) (lf 981901273039798296) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1144034160575987770) (lf 1712209) (lf 1712209)) (node (lf 1712305) (lf 134702523662358) (lf 1712305) (lf 1712305))) (node (node (lf 1695883) (lf 954857684640038923) (lf 6494001601647080685604) (lf 1695883)) (node (lf 12953460881) (lf 8634031075386093895708) (lf 12953460881) (lf 12953460881)) (node (lf 5704851481) (lf 9150539933640156676168) (lf 5704851481) (lf 5704851481)) (node (lf 208915397443676) (lf 1130525563669954602) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 13745439023113) (lf 1026930675263766600) (lf 7674728344649111994430) (lf 13745439023113)) (node (lf 34638576148527) (lf 9371900847131911159852) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1008922871206690900) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 936830091722391560) (lf 3277079) (lf 3277079))) (node (node (lf 6644097059) (lf 954848888546885656) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 1026920777310191670) (lf 56629748359235) (lf 56629748359235)) (node (lf 16711983305) (lf 134701314785288) (lf 16711983305) (lf 16711983305)) (node (lf 3260743) (lf 999913472794427400) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 100064618266648) (lf 7305703368091958116372) (lf 13221666949)) (node (lf 130303739125901) (lf 1053962166686400536) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 8412616123096857378880) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 1130514567479771162) (lf 2007219) (lf 2007219))) (node (node (lf 1712273) (lf 100064886734902) (lf 1071957877390688292) (lf 1712273)) (node (lf 34638307680295) (lf 7379517379178834346028) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 8486511190180933402696) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902398014) (lf 138001998348358) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85772310036618) (lf 15704342539) (lf 85772310036618) (lf 85772310036618)) (node (lf 139650796011694) (lf 9371972904725949218860) (lf 139650796011694) (lf 139650796011694)) (node (lf 15369789603) (lf 1008926169741606998) (lf 15369789603) (lf 15369789603)) (node (lf 3375401) (lf 765696601867108360) (lf 3375401) (lf 3375401))) (node (node (lf 6778363941) (lf 864791188308672536) (lf 6778363941) (lf 6778363941)) (node (lf 5436416071) (lf 9371999931821271629878) (lf 5436416071) (lf 5436416071)) (node (lf 131407411765419) (lf 138002668584968) (lf 131407411765419) (lf 131407411765419)) (node (lf 3178841) (lf 6124994649384040972300) (lf 3178841) (lf 3178841)))) (node (node (node (lf 106507) (lf 125353386082328) (lf 8191048005539336503318) (lf 106507)) (node (lf 4228259887) (lf 94568469331996) (lf 4228259887) (lf 4228259887)) (node (lf 51132995510293) (lf 9371900858127027437632) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523817079) (lf 1103490771363348516) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 475147) (lf 936849888703545382) (lf 12013756563)) (node (lf 105015642742935) (lf 1144008871808286764) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 126458065109076) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 1103512763743715396) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 123154362794070) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118384) (lf 7822284278442500816950) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676901) (lf 1144042956669141078) (lf 15906676901) (lf 15906676901)) (node (lf 3309873) (lf 792724797103849480) (lf 3309873) (lf 3309873))) (node (node (lf 127005338427555) (lf 125351036928024) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175328513094792527882) (lf 1026930672914726970) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906676909) (lf 138001058463756) (lf 15906676909) (lf 15906676909)) (node (lf 3457381) (lf 8191102043237306908684) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 8781650055176219508748) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1117002666804314136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1144030862041055290) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 1130514567077117972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 253969) (lf 981870486713761803) (lf 8191210135125922136086) (lf 253969)) (node (lf 3288719405) (lf 9150485866255372320796) (lf 3288719405) (lf 3288719405)) (node (lf 8120885333) (lf 119860189937736) (lf 8120885333) (lf 8120885333)) (node (lf 136905708437688) (lf 1130517866820010022) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 954868683179196480) (lf 882809992917844030) (lf 1237015)) (node (lf 11585104751532957909034) (lf 123156845821996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451359) (lf 136354475212896) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211535) (lf 792710503452475400) (lf 3211535) (lf 3211535))) (node (node (lf 15101075613) (lf 1117015861950873696) (lf 15101075613) (lf 15101075613)) (node (lf 117111478853827) (lf 126456051843126) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941383) (lf 9371981942711529554020) (lf 135805726941383) (lf 135805726941383)) (node (lf 3350935) (lf 122058139484168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 7305649324896429572116) (lf 2483101701)) (node (lf 59926672416805) (lf 1053958868151468056) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 1053967664244621370) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974899) (lf 1130514567211335702) (lf 974899) (lf 974899))) (node (node (lf 927837190414745734) (lf 981879282806915083) (lf 828755800930730020) (lf 927837190414745734)) (node (lf 483379) (lf 1026906483659030556) (lf 483379) (lf 483379)) (node (lf 8120967193) (lf 1026930672914841672) (lf 8120967193) (lf 8120967193)) (node (lf 2007277) (lf 1103486374122078256) (lf 2007277) (lf 2007277))) (node (node (lf 1261021641035644936) (lf 1117002667811340360) (lf 8191246189211708604484) (lf 1261021641035644936)) (node (lf 69823216705567) (lf 1035922479141011500) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321437) (lf 1144030862041071700) (lf 15101321437) (lf 15101321437)) (node (lf 3162395) (lf 738672804676943880) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 1053928081825431576) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1144014369366655030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084363) (lf 134701985955848) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162443) (lf 6124985642184786214924) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 109960223064088) (lf 891813891221798932) (lf 188423)) (node (lf 130304007577741) (lf 1053965465221333016) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 116561118134336) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 1103473179177041956) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 954863185889493046) (lf 8191246171619522560036) (lf 1812111379)) (node (lf 65425170161687) (lf 8486322023603420708908) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584816600607743361050) (lf 8486529204579442917448) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310257855) (lf 138003608961118) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119857170497674) (lf 16643981323) (lf 119857170497674) (lf 119857170497674)) (node (lf 21475369022) (lf 9372062976718496792620) (lf 21475369022) (lf 21475369022)) (node (lf 15772442819) (lf 1117012562409111638) (lf 15772442819) (lf 15772442819)) (node (lf 3522857) (lf 891797393312530440) (lf 3522857) (lf 3522857))) (node (node (lf 125355869642914) (lf 1008906378532012056) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120437257) (lf 954868679756480570) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1103463281961631756) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 7453160222693544607756) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155211) (lf 128649974185995) (lf 828752501456273430) (lf 1155211)) (node (lf 7449468971) (lf 9150359765465805717532) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364932) (lf 1035933474257289280) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800679) (lf 1130517866685792292) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946329107) (lf 5771837451) (lf 7674728331454972461094) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 8412580083304722071596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 14630469718) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 1130517868967493702) (lf 3449251) (lf 3449251))) (node (node (lf 10537312397) (lf 125353654517846) (lf 10537312397) (lf 10537312397)) (node (lf 5570601027) (lf 8633941017687197483062) (lf 5570601027) (lf 5570601027)) (node (lf 56631493189671) (lf 8634103167064992415834) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473717) (lf 891803990382395400) (lf 3473717) (lf 3473717))) (node (node (lf 1035923583015338118) (lf 900825483422728216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 1144024264971190330) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324303) (lf 1130514566540247052) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424615) (lf 7453250294686092181516) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 6272568606372032331796) (lf 1204359)) (node (lf 129204227498147) (lf 14630469656) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 128649974693946) (lf 16040730831) (lf 16040730831)) (node (lf 1958125) (lf 1130488178931875862) (lf 1958125) (lf 1958125))) (node (node (lf 385035) (lf 1053928084040663068) (lf 8191102050933888303130) (lf 385035)) (node (lf 4362477585) (lf 123155772080156) (lf 4362477585) (lf 4362477585)) (node (lf 6510272537) (lf 128656283091016) (lf 6510272537) (lf 6510272537)) (node (lf 1007707) (lf 1130500274902138922) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 1026926277217255488) (lf 891820490707484740) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 136350985551916) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862875) (lf 136354743648356) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326223) (lf 738671705165299720) (lf 3326223) (lf 3326223))) (node (node (lf 15033958556) (lf 1144040757645852683) (lf 15033958556) (lf 15033958556)) (node (lf 125908377182341) (lf 954863182332723254) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 134699569741832) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 936853181466918920) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 6494001592850987663380) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 123151745466392) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101206729) (lf 1144040757645852730) (lf 15101206729) (lf 15101206729)) (node (lf 811091) (lf 1130493676758532122) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1026915282100977708) (lf 7305703376888051138596) (lf 5435957261)) (node (lf 12282388627) (lf 8412724189696705167388) (lf 12282388627) (lf 12282388627)) (node (lf 12691900401952093700120) (lf 1144024264971305032) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 1941693) (lf 1130514568956166192) (lf 1941693) (lf 1941693))) (node (node (lf 50029725442067) (lf 1138774) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372719) (lf 8634058105779951190060) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 8412724220483030745172) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 101165136265224) (lf 3326235) (lf 3326235))) (node (node (lf 12013887651) (lf 11543085080) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 9371927874227233570870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 134702925594632) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342667) (lf 7010429357724455305228) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 116557561364504) (lf 7305793440084505690132) (lf 1368199)) (node (lf 8707709976289488486564) (lf 1053967664244621336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 125357211287616) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 1103478676735262756) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 1008906381418037302) (lf 828755801064947750) (lf 5570256915)) (node (lf 105015777091763) (lf 900814488306401324) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066955) (lf 9371981927318366765128) (lf 122610245066955) (lf 122610245066955)) (node (lf 1148555360443547838) (lf 1130512370872401982) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1279072873654468628) (lf 981901273039798283) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953575613) (lf 981884780365168694) (lf 12953575613) (lf 12953575613)) (node (lf 1603340847750594628) (lf 1117015860944044118) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3260715) (lf 101166075904008) (lf 3260715) (lf 3260715))) (node (node (lf 125355869642884) (lf 1144014369366392856) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 1035933474257109050) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742821) (lf 1103472078054785036) (lf 7315742821) (lf 7315742821)) (node (lf 3277151) (lf 7010456379322219577356) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155085) (lf 774704907143184412) (lf 7231871356900223533078) (lf 1155085)) (node (lf 11879702699) (lf 9150404801462079504412) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653250196) (lf 8634058116775067467840) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986798647) (lf 1103478676869480486) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704458261) (lf 119856096297018) (lf 909828291207708714) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 15704342614) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 1103496271471706186) (lf 3178761) (lf 3178761))) (node (node (lf 14832345229) (lf 136348502523990) (lf 14832345229) (lf 14832345229)) (node (lf 14161584323) (lf 900819986804178998) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012120989734) (lf 9150621008329054142554) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408183) (lf 101166478606344) (lf 3408183) (lf 3408183))) (node (node (lf 3288653861) (lf 981890277923356696) (lf 3288653861) (lf 3288653861)) (node (lf 1053962173196812426) (lf 15033172026) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110621361574202983892762670) (lf 1130534357749841932) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3441003) (lf 7010555458514021908492) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286731) (lf 3285391) (lf 7305766414088694906892) (lf 286731)) (node (lf 162730271342600) (lf 1144019866924613656) (lf 162730271342600) (lf 162730271342600)) (node (lf 6376005711) (lf 17046683706) (lf 6376005711) (lf 6376005711)) (node (lf 17114718439) (lf 1130494775867523092) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293082253) (lf 10469212171) (lf 8191120063133374562326) (lf 95118293082253)) (node (lf 12819226795) (lf 1116978477548388380) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 8634112159970596012096) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783975) (lf 1103486373450989606) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 128652189450298) (lf 1071957878195994672) (lf 117108525670533)) (node (lf 16644513974) (lf 8412616112101741101100) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 126458467762266) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 1103512764549021776) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1008926172627337306) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 8633977046484216512566) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 9150612004428334268512) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 909823886718533640) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3219847) (lf 6125012668180596998164) (lf 1597579)) (node (lf 1053937981793255562) (lf 16643981336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714439) (lf 1035947767908483130) (lf 16040714439) (lf 16040714439)) (node (lf 1941713) (lf 1130496975025029142) (lf 1941713) (lf 1941713))) (node (node (lf 1433745) (lf 900814492534374444) (lf 8781415875692177211418) (lf 1433745)) (node (lf 106114751766673) (lf 954848888681562140) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967253) (lf 8412670170690432434248) (lf 8120967253) (lf 8120967253)) (node (lf 1007725) (lf 1130514568553513002) (lf 1007725) (lf 1007725))) (node (node (lf 100065692762246) (lf 13422878792) (lf 999913478834339920) (lf 100065692762246)) (node (lf 35738356244535) (lf 8486457131592242069548) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621479630) (lf 139653681234026) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162391) (lf 855765297221763080) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 85765799510040) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 9371900852629469298742) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711999689) (lf 137999044263944) (lf 16711999689) (lf 16711999689)) (node (lf 3162439) (lf 936857579513495560) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 85771235328024) (lf 828755799856988180) (lf 11074117765)) (node (lf 103915460059301) (lf 139646433148952) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 7822320312737077985344) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 1130507970409906202) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 1144008871808172043) (lf 909828290805055524) (lf 11879456909)) (node (lf 169328146415636) (lf 9372062967922403770396) (lf 169328146415636) (lf 169328146415636)) (node (lf 51133398212635) (lf 9150566955237920948296) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826438225983) (lf 138001461477438) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897477251082) (lf 15301640203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139650863194294) (lf 9371954890327439704108) (lf 139650863194294) (lf 139650863194294)) (node (lf 15504023779) (lf 9371981933915436531796) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 999881586956746760) (lf 3227943) (lf 3227943))) (node (node (lf 368677) (lf 1053936877918584856) (lf 368677) (lf 368677)) (node (lf 44535120453701) (lf 8486529194683838267446) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245291) (lf 138001997414408) (lf 131407546245291) (lf 131407546245291)) (node (lf 3277139) (lf 8191020978444014092300) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4899151881) (lf 123154362794008) (lf 6125012669280108625942) (lf 4899151881)) (node (lf 1433647) (lf 1117021358502264856) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 954868679890862144) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007269) (lf 1103486373316771876) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 105557411708939) (lf 882806693175001126) (lf 10403111059)) (node (lf 135802102669479) (lf 1026915279751823404) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 119860995244116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 1103490773510832196) (lf 3219847) (lf 3219847))) (node (node (lf 10537361549) (lf 119855827861590) (lf 10537361549) (lf 10537361549)) (node (lf 12953559225) (lf 1144014369366425654) (lf 12953559225) (lf 12953559225)) (node (lf 15369789637) (lf 1053968763756265558) (lf 15369789637) (lf 15369789637)) (node (lf 3440941) (lf 936838887815544840) (lf 3440941) (lf 3440941))) (node (node (lf 6912598055) (lf 5771837464) (lf 6912598055) (lf 6912598055)) (node (lf 1663051) (lf 109956934729786) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1103478675124649996) (lf 15906726061) (lf 15906726061)) (node (lf 3375461) (lf 7010501415318493364236) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 8781541968785162420236) (lf 548899)) (node (lf 58827831877675) (lf 1008916274136809496) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1026937269984591930) (lf 7449731147) (lf 7449731147)) (node (lf 17114718383) (lf 138001058529300) (lf 17114718383) (lf 17114718383))) (node (node (lf 774698310208405636) (lf 954848892238331932) (lf 855785094336987158) (lf 774698310208405636)) (node (lf 16040583343) (lf 900805693153017884) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 9372062987713613070400) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 1130512369261789222) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 139647305891898) (lf 8191210149419573297200) (lf 116558232961156)) (node (lf 34638576115739) (lf 116559775957036) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690001951) (lf 125359358771296) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293453) (lf 738667307118723080) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 1144034161180262490) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 12214517814) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 9371981940512506298464) (lf 15503777959) (lf 15503777959)) (node (lf 3211583) (lf 107764488110088) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 828752501322055700) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1008922871206674456) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 1026943867054456890) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 130857723101360) (lf 138001058545686) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1433735) (lf 954857688331354156) (lf 828753601907441700) (lf 1433735)) (node (lf 864788446912544912) (lf 9150539909450900865052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120868889) (lf 9371900862525073948744) (lf 8120868889) (lf 8120868889)) (node (lf 2056429) (lf 1130534359763107882) (lf 2056429) (lf 2056429))) (node (node (lf 1677910037) (lf 1026930675532202056) (lf 7674737351848366751806) (lf 1677910037)) (node (lf 34638576148511) (lf 981879282807259180) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690051153) (lf 1026937269984608340) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293463) (lf 999880487445102600) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 85767678558232) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1035927976699150390) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040009) (lf 137999849668616) (lf 2040009) (lf 2040009)) (node (lf 3293511) (lf 5534689831825006821388) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 100064886702104) (lf 7674638249566820237332) (lf 13221798021)) (node (lf 103915728511141) (lf 1144034160575987736) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 8633977051981774651456) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 1130517866014703642) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 864791193073483830) (lf 7305793448880598712356) (lf 14027202705)) (node (lf 34638307680279) (lf 100067101294636) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961290) (lf 8634085142770878251080) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544365527102) (lf 138002266783818) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 981870491076804746) (lf 15704612970) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 9150620983040286703660) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 1026940568519524438) (lf 15772475619) (lf 15772475619)) (node (lf 3408169) (lf 792718200033984520) (lf 3408169) (lf 3408169))) (node (node (lf 125905692565667) (lf 900819985864507416) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 9372062982216054931510) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 134705073340424) (lf 129207851638955) (lf 129207851638955)) (node (lf 3277145) (lf 6272568601973985820684) (lf 3277145) (lf 3277145)))) (node (node (node (lf 221195) (lf 125351036649483) (lf 6125057705276382412822) (lf 221195)) (node (lf 7449485359) (lf 7822194192156302082076) (lf 7449485359) (lf 7449485359)) (node (lf 12544200348022960848916) (lf 981890277923536960) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147495) (lf 1130512369127571492) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1138746) (lf 999900283486847014) (lf 14161240211)) (node (lf 135802505322663) (lf 105564659515436) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321755) (lf 128657088397396) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 1130534361507938372) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 123151745466379) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 8043645207327418089526) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1144050653250650198) (lf 15369543845) (lf 15369543845)) (node (lf 3375413) (lf 101166210138120) (lf 3375413) (lf 3375413))) (node (node (lf 127005875298467) (lf 126450682773528) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328519692063694858) (lf 1035937872303685690) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1957999) (lf 1130507969470382092) (lf 1957999) (lf 1957999)) (node (lf 3539301) (lf 828755799320117260) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 5682272796012252938260) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 1144024264971190296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 119852807929914) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452495) (lf 1130517865612050452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 385041) (lf 1008892087766876188) (lf 6272640667264605274138) (lf 385041)) (node (lf 4362477615) (lf 116558702215196) (lf 4362477615) (lf 4362477615)) (node (lf 5839167513) (lf 123158724870216) (lf 5839167513) (lf 5839167513)) (node (lf 2056315) (lf 1130525563401519142) (lf 2056315) (lf 2056315))) (node (node (lf 47830433718291) (lf 105562176667712) (lf 891817192172601406) (lf 47830433718291)) (node (lf 11585104751532957909018) (lf 125355869110316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 139653010145376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 891789696731021320) (lf 3244303) (lf 3244303))) (node (node (lf 15101075601) (lf 1144037459110920203) (lf 15101075601) (lf 15101075601)) (node (lf 125908377182403) (lf 128655075131446) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 9150639028225121796196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375425) (lf 130854232637448) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 7453223277486374420500) (lf 4630585349)) (node (lf 59926672416781) (lf 1117009263874179096) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 1144039658134208570) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007715) (lf 1130517865746268182) (lf 1007715) (lf 1007715))) (node (node (lf 1187857) (lf 981879286095626284) (lf 828759099465662500) (lf 1187857)) (node (lf 417811) (lf 1116978477548617756) (lf 417811) (lf 417811)) (node (lf 8120770585) (lf 1035937872303800392) (lf 8120770585) (lf 8120770585)) (node (lf 2007261) (lf 1130507971886301232) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 1144024265575612488) (lf 8191291226307494019142) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 1116987273641639980) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321425) (lf 8412697198885266473044) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 747680004065902600) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 1116978477548142616) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 8412697182392592056374) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030211084331) (lf 138000520839176) (lf 61030211084331) (lf 61030211084331)) (node (lf 3195211) (lf 6272559594774731063308) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 1105944) (lf 936849887495585812) (lf 319495)) (node (lf 103915460010125) (lf 1117015860944044056) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 12885606464) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 1130494776941264932) (lf 2056419) (lf 2056419))) (node (node (lf 5570207763) (lf 100064618528822) (lf 8781541981979301953572) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 8633895976193365557292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825607806998102042) (lf 9150611991234194735176) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203773386943) (lf 134706147819630) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1286173) (lf 16644137080) (lf 1286173) (lf 1286173)) (node (lf 21475369008) (lf 900819985864540214) (lf 21475369008) (lf 21475369008)) (node (lf 15772442787) (lf 1144034160575987798) (lf 15772442787) (lf 15772442787)) (node (lf 3162411) (lf 747687700647411720) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 1026920777309929496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899512329) (lf 105558888153146) (lf 4899512329) (lf 4899512329)) (node (lf 9224435015574619766954) (lf 666609718919331852) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3440987) (lf 8781325796003048243212) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1269899) (lf 128652189450264) (lf 8191093041535610290198) (lf 1269899)) (node (lf 4228243495) (lf 7379517370382741323804) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653364884) (lf 1116998268757917760) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523800663) (lf 1130525563267301412) (lf 8523800663) (lf 8523800663))) (node (node (lf 1946361877) (lf 9328836666) (lf 7674737338654227218470) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 8633941012189639344172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 15033172054) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 1103503967784779846) (lf 3514795) (lf 3514795))) (node (node (lf 12684861589) (lf 126452897726550) (lf 12684861589) (lf 12684861589)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 9150612001129799385178) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506485) (lf 936839987327189000) (lf 3506485) (lf 3506485))) (node (node (lf 1035927981061849222) (lf 12885426200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 14227767354) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438291535) (lf 1103496267310956556) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457383) (lf 8191120057635816423436) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 6493929535256949604372) (lf 1335431)) (node (lf 783720904639398026) (lf 15033171992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 136347495612474) (lf 13893198023) (lf 13893198023)) (node (lf 16040960209) (lf 1103472078725873686) (lf 16040960209) (lf 16040960209))) (node (node (lf 647199) (lf 1144000075715018763) (lf 6494019610548032061466) (lf 647199)) (node (lf 11215908654132681342992) (lf 125354795368476) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120885321) (lf 136352864600136) (lf 8120885321) (lf 8120885321)) (node (lf 1007675) (lf 138001058709546) (lf 1007675) (lf 1007675))) (node (node (lf 84023517438318590189256710) (lf 1035933476472012864) (lf 936856486981271620) (lf 84023517438318590189256710)) (node (lf 12953559197) (lf 139649520484396) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862863) (lf 139653278580836) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178773) (lf 747678904554258440) (lf 3178773) (lf 3178773))) (node (node (lf 123158188490896) (lf 1117021359777448042) (lf 123158188490896) (lf 123158188490896)) (node (lf 1026937276696404162) (lf 8265096208204882935862) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16711999717) (lf 137998104625160) (lf 16711999717) (lf 16711999717)) (node (lf 3522881) (lf 999903577189629960) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 828753600833699860) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 125351037157400) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085524113) (lf 1117021358502264890) (lf 123709085524113) (lf 123709085524113)) (node (lf 811059) (lf 1130494776270176282) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 1035922481624170540) (lf 7453277329477995986980) (lf 3288473609)) (node (lf 100067571941522) (lf 9150593952646429409308) (lf 100067571941522) (lf 100067571941522)) (node (lf 12691900407449786056728) (lf 8265123239698251857992) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 1810621) (lf 1103496269726875696) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 14630469643) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117047) (lf 9150566939844758159404) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913040483) (lf 9150593983432754987092) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 855766396733407240) (lf 3375389) (lf 3375389))) (node (node (lf 15235113123) (lf 954857684640038936) (lf 15235113123) (lf 15235113123)) (node (lf 1035937878814244998) (lf 8412724203990356328502) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 58830516477995) (lf 138001460477960) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178833) (lf 7231790286609372577804) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 9060401176) (lf 7674728321559367811092) (lf 1630343)) (node (lf 8707655931444491223180) (lf 1117018059967332376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981901281160872082) (lf 126456722931776) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1859763) (lf 1130500274499485732) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1026920779927552054) (lf 828759099599880230) (lf 10134659219)) (node (lf 101717107957927) (lf 11543199788) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 9150639012831959007304) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555359906676926) (lf 1130514569895690302) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1279072873654468620) (lf 1008922874092453972) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691389105) (lf 1026920777309962294) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603340847750594596) (lf 1144037459110920278) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3309867) (lf 855774093314916360) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 105557411708952) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1053947873035026490) (lf 13490512069) (lf 13490512069)) (node (lf 7315742765) (lf 1130493675819008012) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 7453178237092054122508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 24740957921293) (lf 819740903416971292) (lf 7305658333195195957270) (lf 24740957921293)) (node (lf 11879702695) (lf 900805692213379100) (lf 11879702695) (lf 11879702695)) (node (lf 6376054855) (lf 8412724209487914467392) (lf 6376054855) (lf 6376054855)) (node (lf 7986667575) (lf 1130500274633703462) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329093) (lf 123154631229498) (lf 1071957877793341482) (lf 1946329093)) (node (lf 136902151184567) (lf 7822320301741961707564) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 16643981398) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1130517869235929162) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 139647037456470) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 8043681236124437119030) (lf 15235326147) (lf 15235326147)) (node (lf 16040911075) (lf 9371981937213971415130) (lf 16040911075) (lf 16040911075)) (node (lf 3424567) (lf 891806189405683720) (lf 3424567) (lf 3424567))) (node (node (lf 2617548809) (lf 1008911876090232856) (lf 2617548809) (lf 2617548809)) (node (lf 8634058124478159274122) (lf 15301640250) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943847) (lf 1130485979774369812) (lf 16040943847) (lf 16040943847)) (node (lf 3457387) (lf 855785093665898508) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p37492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ab62de8e90a5571a94351840f08263a448c68e8ea55306349278e96a54f0154050925102414a9605f8daea533034406c9298a5471a94350848b0a563a5a950c0c301414a7e16191b1062d4a7641c8782a53702fc05d924524ce367a94cd1e31c7d4a5e35286a3252b01ec1fd529385864a468e68690a48301cc35286a12482390405087150dce1cdc0a284cb0a563ab293fd20324fd023e03a808ea4b31a943508e4524b23b52947c15702894a361158ddea4b34964909528b8d42196c327920f05f20d32944ce910aee3bc2943c8270e114a1635286a31c7e39342bb918d1c95453e32186ad229e203a941c7130eae02840a08218a5033bd493d8f04a40b157c32192050fcd49fe05f8db2a4fb209c3ac527b884a498293cc0a1010649de38988250e0d499e20b9266a4eb103c2098ef08de71ec405086f30e3949ce37592718e2e0282937c37101420ed438b926d902e1eaa935c05700b23a3a934c1a3044d499e03a92658d4a1a8c1fd526386ee122c1dc52618d4a1a84295525fa3c60a1c92ec029044d49660ca8526a4af1a94351840f082648de75e918d1d7547de03b91f69bdb463477c476d8eda488490192371bda3a7a92ac72b023948d606880d923c639026f6d25524121db491b922105161a841a4834d05da37b4717805d246a061402a80bb045a0d3c13a807124ae496405a925b88021bba92cc6af019a18ba92bc6a300f6230c2de8ecea46b39148f180170052074c91a5255a46e3aca91dc07b082e02d291bc28b241d1db6145805d246e06bc91d876ca487490c0505253902e1caa928c72b102e1c5a921c719246345f408e476d8516031491b81af00ea48c402e92090d420d241a680b5069e0bb491392430452491c0fa92511c8a3acc13784010b1e38bc02a876d017e1bba3b6c05508021a943518dc71b661db420b841b22ce37246e885bd0916354a3b6c26f248a1bbe050871b053f0a7c377876ca4a338bc0c28e44a49f4554317524da49639440c68e1ca49706140c48e38a49316f471a524780de01c47205245818602fc6e65243835e011c0e952419c82061471351f380ea05d48f94727904a1c9a8fad1f50df948fe2458120a47b0a2c02e923b85c207ca91cc8070e7148de14586a1069a0b8491ace6524673acc1018dbaa4631a8c0db8226a45f072c6ac522d8d420d7c1708346a45701d40465229830a0472913c1672425489690b9220a447209c39b52218d661abc351826104ca01e4143921ca43f099490ec1b1044d486e210852a8f4f20943d35219904e1c5290bc6a1050248561b18348a413482476c52138d4a484603b8150a3db196c327805b00ba0be48f65209a412483e35083610691483606f8122a4130a04762828b24123a62905c72d100e1d22904c2011ba5481e4138720a40b20e440752038d46480603c9200a2db01ec8b6474b8dde1d2a3fdc82d0ff547de35291f6a4030a1c11141dda2aa3c2a0eac1d5003207728ffc6a105c647f61b08346a3f701dc8fb51f98a563c2a8fbc0e702a947d64128712a3e7011404551f18d4a1a8c208840d23df3bec8c68f02a3db1a84057834ca3d71a848f4c0a70699479e02f8379077d479600d802d03a51bee33a86cb106e1bec414c8290d59478e35291e180ee05528efc4250a5545163369144a3bb109429d51db851e0d223c0c6070db51be637c8780a3b30c5c3c186fb10321a428d8d1b10f05475e0dc81bb0cc5475633486c0a3a704fc0ae51d18cda46da8d4d1a90f05473e16291cd9036472e41687708deb207437a879b06a5472614983528dc71b8c3df8430a38f10b431751c58d0a199417f8694a38745cc01751c18df61e5a8dfc1b1008e075a8dec6790d9946ee3cb877b90721dea8dcc5e30d8146de34c86cc8ee71dcc1aa91b58dea1e6a8d9c837236320e43b75175858a1ab48ba8772a35f046c16c4f7d83d20b5a409c8130c851f4e3e988390e7d3d4635086810db51cce7c68f7d06223d4237bc6f70e6546b63ec87e50f1546ae41c87d2a35320e440c51a781960aba2acc5590cc546963a091a3903e1dca8d0c2ad054a02d28cfc61d0d811566014802b0ab146760df82890441466e18f86c0a3330a1c10f51978cf20cac16b5195802e00ac1d05193809a0ea28c8c1b1048e087a8c7c4250a45457e1c0915ea31b01ec20f838107fd462e084802903b146260548522a30f1a848c2c31d0d81460e054819aa303017c1dd517f8f5a45f6403872ca2f70ef42c5c5810b16198a8bcc0ad016200ba8bbc6ad0fd645d640f882ea2e706cc0da8662a2e3017c20f83baa2df01ec3518dd122db10841ff516b8d0214928b4c4290169418e20d8522a04b40942419062a2cf1304350915522b5459633286810d29458e35086a31881458621787a7104a1efa8afc07b083e0fda8aec5390d81456e6e484cb1ba145660cd85350d81454e03d837b22a5455e20c805f07ba0de41de51558a6e106c2935153882e0fda8a8c6ad06a620ac4168798a29f20e441445c78b8e45361448222a29706dc10f51498d22157c3f4c81b0a2720b43f4443f8d3a144c26b840f0d9110de21b843f0169451e33686990b3617bc8a2c6910d9620648a1c839106d053e077814ea283115c22c802ea27f18d4161513d8d3e0ae41938314a27706dc14281fa96fb44ec5be84b1175544ee24d849f1701) (ReplayFast.packedGroup 6 0x241c6b5836b1b7604b496a4d6b8d661a8435786a31ad6368c71582010406019c7128e2119c207cc14281f70b4209840eb4d6b8d661abc09682d11b3e36dc6d781f3050a36cc5e6c261045a4b324d0c6790f06241c47081291342046c70e4bc3814247d40344b7596ea1a8c47186a517721a845e68ad70cf21e0c4708c8d25a635ac70091e302a200a40ca8e0f17860dac2858e0b1c3208042938e07016607ca6b5c6790f06241c5ba88e1191a4b4c09692d506d635ac0948e1c9ad71a8c47186a517721a845e691f723c638ac0a88029040206547128bc303e6142c05985271c712dd633c86a10d462f3447186a5177232349698da702a206545e1850b0a4a374256bc6a515ae2d8e03b80e102ca054a4d0c6a10d462ec41988d6c91c31a8435189a10662238256bc7830cf2241470e89070262369a483c6a10d4627641988a68920b016c90647838f06241c70e86a3120a04a2483c6a3120e1a940a881650d62191c32c84770d4630448fb87831bfe1a8c07e89f08f071a8c5b189f10236307233cc6790f06391c763830106d61a8c35986af1d6e35ac9138e6904ca071c57447838d420d3414582810f06497c7428eb303fa39923c1c6a123f919e634b86790382145233cc7830d42465c33c9259069a0a1c3518b7506be1acc34b86af04ba2b5c15a81c7253d49663c186a3232e19e45ba86a125b60d3405992588f074b5c35186790d2e0ad418b878310721dbc162812f13b14ac63368690a4bf39148ecd21723c6489c01480172442074a6b5c0770d661a9435786a3052605549138029002e074c1308dbf044e08041428e888eff497c73f46cd8b1e07e233cd2b10cf20ae434b91d9062e1e0c3c3878d1072207c3d0876f0efe210416182d7039607a496e8d6b0d994b7634b91bd25ba167c35286a31af614446b352dd8d4a1a8c6ba85111ac5476633c869705724762958c2b90d2e0c5c3c188390ede1ac432386a10d46196453482c501e603f423b8d48a32f1a5c35086a325ba0ae418b87830f1a20e43d0876f1032210496f92e1232e0b0c0e585a91b31465e34b82b9062e1e1c40f877f0f0620e43b792b1232e07f416152e18d2e1a843518d9b237a35ae35086a31b361a946c085111ad54b7e3398690a5bb1a841a783471c8e01dc96b86a50d4627640aa80e11c2204b46df52db8d4a1a8c5dc86a1179a14445d8481d903e207296cc71b01414b5e72391f71c614b5671792cba3ee39128b1c2b5058932361a786a3191a4b2c8b152d38d4632345ef52cd8d421a8c9668ae8a5a338fc723865b0c9e1a8c70e82fd05a232345b152cf86be3912966cb5306622b5a646c6a10d464b34193833119194b3635086a3179a0ca45ba52b1a56247061a991c10f054b2e1958b62a59319dc28686cca58f0ad416152c59dbe103c77252c380ee1a8c11292c18052478a95fc20b06d6489c8b38de9045e397a0b5c0770d4a05aa95ec0770d4a00c40198def1c2205ae070816b02a54ac615c8331062d47ce06291f2a3a320e441b91d08e431c8441386fea51b39042de8e4c81370a4c946876d01364ac2946c09b251a4ac674282011b75456e8ad8da6a51b0a3c350834d013647b490186a305da162430d81f508021074214802923c6491c92686a1069a0bb41a4834f1c5e015474f8ed304d2030c377523f883a02d291ac26904d639ea918c0551d5a3a9491a818d247d026e149809b2462497a932c6a105c60d3272bc2031cad496e07091e2a48b1a84351925b0c35026e04d9231851e483a8ffc3ff22df105c3174515856a4a7a04dc6e7013609ac02b92030d4a1a8435191ff167a2ba45a982012566050428a8db31b4e06a48f182150052005c01580d101c21d6c0eb916f1b42205c2b78dc90dd2370c1b98041002147fe3739209240647fc90780ab016648c41008db2a46316f410086a50d46368c6e4818507fe369c01591e28dcf0a4c37345f7a46217da3a4c11d01b2034c70045f780ae1c643a480a10bee07aa920c0a124321d623abc8250ead459e958928d1bc931f635791c68dd71a943518ea7231a3a92373d25f24124abc13786a50d46483c1b080a7015602cc143819902ae49043759221244e0fec3739265017e49146d98da722ce16f414e8c7ca4cb491c95e46e7a48e393471a8dc901b202fc37352418d4a1a84204840f082a499477f91551e011bae3508361068e0b2c9078287016602ac02b826f0d4a1a8c92083e707fe4a6c01591e3248e028438b86eb0e8e08046d99299257706a42bb81eaa48349041008dc8a4ff205c3a3524182ae1a841b083470596483c14380b3255e015c13780732576489c92085bd24fe4af61008da31b4e0364373527f8d4a1a8c05f92451b4e459c14d8b3c8dcf015c35286a101421c5410086e71b4e14ac39b915b02894906713923524fe490295dc07302ae015c13792b501421c5438b86e70dd61d6439592bb1c4e48d4920816525714aee039826f035216f41008215045a367a95cce271c1236cc95bc12d02394ad605f80bb1b3d4ace0fe82011b554ac6119822d1cb54abe17192a4a553205c38052a580b604a294cc6a50d4637248c68dc6a4bf47fc3b6925f254a1abc35286a11c4a4aa494c525f8d4601ac03780711c7e497c73d52998eda389494c9209255609bc35286a1241e0d84059834705964a9c29584811d2d)) (q (ReplayFast.packedGroup 6 0x3c02985c48b254d495640b9254a4eb49d477d840b1e054c2638980a0a60f499c76f5305a5ce09b475053038b0e3aea980d30104f209ec74453019d3209dc7724ded9bda3c0297fc62d1d550fbe2de83eea5fb1a9434b86a10d461b1c1888c2d0676310426584c9098a16ec2db8e9125f70b4c166914ea5f316f461452f79d3e230473252f58b7a3a82979c82d1023204432152f18a5a10d2977c04b02114bb61888336a5d715cc30d52e99d5e230473c52e784e609a475b52e58b2e186a971c5bd1e0105ae01880331bc205ac70352e184f63aba960c57303e94a7e2c4861aa3e310548f84e2f900e1e42646c34f04520aba08aceb705a238aa030c6a50cb6193c3518063253e08040ff80611cca3acc4608e9f022a02ac05780b305020a0c76382f51db204c471792d502460c44014801700560ffc76781d30b7a0a846468bde822b230474f82710352014c32d864f242e032c76382f5022a04c471752198022028490c86e4822b01c408a805b25aa048c0c383110052008c00b80b50802074c05082290e36084c919c7df0ebd018694f81ff04020184133827704e2397c91992171cd148ce46092171d41397e3518e5f1d3a487603c921c80c34a7c34780609cb748cc72948c183622302093c05b024d01860ff820100c2018c6458e5aa4670c447574e5b9cbe396c75b83610615396e02992c11c1604b471591f71c860354192830b060e0d3c1658e5b1bd247f459e80f72465396e0c380d500de0c94351815924662cf403c81b1044a089c114828901023b1438492571cb548ce0c3806f24654b0619292c0a5bb06c413052db84fa39ea94fce85253e485c907828f0efd4a7e94f8e850d1e4b0696092d381be4b3e02d81248f631e543d852c18cb6193c17e8306a57f01d4351824504454a7e0998e06a4670cdc0a187930fbe1cea8e6d2b1239a4b1a912d277014147f60238249236b06c40e94e5b904e381638a80a099170dac1854b3d9d3a0c4475b4a6980f2113a4f8c0c7055d230635180790482089243ac1af247920de09f8a4a8eab014c05c87548fab04b47074755810201a43a8d2a90e1519e61888212887f13bc226850909a10cce2848d8882a319e40cf8333087e054496087508ea74ac4102878310411d468fb80770d66196c32786af0d46478c913801d244a0bdc17e81df089e0984149836b04fe07d42d182050eaa1d443d0881f10461e6c9588c8b066a30fa0a8c753066639940cf91f706661d4c71080770d4a05440b28e05025a067c9618e5b0d46271c95f89f08ea7067c3a992c103a51e1614c83568ea701dc352801702a911468da8750887f067c91386a10d46310419991f700ee19e421f8b53056a1acc32d864f0d2e1abc28a82c3064a1dd417e880d03be113c3a982610526081221fd1e3002e00a403b86a502a205948fb86a10d4608a40e98e211c0a04b45344333833e01dc35086a303820ccc8f19227005247f40e38b52866b0ca41a94333838e067c03b81c1244e478c01491fd0d4a11449588819107220dc40d882d0faa1e14336803500a61a5c3518b3d11822ba40e182b5062e0c6c19a8333042a10fc03189c688a307040cf91f700ee19e434b86a10d46478c913802910ea071c8fe8b5315d22d4422882ff15ed47f635986af0d460994131827d044d21d632d864f05ee485c9194451865247f2227c6a310e910fe3ad8759102e209c3748715014210fc2278451002147f615a8515062e080c8e04e0190761d2641687848c8f201c3ae419f9b4e067c72182031c7a1d24700804b040238fc0d78e4503b215bc33c82e51c3a47f472386b10c8e1a8c32c84750262044c51a8dff148606542488a54833f369c0cf92cf033e19e432d864f253e0dac17b52d1856a0b143bc87a110464ac294fc19f0cf2196c327929f259b0dac17a529f8cf20b94722525f8f8a1e54388520d85020d226ffc6a10d4637fa0cfd217033e0f141ec83d107ae393c7258e490e03017c20c83790775067e3a48e010d62191c32c8e470196067c71f92d103fe09dc06f8e3d0096043c084847502ae15bc0ea81d90452094412081a31bb6390492380b900620854040875f0fbe1c3a0cfc0530cf209fc92f920d033e01a40988e4505ca38720cfc701102e1f0c37e8825100209fc02e87491c021acc35782af0c5a188c7278e5304f6102421a85f90a5a15cc0fa81af036e067c0ba8262a41b0304906525f806200d46ed8e3d018e0944157525987c20f02906c62d1c9d47f617092171ad547d690b8e42a32f20743cd47499b4e465c3a4813313e31a5c35086a314d227c450183290a29465e3a486790d421a8c7228da7040607fc7218e3f245a0b947238e1d025a37fe53489f10652280a3a4c7491b4d21d60db8285044d1d2633c8e4505fe03cc35086a31bfe29a44f8887514ce1d24416877190364ac23a4c2b500a619e416586970ee21e1416183170636070c0e381ff06660cd410a8e3f0eb60b9440b8e1d0e561d226ffc12d1c3a0b941b58d6b9c7e08047214bcd8a5a14925bace390d8e38ea56bc27f03e5268634889078d5a206c416882a91c31dd43c1c80d0ea519e65ba8ad70cf21e0c4708c8d25a61acc35789071c0247dc8f192271bfe00a46ec82d11c1e381c1b581f3050a382c5e68e08920f1e0c33c833111c2323496989a123ee478c9138029002e) (q (ReplayFast.packedGroup 6 0x624192930100a6028438d87df10124c9473d92598aee17ea485c07b0d4a1a8c75786cd844e131601683fc859f132c485936d09961b34753890b04ce02bc73b8f03098a13248f8818900de014c34b86a10d460c443638c410b6e16ec92c827f1d7a02fc0508719100e1e4419d82cb059e4ca292cce7709963c0c36386cd1d4e0c44485826723e20624037805324b24bec050532982524ca297dc6a100c627ca92cc4cb1d221a8435186c7062231042dd85b7098a13240c486970e32201c3c892fb06751b3673b91f100de0624485826700a6132c13e8ebd017e02ac2278f03050e3b7c36380b3015e1b3497e857324b24a2297ec0a10e361f7c40485fa92171b3473b84cb1e06131426491f1031201bc02992fd1d4e09d49a8890b1dbe243c05087150e32209c40387590f224d4c9a7490f817e4d62485cea70d420c44363890f1216033405a53519cee132c78192fd1d4e09d436691f1031201bc0299351014202fc3168ebca6a339dc26592fd1d4e1b3435093191dbe0d249a093531d214c6638c88070f22106477880b11e0609d40c483110d8e0cec98c82cb02514cfe78186570c9e1a849b552fd89964cfa366ce77099647c40c4806f00a63bfc06086cd04ce028438c88070f224d4475392fd26db3b7c145828126b94bf635792fd04fe18ba97ec4cb25fa3c0a9b5c59b251230f29a8c6af04fa18ba366c4cb1dfe030473b8f03098a13248f8818900de014c366933f1d4e09d405087150e32209c40387590f224d3c02e93511dbe4d4e90b876ca6a33c0c35086af06221b1c48780b5019618ba9a7c6a11d224d3c76f934106914d3e74881a904ea0624037869706221b1c10982190676177c2dd92faa67f1a8c9a746cd89963bfc0608e771e0647c40c4806f00a61a84058842b07564cfc753827501421c6440387910d9a4c9c1a6834926823a441708ecea6830804767835f1d791b362658f0304ea062418886c706760b2c36692fd831209d497e533f815a132c351933e9cef1a9435193411ced4d1621192969cef18849a28e7705060a349b44e77a68a3c1435093531cee3ab49a8818724963b8c1a6921705da4da676182011d2d4d4635086a30c3615cc9a28f0126d63b8c9a8936926c7100c029837726c54dae35086a30c3615cc20180c100de014c13980a10e2a1c5c41388170e6e1d643d583e926ca4da62c38ef8a6cb014c9b1c3cf076939de351934500f239da9a9d3451e023c1405684271df24d8c77193611d5a4d949a9924aa6cb1a841a483cf268a3c04060806f00a64d941348ec326cf0d7c76a536588061b8a9a8cf010806030403780530f56205c38b80a104d24d429b1d345084e3be41e780ad080603040378053030e4d8475682730dc702843718712a6c31a8c73bc44f1ced4d7e05f80b91bd14d169a2828d050602cc05584cb0d4a1a8c1fd935d9d7a4d361008e90a68b188435286a326ba4a5435086a326ba186c9a284cb1dbe4d342c4928aa6bb4d149ae84cb031201bc3508401084e108c7788edf269a3bfc1a6932901820b2c06c848b254e09a49ac535d89961a94351935d252a1a843518edf1d4e0d2403c844f04463a4415482011d794d7635180ad08464cfc7535359a42e3af29a2c62126894d1e3518079044e007c35986af0d4601e41118227016a06c49a55345a68e1a94351934504e64d04265818900de014c35086a31dfe030420380a10e261c5c41288170f7e1eac9ac861b0ae64d6c2c38ef0a6b7101c0608053079e10d428483b6a6b301bc2658eff01820624029840701421c4c41287bf084e3bc41e79358a583014c0d1800f03520ed49608e90a6b33bfc20386a1180e142c217534f80f24cfe227933ea68f4d1c9ac828f269e3b8a9acd34f1dc6483c76a5357804202d29a3c6a50d464d049a353558456026a9a3d34709963b7c147920f1d9d4d4e9328ed4a6a3485c761534f8d460c447568079089e0a2473bc2271d2e06c40ff8e76a69b3b7c14792651d9d4d2e0648264a69301e43518289044e00b4352842307fd4d1e188934589961a94351934126871a8c7538079089e0a2499f534180f6108c1fd533f844e3a440d8933d83fe39c299dc58f07814ce62438ebb0c4a3bd299bcf0b091638ea99ac6a50d423a847138ead1d5e122c3638d56a66737ec9338f04a66337f49338f08a6333c0c78086c726314c1e7718ee11bde132c983532f9d5a379475584cb24ce3a9a996c3ef1dbd4cae9168e9ea5c71b1c971471d8e3a0282994ce39099638d272dd2e11cb512361f4848ca3df1a9435191eea64f1a943518edd1dc646342658edea64b1bac2658eac9cb73a8413a8ee496eb491c35286a11cb630b40a480d916e9396e72d83111c4e3ab4363848b0a354c8e2d1830aa6430f3c0968068a63f04b408f531d8ae64c6e0fc82af05960d3c19b4c8d80a6028438c88070f221c5c40b87ab0e2a209c3ac83cb06e20ed42b981f503f2068c1658213191a0cda98cc6a50d4230b461084cb262f122c71a531582a24c4e9468e52a62337d46fe84cb261f16f41f852e184e64b82972c2cb03e52f365e684348b7348b476a45b5a5521f0a246c5bd07d9121e35086a325c90fa61398311001a003c0a483e904310b5694b8ef0859f0b54167914e861f1b1c06c84cb0b7216d40a481450a32146c18784f7091a121c8a7530da31a) (ReplayFast.packedGroup 6 0x2f361e78bcc9ce34c9c13d8187059e4ccc09e8e7126b54dae8ef8ef0a6b70b3c9ad93678d4a1a848ef8e8ea6b71a9435091df270d39c613d818726ba01bc35286a11ce239fc9a980b30a554d4e03c86a3044e06c472b4e7180a6028438b88170f561a94350857726c614ac20d8ddf84023b0209ec07900de014c05082cf0d4609f446092590446089c11481a3027a49ec38988250e0e01bc9928df2827b01bc02980a10e2a209c3728713104a1c1c6ef803503fe3a446f083770279377e38a88270dca1c4c412870700de014c7388ddf06ee00c409ec13d01014cce13d806f030e014c0508717102e1eac35286a11d4e39ec999934fa3be3a92999c6a50d4215dc9b191551d554c9e16786cd264d4ca693d9274a64f3abc03c844f1d324d3c974ceaf00f2113c74c81ff25d1471e73b8ef10806188477a4e77881610143108efe9bf709b413b8e7e92171a8435182890b0e186a366c6a50d4216e6214852a859f39dc16786cd1bf6240c77191c70b71240e485806f030e0c44481490b8172030499949038d461a9403d890318fa4e3c78249038d461a948c68f0b1df2104c13a805301421c5c40b87ab0e8e240c02e8719100e1e4438a88270eb209fc9be8f0512164d942b981f503f2068c16582190be20cea485c07b0d4a1a8c48549039e1609d477c80530cae193c74b859b035215dc0f5890305960b440948e389bf70b3c3668ead00f6113c74b8dfb00f609f49b046cd859e1b3405f8ec3018218b478253078b364afe2bb8c38a4b309f495f46cd9cee0b3c78086cd1dc649642dcce970b721db292cc2cf238f37ec350828126ce0d22366ce77059e3c2c207806f00a6061c13d80a10e2a209c39b87590f6e1b34534848d1d591b3673b82cf1e16103c037818700a609ec0508715104e1d6474b86cd1d5a16f418881a904311b361678e971cee3c2c207806f030e014c13d80a10d9a37ee1008ec28d9b01e438988250e0e0b3c03786a304fa4afc1118dfb04524c9209ec13d00210b3e73b82cf0d9a49648e39327017203049a99306a64f1b3473b82cf24b2471c772827500f647c40c4806f00a61a9435180a10e261c5c41288170f7e1eac994876d264e4bec9c78ee0a65339dc8f8806f03121b341679259238e3b9413a805301421c5c40b87ab0e2620943df827f26fa4ca435186a5231a4dac97dc07b00a64bea998c07b0d4a1a8c9ad53299dc248b476952fb8d4a1a8c1e784350a1249ca8e3c18900de0c4497d827f26de01ec35286a325f602cc1ff802d04fe09cc8f880530142471c38c871b0d8e201c3ef879110120cec2fd82cb00ba15cc0fb52fba5f602e406093310d8e4ca43508c3d00ca16945fa52fb84e64bec9c09358a6b7242c9b251c78d5e471c03d86a50d464e3c78452fba3e2014c050871b0fbe202438c88070f22017497d86c706760b2c9ad85faa5f74df48f8805301421c6440387910e2e205c3d5805d0d461a948c68efb1e124de419d82cb25f64d6e2b981f8a5f7014c0508717102e1eac38988250f7e4d6a92cc2cf26e20b3c97d9259017e02e40609307242e4db292cc6cd1cee4bec77282750d461a94167918d00f647c40c4806f00a6028438b88170e8e49649c5938d26f64e3e20b83faa71b47c403781891dca09d402980a10e2e205c3d58713104a1efc9c6857726b54e36744877f8efe3a129c5ce8f270f080475d52599cee47c403781890d9a4bec772827500a6028438b88170e8e1eac35186a5059e46349be9387271601bc0c4827500a6028492c9384a7171a8c352918d0d424de49c4cedd06920d7c7665387a6f63bd292cd25926d54e1635093739d124dcc1a452598e361f7c404827524b14e0e165834ca6fb01ec35286a326f94dee13a80530d423a5477081a90aee0d3416581eaa6d7485c76e52fb9cee193c35186a5059e463432b859b0d9a062403786a1062209cc9bd86c7187a4e049b580c125f54dae36391f100a602843898719104a201c3df879126d60cea9c0c417252d4dae35186a500f60fec36386a10d46193c352918d0cae166c61e91f1082e4e042bb936b1d294e060f48e8ea6d71a841e7936b08694dee9bd80b901824cc29bdce9904e6193c35186a5231a195c2cd91f100a6028438b8719102e201c3d5879126f64d429bfc37b07f94dee35186a5231a3bec03d91f126f64de4784937d882e033c9abd35707fd4de602983cf26f14dee3508c3d03d20cea9bcc07b0d4a1a8c28892738766242e1b783fc8d9b39dc48586cd14d24d4c75046cd921649cc366828704fa4dde744937584023ada366d2730d9a0b3a9b9c35f1d091b3635286a300f61b3297dce950aee3bd2772d2091dc949ce48586a30d4a0b3c8c68e7723e2062403780531d5e39ec750827926ea4bec9399372a6eb0b3c9b8c07b0d4a1a8c9b853738e561a841a682cb2462389c9328e9e92170b3c03d86a50d46242c9b8c0b307f54dbe05f80c126db4d7c9338ec0a6d7142461053598d5e18ba9a8ce99269f0804762490b859e39dc97d932f121513163508bf50b4a1312997ca6923e201bc0c4805325c2028438d87df10123abc36385fb265315cc262c05d00f61a9435184c503e94bee03d86a3016e02fc05c80c1265e089c00f80b5082e3b0495f8df8921739dc35186a5059e01ec48586cd25f54c960188084a5f71b1c73b91f100de)))) (q (q (ReplayFast.packedGroup 6 0x3b7c9808ee501421c4c38a8825104e1c1c3db83eb000639a41f78ea09cd31a8c92c8223265637ba6f9c6a30d4a463476f836f06e63b6c0ff8e6907be15bc02783a2859f10041d8809700de014c35286a3030e37cc98080a10e2a209c3db8e21231a4db4167936ea6e31b1c780536f8d4a1a849b786c71a194dbe1f58f00859f0ec402980971be610040378187260202849b68e210e2a209c39b8719100e1f7435186a5231a0b3c9b783c50e361f7c4048717102e1d1c058836f001a003c0a483bf0ae607ac19885faa6db1c5441387590e6e061c03791ef25d20fa49b642cf830e100403786a50d2e1a843518e971d223a643638d830a3214b418782cf1c494dbe38988250f7e1004218536d8e2a209c3db8401012e01bc1f591eea6c31b1c28d534f86d60662710c0970d4a1a8477c8e8f1df61b1c61683111c4137ce0c38401016602b403786a30846109c7788e8f04ee02843898715104a209c38387370eb21edc1f5800307d23a9492c82231be64cae11480849cdf061c03783e91c433a940ff88c11cdd0ec604b806f00a61a9432b864f0d420eac20283cf1c42188c980859b07623b8c7448ee5031215dc0508d7f0e261c5c41288170f7e1eac21a850d24e50ec6710862326020f3c202809700de04dc02986a50d46061c05087150e2e1c644138817100e1cdc3d587dd24e6032c1d8807b07fe008401580b504fa04945ba43b18e2e205c3d58715104e1edc32783ab0cae166c202809700de0ec49b2932b07d64a22995c405012e193c1d586570b360ec438a88270f6e01bc1f58f0287631a94350837707623c0478186c71afd49ce1d583b3076e0dbc1bb8dff25123c0a710c3cf080a0eac04b806f00a61a9432b864f0d4238847718e890312188c77293010b3615dc0508d7f0e261c5c41288170f7e1eac21a850d076d388620283ab085a01bc02981870c464c0421580a124e6388405880ad0d4a1a8c09292cd80560ff2710c06f030e014c0508719100e1f7438a88270e6e02cc0568097026e2dd49b088c1091638840ff8e24a4e71c5c40b87ab015a0f3c20280530d4a1a8c93942cf815202c432d864f02524b340d0413d830e025c037800d06ee05241889342812f0b3c04b813d017e03048f69217267d4c1e0509251023d4c0e35086a3051e186c941c587260648b61008e8e827b0b3c35286a1027a14aa8f6c6a50d4245547704ed385da0d32767c6a50d42455490b8ee09bff1a943518c3980f60ffa0a0d1ed016904f616786af083610a431786a10166025c167842527120b3c214841b0d5e18bc35080b3012e0b3c20d813d1dc20d241af8ed2827b0b3c214841b0d5e18bc04b82cf084230e409e8edf245a3b3a09ec1411872025c16784291dca04f413a83cf080202cc058806f00a61a8c1bb85bd17e237fc2d781f5187e068c10c92830eb6209440b87bf0f5610d424d83b29bff1a8c1e785a517e10506200806f012e0b3c2148ee5027a09d4029814101421c4c41287bf179930e604b82cf027a108405986a11bfe30e476f834906be3b3a61cc2cf0852193c21286570b36025c77280b30d421a8c2de8c390aee4dca6ffc097059e10a4772813d04ea108420080b300de014c350814101421c5c40b87ab0e8e4e140d4857726c607ac9c18ede827b0b3c214841b0d5e18bc04b813d14d24cac750413d812e0b3c2148ee5084a195c327859b027a1a843518c03180e17c4600413d812e0b3c20080b300de1a840a0813f18fa04f492c8ea106920d7c74f413d812e0b3c2148ee5084210046f28de104f204f263ec03101061c2441387c11799025e16786a50d4231f4060809722aa141c94043fb8836109477a4097859e31f405c80c1269e01d405f933f1bfe0c4405b86a50d46025c9b583fb260d4dae02e827f0169025e1678421012d4d3e35286a122aa37e2983c6a50d42188c8aa8eff1e1216f4983533f8d4a1a848aa8ec09bff1a943509155091b37e492c8eaa812f31f406080b9017e026404b80b7030e0b3c02980b10166106c21493291dfe3b046fc837724b23aac18885bd260e123441387a90f1e01941da857326360aa40318dfe891b1cdc3ac87b709194c1e1d586570c9e1a8c9838e9498fb1a9416786a1243631f2738c3d5085d31f616786a50d4231f4200852a890f0a342434c7d9ce209cc0c382cf00de014c35286a101421c5441387370eb21edc63e933f091a4daa99fcc7d059e1a9435092c10a554c7635086a326d94bc61009302a58310942148efa98fb0b3c35286a10a5639c4139806f030e014c0508715104e1cdc3ac87b7269e123499f805d0bde1c5c40b87ab06220b3c059841b1dfe0f3c9608213045231f41e780a901660174037818700a6028438c88070f221c5c40b87ab0e2a209c39b8713104a1efc978931d26c94bc6037800d0286055c9789182a67f4d3c2f783ab1ce209cc037818700a6028438b88170e8e1c5441387b70eb21cdc18886570c9e166c2468e91267e4a240d481eb04020cac75e8ecf06d62f72246c18700de12329b6c28d253d4d3e738827300de061c02980a10e2620943df82cf179a1a94350852b2653106c2148f08979b1a943508bcc9ce30b3c73893278d4a1a8490d4e71859e1b34994932704f6061c167806f00a61a9435080a10e2620943df8e7114d24d3c9adca690d4a1a84930841b1d56) (q (ReplayFast.packedGroup 6 0x4b6c97492e31d994ba677084191db94b8e35286a106221b1c61652db9c623c2420c8efa9ddf3aac20c8ea49c6310742138ef49313485c095815b04fe29a404b806f00a626243118e5b01421c5441387b71dde38c4037805302b629a413f812b1312188c72d80a100ba025c35286a125b60c4461688fd0d8e323605a80cf1e112626095815b14d201bc0298c8d251e396c05089891dc2106c77149898e2a209c3db812b251e056c534809700de2624481841b08424ca44c78efea51f10a420e8f04991b04ac0ad827f14d2025c0378053251e396c0508715104e1edc6468eef9d423b84772937d131e3b7a646c06f00a6028438a88270f6e1cdc28380a90256056c13f805d012e1a9435092db062230b464681490d8e3bbc0068f0922a60fac98c52db8e2a209c3db812b02b609fc534809700de3aac9be8e219c423a9a947c06f0846107477f8ee11d560ddc13980a124e71c5441387b707d549a629583e89df30b3c76f4edb94d2025c35286a10a563b3635286a31df23ab4785918d06224be47804e318e2a209c3db815b14d21a943508d838a56240e04b806f1e163ab4481898f1e0104ae095815b04fe017404b86a50196250405a412ba42e04aa611c4271d99263e1bb930e8d8b0ecc0068377024238d2187c6a50d4230b4611850d182d04ae095830f030e0fa42128edc861f04ac0ad8a690c46396c04b806f00a61a9435180a10e2a209c3db830f1d423b74772918d26590c3e0ad8a690c46396c037805301421c6440387dd0e2a209c39b812b0152025c35286a10d464db418786c5062230a461685bd0be2309c2c78ef908423bc2362cead084a3a92187ca6900ba01bc35286970d421a8c3638c2d1b061464188852d0dd60c3c713812503360344947412b82b61b140c38185025638c2362c15b14d2188c72d809700de014c05086c50e2a209c3db898f1dc6108476f8e2186ee0faa4c7c15b14d2188c72d806f00a6028438c88070f221c5c40b87ab0e2a209c3ac87370d8a02a413f805d012e26241888149001a002c9b282130ae608a498d498994d23ab438988250f7e4d6a362c3cf0c46056c04b806f00a6028438b88170f561b147728989025704ac76349898d4a1a843518e310916354c1db85f11aad1b16037842d0756141c21580a9015a056c13f805d012e1a9435086a30d8a0c446168c8d0d8e4dfc77746c582b609fc997412b80ba0b9456b802902550fa60c381891dc504f638b88170f561c54413873726c64d9409e8ede82b7485c0ad42cf8d4a1a8c03c92f51315056e167815b0c5a3b820adc0970d4a1a840ad84010a560fa22bac6a508021a8c94a927487d3100435286a30c4647c47858413081e4c3476d415b82b60b3c93080970d4a195c32786a10d4602b4059841b084a10a4210932907f63a5477f859b0aee35ec6138d7f0b7a0ca49998c7b0552088a0adc2cf012e1a9435083e90c46056c74b8e951d321b1c0678c2d131e264c05a831125b5056e0c3806f00a60b3c1f486232602028404b86a50d421a8c0ad83ab231a15d4362831118524b8c61646c580be1b147828ead019e37ca362c05f012e1a9435086c71326032c05a827d25fd15d60c3806f00a6028438a88270f6e1d6439b809725d20ec48f7415ba602025c35286570c9e1a842cd8edb02b615dc4c48c271afe0c443638e691d59056e38a88270eb21cdc0c3809700de1a9434b86a10d463c2c9748311035230a461681470292084c61386c501aa037406d82290bbe15d48a78e1b02b647cc6fe43e9859e025c35286a10c464c041f48e2108323c1474a8f090d8e30b41888eab118207fc73a43e9830e01bc02980a10e32201c3ee80970cae193c1d5859b07d23a5c74c874788fe4d821f4c18700de014c0508717102e1d1c05980ad012e1a9435086a307d215dc6138d7f06220cc43638ead24d207aa1f4c18700de014c0508715104e1edc3ac8737012e3c2c78492e9082e4c641d8c3e907d50b3e16783b1080249821d8c3b11d120b3c35286a124e614aa995c7bf086949ce04b806f084a10a42108edd1dca3b7c2bb837726c60fac3d48e6f904e1eda1d8c3b1080a1024201862323dd0ec616786a50d420ec42954df380f209f405a4bcd80a60f3c93943b1830e0b3c0378053084a10a498080a10e2620943df83b1179a3a3a1d8c06f030e014c0508715104e1edc3ac87370c9e10a432b84250b361084058809707623bc473783ea876301bc0c3805301421c544138737012e1a941d883110292309c06880d90aee049471d43b180de061c02980a10e2e205c3d592e9266615dc460936326790b3e04b806f00a61a9435183b11db20b3c7718e891dba06248c68edf0c464c040508715104e1edc6f983ea9db31a943518407080637b2167c2cf0762025c35286a10c464c0476d805f1db23a5c74c86c7185a264c1888e7b04fa4bde06580b49db301bc0c3805301421a8c352918d0e2a209c3db8737030e025c03786a125ee4d3c1888c2d028e055c76c930f26e13b669958ed8a69f017c38a88270f6e025c0378e6907d61baa97bc715104e1cdc0c3809700de00340a4814503fe0c440ab92f72657032c9a74edb8d4a1a8477c8efb0d8e30b44c783111d4a39a613e86a300f2088c1f7c2ab01690b3e1d8809700de014c35286a3015a02cc20082cf1dc63b740c4918d084e) (ReplayFast.packedGroup 6 0x4c140508715104e1edc04b86a50d46240c7708ee5131e3b7c5aec07b271d240e3a3871b00020fa40378053061e04ac0308a69260a028438a88270f6e1d6439b80970d4a1a8418888fd0292051c006800b01aa055c1098229045a08ac9ac8903149a4b8c6c14a4d9c3637f473c804b16b9240e3528097062223f43508c2d00de02a420d841712064c44363808b1c36012c73c47478002018453480971d563a7c3a383fb1d4a1fce02e83e126751d1e3a3806114d200047558ea10e360fa40378053061e04ac98280a10e32201c3ee8715104e1cdc02e8097026e1a9435087f322aa04a45ba47f394d21a9435082e50a564cd23a3c06114d2000475583e900de014c187812b260a028438a88270f6e025c20b8e208e3700041f4806f00a60c3c095806114d24c140508715104e1d6439b86a10d460a343a387f30e363b823f9c001012e01bc352831111fa05240a3800b01aa055c1098229045a08ac3108e171bf239d498e804b0152022a3a3c28d14d21a843518eab0e37107494f46c5a55a3a62030c30f00c21b1400083e900de014c526930101421c6c3ef8809167a3a6474793671d2a017c20c87f31d2d1b16526830f07561d1c362864f0cae166c09580970d4a1a843518c29185a309c2f8935096bb03240454747861e018404b8001149a0fa403780532602028438c88070fba0c3c59e8e991cf62d7493087471d2d2d760599352967b080418743e9830e47b41f44a4d8c420c3c000877f84023a52187c0010256025c35286a31d820c3c3bf8ec510223aec0ad841911f23a742de83e1198a019c52648f9850e4d1a408c76d1cfe3b1435986a50cae193c35786a3075615dc2cd8d7b184e07fc408820b0b7a083c75e8b3b24ce0982408ce9d050e397a187c00102563b0403780531d6e061c3bf8ec504f6028438d87df10120c3c75d841900be3adc762827b24c23b0c3f9c6c70bf60f842b983c0861f04ac75b81870efe000404b830f1d82084420d9260861f29a4187477f825600043108ec0861f0c3c74e40018002101420484031db21b348f745bf86220b445ae415b8d4a1a8c91b4001885a04ac35780010c5d036e100877e8003000435080db051e0d340ad931d05c2308a0adc12b01ba204498140dd9d76109c243930281b70004095809700de014c2df80db14d24c7498284290846109c1f48ef11dba3a940508715104e1cdc3ac87b70761036e00085bf0d4a1a844089269000216fc03080010b7e17bc095809700de014c35286970d421a8c13680a10e2a209c39b815b062230a4616814901ba036c9418c270a8a19d42bc92f30fe5056e09580010b7e20440ad890b27152046213922c8b7f17bc095809700de014c35286970d421a8c75b8ebb030e4634213890b1d7a121c74e8b3d1cfe37ec6148c2d25e202842df8c270e2a19d441385790e6e1fcc0a4882d01ba036c4084001885a04ac35780010c5d08461d5864f0cae166c35286a11d6e39fc7628ec3027b1b1c2bb8d7e800308441e780970d4a1a5c35086a30bde0004192828f0c3616942d18cc9228a331a000c211263a1a943509269079e04ac0378053027a4b9c05087130e2a209441386fd0e6e0c3c00086c5862201861008e888003025c03780530d4a2fa40a4800100d216bc0308c2a861f01bc029812b25ce028438a88270e6e082c04b86a5167a23e40a480d101b24be209ec12b061e04f46fd826b1d1104f6187821100de014c35086a30142056c9a4828925d604f2187c12b1d6e3a749a49272842310b409586af0c5e3acc05986a1085208441f48ed32495084621184291d6629a405983cf0256025c02986a50d421a8c6468349069a0d3c16582e105da3be418782692462354c1088c16861f0f3c095806f00a6028438b88170f561cac36292311daa0c3c98b52319d86122c7154ef987563ab47538e2706ee48c424587310f620eca646c3cf025601bc0298c8d08463acc534812b012e01bc0298ea11d3a3a9c1368ef89d6710b409586af1d6618ba76dceb725c63b12759c12b08523acc0c493689d6710a4095936902564ba41058eb3246a09c473f4eb3a5d21a840598edb06920d3c21183cf025601bc02980a10e2e205c3d58eb3061e4d04748430f80de014c0508717102e1eac38a88270f6e1c4c41287bf079e025c1bb936307e215cc922820f086a14b41874eb38166014c75e837707663acc24592651c554ba60598edb015a04ac03786a305aa089c0d892f525d209ac72b52e9816604ac97452f9824a38aa97ac6a3016602b43508349069e0b5411182290846014c0508717102e1eac97a92450ae608049b18e90a5eb02cc974ce7f03fe397a76dc42302563b6c9bb92738256025c03780531bf64d0c77cc0a106ee49ca76dc3cf025601bc0298c8da5ce1b8a16ace9d02b7080473d412b812e1a9435086a30526056c02e8a6904fe04ac20082d5191a4ce476d8ee5081e262406780b5132617d44c54edba3e2025c7668ecfa4f615d2646c2d5080209fc1d5840b13124df4312927493134a5c77f42d588021014204840323de121c16a412b825626240c392171d9e0fa24c4d217131204ac0ad827f14d20174149809707f64ce477c8edb191a4ba277ccee11dca033c9be8ef901693236352831125c623f464652e98d4a1a847578ea11d561b1c067899301690fee1fd8e311dde))) (q (ReplayFast.packedGroup 6 0x1e413e899b016910ae31183ab24ea000404b9301028e054402986a50cb6193c060842b00ee47dc0aa82cf05fa0344070827d089e131403880a10e2e205c3d5872b179a1b142459248885703041d592750002394c71f8e4d0aee0182167c6a5059d0c360009314828f188c00081510d4a1a8c0598147091a025c1868a6925c210ac96d8eef0b7a1c6c77884191dfd10ae05980b10c4629a42ba91f70d4a02b40aa802901a2123420083ab15ae0b2c215937d04223c1471b8eab09161bce03892a6885718b42154575800205447278e5326fa4a32186c001028e123404b80b3015a188c0a886a50d464c0418692db0aea47dc0aa802901a203841138eef0b7a1bcc38dd18d26fa3bd2379c5f70422106477845759c9e1064725448d816602b400081510d4a1a8c20d93290842393c77f81550b7a00a41138eaa861b193c31186570756166c0a380b300021a84186937d1e12393c74a8f050aee47dc3638e37090b122c6b4430d8002025c3119301016602b40a886a50cb6193c351830d23ee055417e802901a2038411385f70172113c29785bd244e37d2227c64f0cae0eac2cd8ead090a113a186c00102a2394c71f848d2519051e20080b3016202b4311800100a61a9435180c1061a051c04b86f314d24b842ba91f702aa00a406880e103ea1c6c1f3918d0dd638cc7098071025a028456b87170596495238dc42d0b1e10aa379c001061a051c04b862326021bca0a3c0b3015a00040a892c124f610840a385bd1de11bce0608401016602b402986a50d4615d48fb81550052034407082270bee0f9c8c686eb1d1e38cc709807105a204b492145f7880200040a880530bee01c40508717102e1cac36285bd1d2238d42db8e148d8b014c71d8e1b0b6e3a622fbc401016602b402981411cf6389c03982d10142494495c45758182100405980ad0002054402986a50d46392c729918d251a39344609259044601cc71e8ddb0452028401a927701090c3605980b1015a188c00081510d4a1a8c18691f702aa00a4070822725c212240fa85730aea10842fa83cf0182100405980ad00a601840a08e351c2a01c4019812d178515d631185750619122605986a3015a1a940aa8029044e038406891f70002054432d864f05fa15d421084890beb062c71d8e350b7716f47134489a5c20304200800102a2014c244848500e2028438b88170e561b1402985771c76386c2dbc2d1256d12261d5864f0cae166c0608401016602b402986a100c23c0c74881411c6a38540d48071091115d61d586a3015a1a940aa802b085a0ff4215452fa44e37f2262c001012e0eac32786570b364b8402986a11e163ab474b8e391c3201c42bb81a909130b4409685f71795121675785771cf5113e3508eaf1cf6389c36382d117950c361e780c1080202cc000815100a61a5c729827b089e29a49238e41251a16ec2db8421012e394405086c70e261c5c38c8825102e201c3df87ab0fba4bec262851926c20c342978489090a453a227c0011ca6054471f8575251a108422745758002123646081ff1c79113e0008e531c7e15dc1d5864f0cae166c13d80c1085a100402986a1012e10ac72886c7133a028438b88170f564cc2187c48b263d0b3e03b8155003a4bda108c001017203046fc92271c9d07763d386fc81b7000435286a31c8e3a8403b80da828f000435286a31c96036c752414180021a943518e4d1d4e036e92e8154812f062c0c78e3923ee3942032c073079e014c371406180a601cc379936280031a943518097000202dc05f80c100c2036c9af8ec100ea499c487812b2412204475d841911f23a742de806482570a3c20e920f0281036e90b80618002030405f809700c2036c095933f1db63b0a032c06507c2331206dc097000202fc05c80c100c2036c095935f267e3adc7628e9d00ea3b0c22786c704223aec00080970d4a1a8403283e1199104ae04b8001017e02e406080610c5a036e35286a31d823b84784848d06224b8c6148f050b7a3bfc210898880c304ac20e8625000202fc06080db00c23ada095c001018202e405f8ec11dc21234030c3110002025c352806313d100060958061028e0004904876d059e0804955414780c2025c35286a10d46051c00091f1061e15d41888c29185a17d40ee457580c2000435286a3258a46342ba40018c420002366c1570331000603080010d4a1a8c3668ef5231a3bfc20692808d9b0184000840b08223bfc9938f04828f01840a391f1061e0fa4209840f1d9e0fee35286a31bd90fa635286a103b90c3e03080010d4a1a8c784840f0aea463477f42cfa4ae3b120a3c061028e0b3c375840d0d9a3ab2167c4111cee4c9c756414788024d2448591c681b73b0474e8289268d0186095830f00c2051c3b680da828f018418780010d420a3c1a6814704d22cf431082cb00de3a54176931d1c6e38c494780d9030a4c2a0a3c30f000218847558079089e1dfa030c30f000204ac04b806f00a61a9435183e900c229a498280a10e2a209c39b87590f6e1c6c3a38903028e3b847728edd231a3b7c16785bd261e00340078145042a055c114822d1bde0324048414787f64c141f4806f0d4a1a8c1888c2911fa05240a39359001603540ab8213045208b41159297149a4b8c2de8ecd24f63bc2481c7470e3600041f4806f00a60c3c095806114d2) (q (ReplayFast.packedGroup 6 0x4547448a691d42113c2de8ee5051a056c0a3818d1dc610a498e414780a6051c050415b8802102c2438edc828f014c38b88170e564b9408e411580ca036c9ba406581b6000435286a100ca045402e8a69089e4d140a386a30d4a463403d80010d5e056c7258155005647fa0adc6a30d4a01ec0b5815b259a05520adc00100a61a943508e431c3a491c72980bf0826028438b88170f56056c6ff836f06f639241e583b3091614ac728416b82b637fc015812482b71abc8b74147a436025a08ac0db0d461a94032918d07ce0454916815a822b036c03281150d461a9403d865b0c9e1a8410891f702aa0bf401583ff0912105c2108e371d2a3c2478282d10d8e122c5da41158002108c6ff802b23c635aa032c00102a201940a38a69061a47dc2fa8065028e29a418686a500ee055407080d1005600a406d86eb23ee4b8408a80530d4205ac7788e351c2a3a9c019812d00e20c3c050840123e214ac780430f80ba014c3898717104a205c37e872b00d204741e282cb061d05ae032814714d20c34352807702aa0384068802b0052036c37591f725c2045402986a100e605ac0508401081a103c8fc416b8002054453485bb00ba014c3898717104a205c37e872b02d616f47528e09257200cc09682cb00d20f14187c1f301660eea0b5c713104a1bf402e80531c363bec019812d00d20f142c783be828f045406d80010d4a1a8410891f7028e062c04b91df1c65051e06d8115028e4d340ad414780ca4c0406d821100ee47dc37586a502aa00a406880e1028e0c3c0b5840d081e100c1f48f0882d74b0c11480730d4a01dc0aa80e101a2484c0ab86eb23ee014c05087130e2e209440b87070e5610ac100816b010237841248e568857014c7158e0b0b6e39fa187c4c524c2121208ac06501b600040a8811514d20c348fb86eb0bea0c34352807702aa03848fb92e1075649d4029830f08563a9c71a8e1500e200cc09680a10e26209437e83d100d110ae35286a10a564b84029807301421c4c41286fd000205448fb86a500ee0554070921302ae106c246842b18fa16f4297430f861a1a9403b815501c203448fb83ab24ea00040a880530bee01cc0508717102e1cac2dd830f0b7a4cdc98f8e1a861f014c704830f1d5916ee2dd8e3a8bef014c7538e351c2a3c04038812d09164c1a1fdcebd1d3a16f4762411580ca036c0008211022a025c38d84890919045606d806526020844352807702aa0384068802923ee1bac35081470a56019498080db042201dc8fb86eb0d4a055401480d101c2051c1d5927500a60fec0508717102e1cac362806501b64c0410891f70d4a01dc0aa80d10dd60eac93a820102290fee32783ab0cae166c0398f031c6a3c04944848b12f1045675e81151c5648c403992a6828f1a8c05982270bed0196032931d01b601940a3821100ee1a940aa801d00560fec747858707850fee06d8065028e084403b86a502aa0074015820101b63aec97883c2842300046b5414780ca4c7403281470e36036c375821105120fec9ae471b80021a94350852b012d1bae913935e87f70ddc20580731bf61a9403b815501c203448fb805301421c5438b8827102e1b9439582d507f61b167128e0725464c7a1fdc6a500ee055407080d100a606a400880330402382a108c6a500ee055400e86a10d46186c05a8573016e18842958dfb0002025c9ae840b00c20fea0a3c0650002393406d80011c861a94350852b0002102c039826d017e014c04b80a10e2620943df86211c9e0f3c218406581b6000402986a50d4602b405880b30802107421484270422025c0a391f702aa00a406880e1044e113c0328ebb1de238cc7098073025a028438b88170e56080408e92e51d1d019606d80b3015a1a940a38155005202c403285758b1207d2227d2e7260a3a72215c21100a638247138eab00664c82032c0db083a0fec032935c87f7377c74a40658802036c6fd80010852025c20e821100c9051e0008429012e107410884270802390c7268e4f1c9609b403240db8002054402986a50d46188c0a38e4725ae3b9403b8155257a00ac0708e11025a036c03882750b7a3b7c8c683ff1dba100420b842104223b8477183cf031a2f0a06dc14701b609f475041478c461a94351814707f629a413f82cf252a0c321fdc14700021a94351842b07f601ec8c683ff1c9600ac0aa43fb8856188c98081470d4a196c32786a1089e47dc16782fd0a5609f48fb800102a21a8404b8485098a1bac1fd8e911c6a1b1c1688b67041e0a8c56c44c58d4a01dc0aa80e101a247dc000815100a601cc20785bd1cf63824713812d05a2047439688070e32028405c92271bc9121600080970d4a01dc0aa80e101a247dc0298eaf1e161b1403891f10e5a201c38c85750141113e0008e4b061a017c734442b828e1a94350852b0c9e188c32b83ab0b364c040a3800100a61a9435086a3012e10ac1f3807b07fe00ac1b7837b23c639247298e51250a0f2c20986c7076a26743d588170e2e028405c821124ce376a215c64f0c46195c1d5859b2602051c00081510cb61a8493a842b098a47dc16782fd04fa113c038871b0b7a4a247808e350d8e121238dc6a500ee055406891f70002025c71d93371d320b449538575817214ba262c64f0cae0eac2cd80010d42393c7298e3f1ca20c3406786c70aee) (ReplayFast.packedGroup 6 0x19a423b44e78d4a139a2ebc6a30bad13a635284e889d71a9427544e58d4a13922e3c0790b8d0ef602f83bc811701d4045409180ea02422b8c6670ae111f6334847c88f319a423c44758cd211d223dc66908f5175635185d48bb31a8c2ec45d18d46174234ac6650d29053e03b814e829b01dc0a6415380ee054a1dfc05f077d0f0602f83c08e27101476c4097830e025a384c00125311bae1c091708d8b017489d4647800237422fbc0011b9917d60008dc68b7f00046e145bb800236ba2dbc0011b5515d60008da28a5f00046cf44c5851e48fa246c555005d12263ba8487901a1da2242c31d04b9113e29b9062811b01d4062808c88671efc21943c380be0f0a215c6010dbd0fee3238738859f1f7c3c9419f8d7e0db20aac7950f79050690b80a08257209439a40dd80da02ec119803b0101028609580dd000237246df8073242605940ab922723ee000435286a11b6e368c95a8d9f1b4209b402a818b007205040408709104e1c540cf80a11b9a10348aa8dd082830004114822d258636ca095c12b04fe29a402e80dd23ee01dc00086a50cb6193c91380cb027a484c0aa82cf02ca00a42008ad703ea0bdc1b582af0b1218b42c782291cb6371c6e48da31b9a367c6d0805900e6062c05e803902810a6e01583a6842f01dc0a8412b81ba47dc32d864f05fa00046df91f7025608360008dba82570dac0008daf1b460b4414d8b6a81bb051c09e83fb0622085c06e8a69041a04aa1ffc1af07fd083610680dc8257000435286a10d5e374c927812a841b29a410680c500ea00046db805d0d661a94357828d07fe06bc6d5825d04562b948b4915a87ff0a341ddc05d0ae908360008db70d661abc130820d1b3d085e06e8a690c46396c1fd831114d2491c0008dc91ba604ac93d8dc706ee00046e985bd081e032c13f83bb055e08a410b875f0fbe1eec1f643fb81ba29a406d43e9805a0e9a1ddc00106d636ea1d8c1af03b10ce6054852a861f490410c412580f2453206ec14701ba04f208ac2890c35037609281150d5e1a94350924f01b904a626684c7229d03760008dc90252049408a8001061a0b5406e8dd1081e37ec0c384cb0d8e01bc000830f018a06640d0815702ea14b46d0851901aa1f840a287950e790c3e35286a1131a084c95a80a70142068438c852d100e1f7428c412b800236cc8ad92e31ba104a60008dc9022a049400080dd1b5e0c3416a834f00ae04a48fe92b28253103c16a8dfb030e01bc10980af0002374495a86c701421c64403879106720b2c094812a861b00046e9429b96b21a841948b9a842701e435986af0d46487c111416b883618ba092c11501ba0b5414486a300f2089c0d8812380024acc6d740dd8002372408a816b01b60b5418886a50d42455408a8dfb030e01bc0008daf024a456c6e880570352103406e88270e2a1e3c0508123053a2f62091c05b0622061c037834f25da0b2c09180d102921ce4403875d0536084a16ac0011b6d084638c80a082d704540b5420d845a2b7a0cfc403254105ae6fd818700de00046d78dcd1b6636dc02b80c308060c440d480a10e2a209c39b8759042608a4116822b1b3e36ac03a804723e603146d0808b01aa055c0a1412b80021a943508daf1b46374c8ad8dd105a204aa08ac115028f00046d34115822a04f60008dbe822b01bc31181150d4601e413e8227003e088c11492591182061c09e815b0002051c6e4415b819e106405a41478002374c2078daf00ae051a09ec1150d4601e413e8227003e230492c82230452188c037818724ea49ac0a3813d02a3033c20d80b4827b193c32b859b00021a943508daf1ba6371c8ad813d1ba1051e0008daf1b9a36ac6cf8277007602f40a0d225010904ae3638bbc824b196c32782fd00021a946d78da31b7e456c2df411581b6188c08a9313033d045600086a50cae193c3518daf1b7e37246e983110b7a30a48ad927b0b364afc6e340dd8f6e1d6439b84cb00020ec46df40db800236ca032c0b500460492000c065242e000406d80dd00c9000603280db14d205ac10892272442000404d91d922cd000606d806504221db40b580770516017490986a106920d340c880b508520bb40008e2b031a3b0a06dc0650d4a1a8c06d807b022a47dc0aa802b07fe02cc945409d900e1c92000c0650002027410880dda68a1db204ec00100f61a94351811502aa00ac1ff80b3028d0006032800102b6485c375400180ca036c350828b069a0bb41a48a6902820b5403b921324b6055c108876d244e0644910812b061a000414a809a80030274032800102a2382c74e8de901ba3b04019812d041a0f3c3aa430d9c5609a471342d580ca0004720826923e9050603280db0d420a2c1a4805d00a61a940b580772426055492d80d1032202d420082d5014201c4039814085ab0194350828b069a0b8416580530e2e205c39582d50faa047216ac0650d420a2c1a682e100024b52108d21700c905ae03280db0d420a2c1a682e1000239120adc0bf00ca00048fa40db8002054406d8065022a051c143828f07f6482416a85bd2699051e8fb928b00c9045610880db80ca000432d864f0d420a041a4834d06be4b2c17c406580021a9435180651c8e01dc0aa802b01b60ff476f40db8002019496b8e470d4a01dc0aa80e11c2204b4068801d0052036c375815100e6))))) (q (q (q (ReplayFast.packedGroup 6 0x7a48724edb8a7e157a3d1c7a30fcd3b6629f92049dab14043604ed38a0211d2089c0e102990436089801702193b3e22a84749d9b0e041de4ec58fa21ff2761c6a50d813b0631f85629d7b17a43604ebb8cca0ea619085eb0d810e7e1cf801b07513ade024837b07413ace3e287589d5f13f422a84769d5b177471e4eab8a22135a753c45508f50c6619483189d4b0e6423e47638f4a1d8a750ce951d3f1e1c8d191629d3b20743484e998c820b1274bc5490ba13a5603780711c913a4628584d29d1f0a1c1a44e898ebe1f02722c4f71c890fbe15183ee9cff390c3174e3b89e238ea73dc60f0c1a39d273cc60f016939de8cb83549ceb064c05a4e71889a135a0b0c10102c139a619283549cbf4a7439f4e57855218ba728c3251c9f180436d4e49856a0c6a723c1b1044138f603980711c793916037806d02bd390e20d8443016938f62a085c49c77112c26a4e3980ea031405a4e37802e074a71ac04924550cee188833a9c67012c0ec4e319c6606147184e339c6641ac0c690aa9c67062c0c3818f20d938c60c48187212938ae2128e1909be064c29147ed80aa122c3f6917f0241389e33381d89c4b153c2e84e21806e0f2c1da81dd00d138761e883d72221386e80985772015386626f814e9c2f062c168811c9c2b15bc1d384fd08ed384e0708165029938460a6921101de1392705c049011d12362ab848c9c13106c29445958056038c07283c30b2316442ca86629c0f1b0c2954def819637ba6fec5050d8137ee34486d8870b0e141c18662861f01c41398311061d37e60be922a9bdf01144174ded86d21b023ebc4190779095612a808e899f1f643eb84ce9bd3183436c4ddf8502032c6ef470d8e1a020a6f0c0cb03311226244823c9bbf0d8c1574ddb8a6e06826e9c029021137461b286c09b9b0b2c9524db380620f546d94dc987b201a4382878f0869371e31486c09b87184c36c4d7f8bc635fa6dfc5e31b7718042ea4db780b602d26d9c80100d118ae31586c09b5f02cc2224dab808a48aa6d3c0c7008e369a129c25315c9054614081509b4f09440474da386e20eca6d0c60301690bc6260844e85d70bc417586629b3f10941e14d83884a0f026bfc5490bad35ee2f185d69ad710948c04c8d8256051263ec2b5062930a696391b10629309e1f09180984710648c04bd98586472c3cc8352979b0f7c8c04bc38b0e0f0a5dec11f16eb45f43764b67818a066259ec41908892b9631386c084b305fc360425784b2095c3604181819206049154ad78b520752526d29d105126761bc9180933700b41d1498f8cca1b024c6c48b024126262358102906b20d41a2409d813a1bb24bcc3790785243e00f81d292171b5c1a649038ae60f0a47cc047245523068b981da9073109c1bc83bc901702fc1ec880a906b0a3c36c483386e20ed2418c361060120be0ba922a84bf179c12e425b84be1af412d482d808e031412b882b82f6022a413c6d70a512096062808e903f0a3c1a24817808e2056064922a9027032404748118bce0982407c6ad0f3e0d52406c17b02fa1b021bec37f06fa198a046c0470119202e204843090130b5c3bd876e900f033422248018dfe4a1c04147ff8e721fe68d192c685f701140ba808c85e70bcc32a82fa8fef017c8bd40618816018233cc0710cf11fd60608e708fe701cc4c747f180b24aea3f6c40d24c51d5603687548fd71a648a247e58096462a0adc05f02b51f8e20293648fc301b499245158d3e14523efc00122b51f7634c91bc80d3014c03445c58d3617122e1c69b0b85170634d85c089af1a7426b44d38d3a134a267c69d099d050e0378142810b01b4042421580e208520a2c06f028905260378148876b01641da408180da02021f6c07307d90ece02c83b2877301641dc43b780b20eda0f5c05703d5048602a8120823f015408f411d80aa04721f5c07307d5020e0368082843301c410c43f180e60fc2364c6990d910c5634f831489ab1a7426a44d18d3a134218dc69f06350c6634f8318862f1a7c18b46cb8d321b2a367c6990d9d10ae350842a8fb3207c40947d5903e1fd23e8c81f0fd51d1e41687468ecb20b43b246e9902e1ba2391c8170e451f3e41293088f6b209440047a1904a1ed23cfc7a10f3d1e363d0878c8ef31e843bc476b8f421daa3a2c7a10e891f263f287e28f8f1f943ec47c58fca1f223a1c7e50e851ef640687fe8f6f20343fb47ab901a1fb2378c8390de11e9641c87f88f4720e43f847958f2a202a3c9c7950fc11e463ca87d08f1f1e543e247818f2a1e923bfc7df1011114e40384528edb201c3ee4769900e1f3a372c8270dc91d7e41387a28d5b20d4356475990661ab23a3c82b0d591cf641886ac8e7320bc3564643902a190a378c80f0c85114e3e3845280231bc400846ed8dda0042374c6e900211b963728010866f0c440c38273066d1cde06c805524511cd620c87f28e5b017456b443f8d3a10fa395c69925911c9635087808e3701e48ce471980f2466238bc07923210fde03d83f6812701d404941f380ba07ca1fcc07b07f10ff603d83fc8ba71a8c2e941fb80ba07ea0fbc05d03ed07d602e81f483f301740fc422780f2089a10fc079043d088603c8220844701e4111471580f2452a112c07904491b8635086e08dbf1a8436f46db8d421b6a36cc6a10db11b7635086dc88ef) (ReplayFast.packedGroup 6 0x1fe42c807f087e14cc25a88468a67407434f807500ee0c7c282818301e61d6427791bd0a0a0c7c2ed91d4887f14b4253884e80ff212c34f84f7094e01fc46f88d5105240748d588db027e10fc46c407f894e01fc24d895a80ff293409a884b09ee1a7c03f85e10d5a1e3415c901d0a660c5c09f8759893625aa299d01d149a04d442584a70a660c943ac813f0f911d66192901d149a04d442584a70a661d643e4d1d90a5a02b4291842a8eb3293409a884b09ee1a7c03f85e1105246ac21f893c8a6713dc34f807f0bc220a48d581570a5a24ec80e85331316214c21f897a8a671a7c2f088290f4a0ae4056820f0a82238c18d85c3064a04fc2f791d9065f148c36f407f89ee1a7c03d807500d601e403b86f70eb21f2425a849b00fe25ec6bf897480ff0ae427b820f11c642848428fef21fa0cbc196807f22ce100c2068532915f17bc36548a18bde0c9436d484b949a228442588ae90fb13ec42e484b914204d4526901d116e01dc42588bb10fa04fc834811b116523fe051819a9177065425a88ba91ef472c8b148af90960ae4011801500f201dc457810f01fa0b143b7877b1e4e22ca479c4f31281237603a801500f200940ec8262919b157c44dc7ab0ee9226618e807500f20aa48f74897856603dc162488f85660b12442c40f25f9220e3bf92d890cb223c80e80f710c921fe117822b1ff921ce444813f128121ae8e592c690c33f9c11690b8826b04d4183485d80f601dc28e84e890b302ac03d86a1069a0282429d18b1139213e42e84b512bd1bde03d80790bbe17844a44135949a02ac01281f310c20c7c1b08195109e01ec18f8361014206541b5866500ea01dc09a8505203a1b040c180f30bb60acc162877912821a7435684ef128904d603a8023002a01e40128077021e060c35d826103a604d442988f3095223fa09ac2b310e61ddc42c86f710d6257c45d80fd038e04d4098901890e7458c161887301fa071c4254873838e22ba42cc87310b203f449d487390b21dbc3bd807900ee3c9c254895a909f233442788dd056a21cc162877910fe12a446a487f8d3e01ec05086650a0a407436088db0bb647d2439c07500ee03cc07e81830a0a2352430c0ab004a07cc5268971110621fc43080f7109d218680e80f710a6219409f8861110a0054012807720ce3ccc0f481ff10e641942cf81d8910b02b40138077110a225c240848306c2427484d852b0786161c7a8489785a207fc28a488580ee3d2c16883611ea521fe0118015021202ac01281f310fe211c449811b112e140425088851d4a169c44c81d91136072c0f4906e912f224c24e88969107008c00a8109149a01e403b88f710fe220c42382b9058a1dbc3bd88931e4f0ae479348f792e240740118015021202ac01281f3149a405c47b904110a5407603d807709fa47ca47bd0170046005408480ab004a07cc526901d11ee046c80d8f1b04020dac80f501da02e25c4011801502123abc813501792e2008c00a8109119a0ad416287770e86405c2798eaf11b5405e757815d027e236a4b8c88f12e2213c46a849711b1223e44780f702022172447c84701fa223a4b8c971004600540848a4d00f201dc42e88f305720b143b7877b12b63c9e33f811b202e0b624b8c0ab004a07cc526897111060ae416287770dee211c0118015021201e403b8361026a04c481149718046005408480ab004a07cc526897110a60acc16287770dee0dac1b081350262406c100901e826b04d479382d11e3d25c60118015021202ac01281f3149a25c480e5027949a02ac01281f3203b40748205023a02e408a80ec2b900f201dc162876f235e405c08d82d112d604fc8135017a03a0c4480b51af85721dec94e8317027e25ac825c67f235d410615c807710ca0b1409f876f202e409c94e82d1062d25c60118015021202ac01281f3149a01ec03b91f709d225c428e834d23fe21ec19890411e4e08041b5904aa3ff125c4c1833123f3408c0988f2692e325c424884a910c125c6435849712e147de05184fb033547d627786ac8f971de43e551f388aa13aa526c023024d15fe2bf866286371a7c526831aa3e30c7403a801500f200948c38e2704c547be2f58260a3db1cf43d5855ca3b3264c19888daa3a3005401281d8a38f0b6437c86909293253c6bf8948a31704fc4c54dbb80f601e46dd48e38d3e462a3bec7490ef91be637c882291bf01ec03c85df0bc2237c47151bd856a45d23a8c03100d21d443f048df9afe237a8cec7d910794666300862ea32f0a140db81f4a32309fc8b94239a3961d1c11c82c88df71a642ef85f10df5462e2ef820f10524a7418a41bd837a06fc331517b80e209a496c5173835e07d28b8c813064248aa8b7c0cb06d60aba8b4c577076d459e06c8efaa2b702fc06090c0a2ab19d43655053a0ae0f54829514d884e0f028a5c27d048245160d8821ea2770a041b18344a223474440c47e98fd21a42855c5410ac541b60988faea0d70fdc2ec501386021a52805c0cd018a3f12785c03101053c26025810e8287061406c8142931301044c44f0580f20a1c05a472187ae11ac39080689e07034c06c8fb08e431c840814f018bd6023a77fc0ed23c13bee02a93069df3013c2b781d89deb013c0174ef18aa23bbe34586629dcb039c0934ecd883e3b32771c28706893b868d1879a9dbf)) (q (ReplayFast.packedGroup 6 0x1b9c16a4f1b835a0f1402f805b1e563c6c24583c91e52017478f805f1e560084009862107463cc4709c59d1c2541861b386c0949b29343168f2d80be3cb41e883d920c13cb602f8f2d1e5529369168a4c9c2715dc4bb4dc787a20f648904a4d878a017c5268e13244a18b41e88ef307aa3b9a526d2051b8d06b652683d1035948a600e80130642042289ac5e1039a0b246e7c89b0ac906b60d68a4d00be007c6e7902307ae0f6489991bb03fe434a6e7c96d035a293429b8dce9def0a4c10090409b9f00041e2805f1dee0f5c1ec9135226e373c90fd22d15c929360d683c500be293490f9229246a3e9c1e992311f4148d6526921f078a0f341e492311f45444688892b0a463373c8a7d14f245b00740098177021148a60d6896d0a6e2932912c05f1b8a0f246e0521f816249827d2d291111d384e01080130cd2199c1d24a4d878a017c7ca8fa907923e945268dcf8042004c23983a0949b017c7d483cd1f5a384c02e8f790c8e373c052885f096e25f4526819902ee2b92219c7cf0865486e9aa80daa41300740098669021d481605880211bfe05028fbc5cd044d440e01080130741265631a82c492db440c7a98995093e25b284dc1ff2135408e02f805d204643da84dc3d921a506b61e2805f00ba008400981ad20863cac8fb906121360e8c2b781ff206947de0d6805f1e560174821862d040241320d6c3d103593cbe00e91e0835b3cbc1e291f710cd06ae0d681ab0de147fe241885ea3ef14dc796c3cd1e5947d63d6926d22fa49c4002811ea20714b488151f3803a004c360831f021147be3ba8783040d47662a085dd0abd475629f855ca37715bc71951afa3960b228c5c3cb223d459e2b78982a29f008400983a31d7b199c75e51198cda1b22881cf53096212644be50fd80ba017c7ba827904ee3eac36b8f9aa1f7472c16150e383964b1a870c1cd0bc2159285cc021002615ac1d150b78bc60fe2859d0871f2142a63b99162a13b00dc03483930ebe1bfa84dc05f21360f3c1ea905ca137017c79583c71e51421e1e783d5223942161e79122a0d30764833c5ed0d812f661598bd8a0cb120c8374e2186e23882823c1cb1239410602f805d1eea409e858820321c1408e02f805d079a0f647ba501780ba3ddc859820321c53ff644d82c29fcf3c740978f349fb70804099902c9f3f3cec0978f229ea716bc4334f4780ba016c7a38f370266406a7a3c05d026204bc78f4f2780ba016c7ab813120dd219e4338f2712da12cc4944f27893a1284495486790ce215424c885e90e31d7c1c8484d90e22132709c05f00b636ee7a384831f51293617f88d706c22932554c1eb24160482526c05b1e8e0b447cf49b18f3e2102438c1e910e1268e36085050741222e12082ae9087222c42148bd838e072c45e499989fe1b024c9c05d1ede437c10190ae931708040ff90b6930f080488149838026007c0ec49718162029422240038e061eb41e783b3000601a24b2d1bb06a925861b883c90765257e087810912b7141423a494f80360084013802d228211e24a4c427077925162c7917291ff02a40d048f386f60fda477c6890db5137e26f91e08f770fb42fc877f0f75238e265814891bf061406c812091b701540c692d891b30e2433148d584e207aa469c0eb024d1d8610a87610f2a17e2441c8830bf123261ce804b0ae1230e21185c907120fe245fc7a50edd216e42d89b101fa2aa242dc0f7020228c2421c8430202216a445c0f701fa222a45dd03509064062032c05b00c922de02e81f5004a02d2459c81b0a26157244ec4d10fa71f4c0af48938c3a3d4243dc60710ef1a1c36c487388ee11f422b83a290cb15042ae485d8d120cfc36e48598c6a1a42429c4550a6e139c7098eae9097152410d85d28537005c14d48478092024a3e4d0dd21d616f48784231913201fe477813511a608c403f87c90d2a216446185b3015a02ac3418681117e186c1a688c90be20cc488d47c9826a065452687c91126217444e820f00f2211c08d90848f9304d405680770f92130409f86950d02216429590a91096083c4bd85111345212e03c807721411f2609a884b0f92083c429885d8d2a216603d80790ca235ea429c98b12f640744b0849710ed212e1988853109613ec42e898312ca125c43d4853a03a212e8b291d88f9302ac03c90fb22ca0d3203fc07f12ad1c963438724846301fc1188956863708cc7f74231927a04d447f831b0a0e14cc8b282308a6701ec03b84ff09d10c6e09a88d322ca0c6a21fc0750046005403b901d09fe14ca18dc135149a02b4055834d0a5201e403b90a922320cc4188887b0236421a118c231130e14344c942318a1214444cc407f91a6293409a884b00fe10fc18d888904621bdc80e88f30d3e1ab43bc886522c508c6055807500f2009403b84f3027e0ae434f90a11fb641a411886ad0f1a0c5c16881f321311d6640d86908637212c03f8135087e22243ac893b041e177c15c80750046005403c84f906363fbc0ac810b208d1d6649d894f109601fc21f87c9111213e42f182b90ce61a7c03d807900ee175c32e853d09d61d62427c5e31b751f26425807f087e251427d87c90572083c2ef84ed10e60c6a3e4c84b00fe251427d84ed0d760ae4339869f129e01ec03c85d70a7a1d6637b893b229e112c4a04533821e060a21fc1951289) (q (ReplayFast.packedGroup 6 0x3c5e1c4837b1e2d4b262b885ab07414b1600088d0a5874b0c54b84f719d14b0e27a84f915394b0644d82c6a57f0a4c12e52bd892a33da95dc1fd06a54ae62ee8d1ca56f19bc348524d882e4932959c1cb1db54ab620b83f88c731ddc3bc87c50d5a18e423752ab8d121b72951c381083e0fe2950c69b0a82177494fd1770abd4a66147862ea52f397c74a528fa396458c16282b316bd4a36121862ea51701ec8a0847508ee0dec082802ea5134a2466584b714a14a2625884b514214a160158c38a50714346a75281863a263a93dc0e1021124de0008936926b000449a527780022442499c001126549d6014802b044e02cc61c527381e60b12934c2b3058d49960109264a4cf0c2c7305265816230e2931c3ef0c5d1d6634d85450cde4bcc3ac51b1a36231f28dec69f2379498619492b1235231f28d6d1ad1c754916211828924894976343859aa48b089c0168c38a367491441e4cb9892a12ac65c4e9da3661b2a3b8c6990ee11ff63368e9d0ff926563a387391036468c4ca86909d673acc2375053a0a63c9292dd1a3059149663b782c29373040407e89b89c2b12a470a5257a35e206a92ac01b03b1494632286c0a49b108c317524b854e0992924ce4923624b1a923c59b0b4e460282dc779058941660e88570a0a3414482d86c720b1491640e92b08ee31d1c3b852418652145291bc4a5094e337a91ac66d229148166978499194d47ce0db8285044d1d4e0f48752a2e31a0436e5169894a129c2488cba9c2b12942488a0c913b219c8f9487f89e622723ddc40f0f7521860278e14861f061c18740038182000a3f6c87f10c116560c687ec867709cc19d4085884e1652030c0c100c100ee01d808491c7062447148538a02214a780c0c91e0142ae2099168a09b02f40414eab85024bda748c44d1d55394e2778e909b6702f46d9467984e619e23f9c40b0fe51fc613a87f08eab00c43aa41b983724812726c4032099212e2f3884a9c9717748554e4181ce4b3a71fc0c922e1095606482549bf303146fc47e181721f8271ec06f0d461a940398e4d231a392c0388e4114d238fc9a48e530cae193c71e486780be17d435280b10d42219c29586469d2f179474b4f458b063d12918c2870e2d060602281808e37172c38d4715850a1c52916d29507f211541bd847aa17f10a47c3c28901693d967c38f65040242fa7c3c1fd03fe3e1a71ec5770b36252a4a3c1cd047d22a60d781f28ec717a44a385eb0bb601b403888a90bc607344a6823f0ec638f2912c33f11dd487e0e485e11db5483e13f81f8a40f00a400b81d890570314415520585be07da8ffc1af03ed474e33082f891ab06a446a51cf809604428b3c4f109f22a6a4d4c9ad135212ac4db514f8a0211da26fc0ef09bd440e2b781b103ad29ae0338a6aa1fb1154273509b89e6474a82ac553005d41361b983eaa083161c4a4502781de138c8f0490fa04e08044874dfb869237ec1a25023884213842934f7f8bd60aba7aac0cb0332068415783a98a060ea27a2c6510c92195c32e91d71e8709fc0fa4e8987a600f405e840506e23a244b087a924da1d7c3e18391095210ba744c3d3007a02f424b849d07223a242174f4180de03640c292189e5f125c24e84a31a7d22ce337853f11661a42045c53f0d22206c28992f30d4e1572000c00101160f4402d805d1e6e0f341e48f451e8218b479d91671e5b07f479a4f1b89c2054a78bc1d30ae121ce2fd835f10e50006000808b025e47fa70bc6530cc20bf2526c20d0d8125b60c6848b023d022e70b808b149a0f140108013074615bc4b64e179c2e022a77bc1951085385e526805f1c3a017c02e83d7040243ca526c62d078a017c0108013204629341d1856f213529361ec83d7226525c6194911092db3bdc02f9041121f07fc85e424b8026243a045c0010116092a439c6c30695092e02f805b1e8604bc42f408b8002017c02d8f431f2203cc1e28021002625b44b88fa7025e120424983d31f523e844398a4d1f36022c7aa8f2f1d5e0e82045c05f00b63d0c069805d1eea385c39492071e3649f413b80a500263cb478b882d0116092c7b182291efe069433c4f2d807205640814f1b80be016c7a180d302ae05ec08180391e2d293678d836700be016c7a180d3015e01445268f5500de0d141a482cb21fa1b5c7d58f2b081205ec92180bd1e2d3cae0528198949b00745264f1b80be016c7a1801d030a3d54526c169029921ce526805f1b8a17d407980130d82440c2b58872949b00840098501074125c64b6805f00b63d0c29b84811f51219e28380b100b6008400e86a50aea37fc8f1848b0fbe259a042c23301091b9e3bc82c8835b3c9482a83cf20ad05e60bc8f9107ae44720bcc3d107923e3a000c001078a008400981790a0614041d0801d0026044402f81ad1e560f5c82e41ad87a20f24794417992e2000479681ad014a05e40cd41ad803a004c2818501021500060d680010a0e0f1429d8866800300041e886e680031b9c000805f00ba29348218e8d243d293652686e700020f1402f8f1b209a453c70e4f1b84021b9a709d1cf0d211b9e0d683c500be1b9c7c8847f07923e3c02e8f6f00be3e4401080130c420e8c7098f9692e30f144b846e7835a3c6c52686e69e63483c05046e78a0e48b4058805b00420074310920915ca37fc8f1924d0142) (ReplayFast.packedGroup 6 0x35f2502d3d5140935f62d486a30bce199c1908dfd1af945562829141005e041423b4d8d894a2fca6bec3210cce179c35186c11a83140c8b44c81a7fa4fec6a04c698d9e45546be850b1b192f165e28ba49897312c6288c6b094a3202625cc690956129c62553fd99c6352c2528d92a7f712ac2538cd2a7670ca418a5397864e27ca524d3b31492144451e4e159c2a4e5a527ca4f0a12291a7c0d0df13163e029fcc2bf06f92f56026810e96db2f541988b6c96cb0cac1948b649c030ca418a8e010d9d4fde281898ea7eb038c0728662a7e70af417a53f1926e000493b93ed11d14fbe27f84e4a7db4b1c19491b0a7d7263c27f83f6a7d31dcc96353e78c4609729f2c5e70642199c35186230d8205f413053e383520c3a9f0c05b06920bca9efc6711a014f7618593769a471a449588d22a3670ca43f54bd9864e2f6288cc5e706421a8c657c5030d81319e8d99118988f0c8404382a704c1270e5978b030942270a4fcc9f927ba12b42498a4693f334d451c84a1195d27d64fc89f5095a124c4fd49f998ce311c25089f8940b281463553d5a7aa12549ea84af13f528b65168495095e28ea4fac9f5092e31229eeccbd092e285a010c0130042017c1d383e4a7b7116c1fc4a35946a12542578a42a7ab319c25189f8945b28b42518d2aa7a74f5463bd3d3095a125c65d4a0598ee125c5024ce199c2127c6b653d9895612dc51549c1a7b22c0425b89c0a7b3127c25189ba96432c849ebc495095e2702590cb21094626fa51acd31094628d265cccb9095612545804cb99642127c57f4cab997232ac24f8d30a7ab34cc51b84a119594f4e50a8493148927265958b37092e27226e7cdcf05854d0e0e69342914f0004453461f8a76187c36c53d18a76147c73a50c7a16a43342de90c68b8315042e053cf88464d5a9e6c4f119dd4f2e2788b90a7930e3c64f53c78a3e1b7a9e2c38f192939ee73d86d8a627112c98953c38a0a11da9e0ca510946356299fc49b267d4efe27a8ceaa67f12d451f52df8ef2208c96f52e78bba4b9a82ad33f0abd15462a890549ffb128c52c4e4b9ffa392a9dec0671eb91d963b28798a77717842ee8b50a773497c21747cb8f9611ba28bc2110eda145a9dbd1712756148a9abc07b26ad4ed6159867f0fb14ece285850d1475496e2a085c2847f073492d823ea5d3072c97451778d3645da6bac69d0d3635d29d8c4ef27354ebe77082c4a75b07a42bd53ab9ea210a48b853a98842148a9d3c8cd05854b8e9718b0e9cd3141c7349170a74b2bbc9718b6aa7471a048094d1ba596346a578c1c915e14e861c283c2a72f4e5c651849d14154e669cc8cb3092e283a9cfc4b319590cbe0598289065d4e7634386daa7374bc4356535188424a523fed3510ff94e6624984ad14794e5e24c84b314554e5634e869b1a11209641293938092060a9b8d37109d54e46014802d08bd4e3e21083f8a71b20843db857aa62306c41105303a6064c429c5c67313414e265cb85df159d4e1e67785df161d20964128182a70b006401683a09ddf199c2a38eeea707344c2ef8b1490b3216416149278002249a9bfd2ed095212b46684d419a8212c46574bc5978a12945c4537b856619cc16b4c69a6f631a29bec29906a54dee2588c46973f2e7c2558b80a5db295c50a84a5146d21560008854a2d34bb48b49369146e3cbc69952eda6fa4bb49bd537d9a5a34fc24f8ca4a6f733442498d5ca6f319b4339866f17954dde96782f2a6eb4a549b9c42108464baa9b8c4210a514dbe4e4849d166d4db62148522a6d312d424d84b114194d9e05181a0a6cb4d9425184b719654d96507849f14794d8634e869b1b012ee634e869b1771088613e8220a6bf19c43398baaa6bb02cc291535b86f60fe274cc49b096232f2268ce9909a14d6669285df163949ce223864124e54d562f4898ea6a7071c1615351a5621dc440c91430987130c9845273a4e611ea9a7c1c12525496e92d8766a69b071c96d53478f320d5a99dd33b02c54d1611982c8a6874ac49a0d149103618fc87d533f8c6a3ff299ec49b19f94cee3a0874523461ab431d82c4a673226c76d5337839a2cea941c50b25054cd62778d04a667073458f533186561caa997cd0b09de34526b9c68b0aa6198a55dcabb1ae613cc55f4abb89de13dc55d532d903a4ada6abc66d0ce2355a994c4fd08aa11d4757932786f64c9602683a28ffb1ff496a532181e6223a5a3c1c7168d4c7e3368d238cde348a598cb05093e2cc2980c5dd26014c7646682c8a6372a8c27b8d14a63313f422a804f009611ea78bc5e91e2d4c469888ce69caf17a494a83fd082e108c72b8f16a62f17ac72b46f58dea1a4298ac29324991fa62ee87e910c94c4e2268d32a62313bc674530f8f56487a6aac4491aa94c362788d04a2ef45dc432530b83e6166a89fc779227d1f463e8879aa61317c433a86c8a60f14446ac5305a49a4a52981c4f109ea340a980c5df15e94bfe40d80f7235d4bee28686c8a5f314fc3379148a5eb0acc33e86f0a5e31e7c3c252ed892a12ac65952eb8d021b62974c2b325cf4b9c3ba82c2a5cf15043d5855ea5cb19f44d052358a8248d2971c1cd25b70acc16148d9870e236296bc1cd0d321b9e37386aca59717749654f17805a006c78b52d58a8a17c42e052cd8ef20b1a68dcd1b0bc22c6a965c5df162d)))) (q (q (ReplayFast.packedGroup 6 0x4468941312652d1e1308227014e02cc144897093e717a413182650ae20a8c2a68549044d1fb613182650546089a244c59d09111b2e1948e9d258d122633385e9054a1b2c4f98c3f0fda2d1c9ac9241091127ce9e987ed854a1fb45aa86670bd21b2c61f8b4719c205dc4f9914f056a111c3ac8cdd093e35a24f9cbf5096e27ca5a3cb4724d52d563f689f896a318149e7862e968f05dc75747ed854a1fb4a018b46847b083c11e4b4795be2cfe9588af9865239da3f6caef038e500237dc5370c5d1b2e3658d291d32363c5a386cf8cde4a42365cd4115f21b2c76791688d972be41528d41022a1b3c9b28c630d9630c43f690f918d648dc37d8c128d9f45a457c82a50a9235042f4936518c61154367936f16892be61528af916aa17a42a48b510ae12be61528b5528462d441058af91d2e17bc9b28b3e96ab4d949204489991e2d546218d9b0532071c24493e4a833083c9f288bf917e170a920d2410d95026e16a809b0a5d49ae2f4854928462d4403c857124d62be4a188e971316181400f8e74a8074ac49788822a483318c6029237865238060e3940298831a7c34d8c4098671a7c3ff4b47968e30ca616c69d0d3e30b2634c5ff0ba51fb63f68c049863506461847ed865211543f6923709d6141c09b8c690f321e5c3a49143062e18d48db47ed8ade4d6c059852706921fb4a134c6986524df259fcc63167e30141948c6913624df259fcb3f1c011b3e60281c706524fb492092c7041604dc3b785d309ce450c2f785070d9d509e602832926fa1e643a48c7ca5771b1c8614d91a3964f925a8d423229650125a7c20b18f92be62f4926b181920f63518ebc8fab4f540d046cb95d62be45a78b51065219d42a285f10d9620ec41e884123961f543cf92c7257615ea618cc3127fa364287cccf109ea345285ac5e9284d0c6e87c831b216923a64748d16a85701eca154ac986560ca4564521b85aa028490d85b6968f2d1c963543b86162442a1cc4f518a950de05180ab055d50d613e8222a8673c5c1fc45278166149a9e7c27d0506174a9c0c019269309f410f4d418a0a3502970c20f06293ffe8808fff0466430a468c93724ee24d400087eb0656234295ac6231d2d49ae2a485e90ae2188c74b85d306f609f41fb852781520aba152c195063e0d3c08a85e90cce45a428286c10d461a9415282290552507c9108261039e02845348227269249d41f3918d249a49ac133830d23c20b5409e87090a4e104c71e92b5012e1bba152c6670bd20c7c28286c10d4a1a8c0ab81910a5e50cc15282d5013602849268f171871026e901809b045a036a152c06d0d4a1a8c152914b242e028409e83e7279e4d5c9c092e10e12100421085f700b2025c05e856f1c0a16fc943904d807a4132a19c6a50d4616dca1480a106c6486c16a542183620892a02d405284250c62f48603249a3a5aa17c5e90a92188c2e9542d841e492271bc0291c6d50ae1bd802e981b0dec92683f697cb2f945f584ab18192f962538be4a8530ff42a5837b0ae1509e00c802d25915096069811ea84715242f485d30bae180ca10cf1707ed507e1548264a83b0d84106541b850e089aa0cc1c71689486e35192012435505e2de8214822b04540be94169efb0ad47be5417863e17a433386c10d461a941068e5706c20282a0acdff014150461c383f6a7ff4b3c17c417fa28211d208ac667022a50442f4817f0a0a11d432c86c082ff5044282811502fe11f25cfcb9f09624ffa3b9c7730585504e2f88930a82345a408a85e90cce50442b8865702f632ba264c74925e6132418b5411a2d217a4333882d187d503e14581f4a81b18bca05c28f0c35502621283bc9b37366c5aa4bcf98860c9c5e7540786520d52a01d40326f950162a485e91d2e175c0d8939e9aab0fd474b4cab9956177c3b8414b89fe11740a58d5526274e3c2754d5589fe4fbc27383f9029645e269dd3131aaa34ea9f4c32927d1500e4358798a8034ac440d91cb258e2f4a9ffcb7b1702129c5c441158b3a04529fec20f27d92dde3458eb70cc52d965b28b76a7f70ca45ab53e7806601a23ddc5bd0f754ef60e393bca6d3071c924498b8bd208949cf8e96922324447ae898b215d4d969b49364a46f11549f74d8d838e081237dc4a5246e1bec66d4c6b98960ca46358d8d18612f962588be4a7cb071c9634c6b98d60ca460953e185f203ac33153d5814e0d226cdcd9b041e310a37ac3290de94e7e2eb8605043d4dfe58284a715fd3ade15d8eb6a5db017405793e09f03029c054861a822b04547c04b3f968a142c59f4e0198ce38027c0c0c51c15380657c8aeb056a3802488c9111f0104562b781149d874f942e94eb7857a00ba69fc41b08892f8614681f4822b0c842f48667022a2f8475b837b0a0a3b0c1fe4c3f995e30ee185820c97c330ec28283210bd2199c1858a4c96ef2f841988b769877045402483210bd2199c1d0802d02fa30fc12e8c3b044e32bc14380a0987f05043604c3b810e06824d1d37f25da4e7c69f4971888a18ba495cc3f0be230ea474c4f519e504560248115064217a433386a30a923a5c2e9884b195e3adc10e850511d202c49454911840607f47b748e9810e01d405a8937000224d4494892b122223a42868970822b0c842f48d7d27ce17a43338289022a089c211802d1d1e02844d14d7d8b56) (q (ReplayFast.packedGroup 6 0x1a7c47e46f58dea24ea3fcc22f045a40b23b3c2b5139504ee2ef823d0ff21d9a09cc13902764862789c8e1258d3c3e78994b31e1e08ac78a54b3845a08bc7ad54b189f613aa6bdc07b00f235eaa57c027002a0e8a7acc32b1f193c4e7898f5904663dea8f7d1ef058d495e0e5925725614a3635e8601251a4d1aa56c02d00560afaa55c5eb131d52a6282831f2349528e2ee92e8a0b721943f487ef0c6a416aa3bc6ab1ef94a4635086c0a3fb01e403d8d7ea0b317b41ce9058a1f7098c063922a856f0adc07a82c49e8b465c7a285d29483199c5204dbda1f618fc2b04db189c2148a6d2c0c1017e3afa6cec1cb1a892abe339929125b5293e0e581c71681290612881d48e1f18fc161429f8f4e1f3207dc6670cd2072c69e408b811603ec25784b5026619943348db90616293c0ca8d2c81f704cc52080fd01f60a7c24443e987d2076214fc34f0cd219943338d45039636e46d4836106d636f414f816723fa3694a3b8db0853f36d413686670cd219946a281cb1b52075411481571b3a02ec040829f0e1d12263328488948303f45574489861636e2045c665148a19a451594a308d6118c24485a501162902a51c667147d07760ee8222a92317c453342c18bc25242045c53f0cde1a44045881b0582144c2b04a4f8cd2293ca5184af01ee2a9aa53c3d707b23baa8b0d161044552960608e78a93b009ca4e51778bba45daa51c6650cd234cc0808ab6a94319cc6254aaf8cca19a451b80f7155d527e07e8aaea847508c6c4549d8cce19a400a83a6a93712bc51f4a4f8cd226bc0808a2a8fdb1adc32580ad0fda148a524ca49149e2962a4cc5e70a9e174aa4bc1cb23994eb633e93aca57f0c9c89e835304164afaa4ac4f922e937f633483211bf9524e1c384dd18714f8617c93e1259d52460e6905485d3198c2cd91d705d1523e7b383d121a5266e00c899a85d30a2c17481f29efb072c82a4a4d8852293237cc3310ce63df437c92b0a91b10a42108e24a917199c40685ed1c15486e35986af04ba486aa44c1af1c654d0e33685e12685521e33486a509fa1b02a42d2eb02a23d42a41c6bb0d7e0982a40c66d0fd151fe0268474a8fb0cc415c831498d3153c634547b81c203942734c898a0a11ea5eec5ff1c492dce6448bdd06622dcaa3cc289044d51de1888c12a8eb19f40f49240a8e710641e05471819a14eaa37c4f90e8d51b601a8068a8d707e40fa82e723ad51a60188080823f036408f5467a7ea0422a32c0d90289518e0de821ea8c31084479545f836e0eeaa2ec1bd0e31516e1d1802b0211484e9098146a8b3120c25c470187ba1c02a2bc03100d1515620b935aa7f3005c9fc545385720c5a7ecc07100de3f629fcc02b07454b06016802b27f1438696090e0a8a31e04388544f8642179c9fb544d836e0a140f9544b883e0e041e154499e8a46442b8544786f64e3a9b7c5e526dd511620a85fca84f015402b82da890b17ac2424b7585b6509c02a8b74a88713ec28e84e6a6830a340fc5055a68218cc82a5341a6821a42a20d2c715bd50fe2018430a87b140421e853a8d9319bc2f886c8a863197427384eb07124e3aa13c2d705b6062c08f519da33a46da7a9c6a51ea52c8621083f693932c844e45423985e0cc45df5413a49a180c2e8483f8f6e20faa01d1d703ed25e62c78978a7e30634240942492c310444b0422388160ddc1d941bf8446087c0df85d0a75f039c78d472180661c821aec35d0d8126360c6898ca6df15242e953478c02174a87ec4fd21f949ce0f4857c9ea713fc4c7486d8b5a21b24bec5af24ed21e64a18f5310f249cc4be4879a68e3d4c43c8942a68f126c4a149b19362501a43cc49d10f14d16193926aa53304044475273896a217a935c2b5062d496e282919aa4971a7c15a86f0a48b472c34f82b50de21d1c2769272a4873dbc2bb8f90a4830ae419382d6a47f165c5f04003880a000a19dc187067531a62f18c688b8317742e051f58bba496a8d2c6a11d79426e2e6924490cb1774432403b817600ea616c6991859310634c8c409d9f13f476741298d3a04a2442c07311093f6e02a92429d8701548fa4e9d83fe3f6a73cc3d5006e01a2153c2a704731a9c11b8239268d0a9e3a387390f32468c9a2835685430a9c15080b4821701348ca810a9b371a0436c828f22e135f607b91628c331a1c30c86da9a8304048b14ce1819a48fa647d09b190346948b14c6b832e27ca625ce770d212f963068e78978b0a0494c4b9f8c1e1b7a5a3c51f1bd1293614192f693e70d0405a49cba75e501a4a0c087249520f62e987150b351fb603b807b09d51bd62788940891312bc2558a0c854b0ca44e5417f973e2f1208ac59d09120c8415285e90cce0c2c08a820d195d045608a82a509120c8437a883d061627cc0e781d10a0a4d9c3f692ed02fd1fb608a8489064220f44f981c1054a17a452687ed27e215241058ec2949b122408a8321107a27cc0e782a50dea4d9c0e889a38a0a05fa468c3fd014120f624483210dea045428283970bd2199c2b782650d8220f435283fd02811fb646889368deb0a941858489064217a43338a4d054a122419081150bd2140c3f681cf1afa2d1c1498c4b1902268c5f2866d0de930fe403862e8fdb0c842f487ec979f2f3c6474c31a1ca07fc7c64b55a52a02823f6cd7d0fda24ce2a690b491a3) (ReplayFast.packedGroup 6 0xb8c7de47e1831a0624764451780a6017c298840722f637646ea92710f9e4aa43df8e791dda41b403d8381083e457c26083c30a2e4a942c0801708ba2dda28bc0530a6245ec28b8481259e3eba3e0c4091f863bb42de83730fc106de01683c3289652dc1df8401084a3f0c7e48fc70f823ed40db8fb70b7a0f7c7868fbf0a620dcc3f087f48f8310947e3840107be3c347df853106e61fd43e081ff1cde3ecc1f681b11ddf16f47db4c2387c2308a0adc4090826103c7e28fc11f8601ec0ad4ea99f7a062c7d781871d513bb68bd8fc3080610ba6fbc8611f711fc617292a4876f0edc0c78fbd1bee0a046ec8dd51ea90ede1e7917b0826016413a807104221c748be87b11dde0edc2bb8fb5241e0b2c7768faf091648444c643b780e209d42098eef00b245ec96c874b0e3a1ec41e783b71f5e3bb43f88fb49ddf01648bd871d0f620f3c6ec8573076e3ebc96792a5057a03ac76b8eef240e3eca937c3c724dd499e3a588d4a47f39e47df4bcd86f22f328bdc0c11e1942d61e38da2a04702fc7844fd1837a089a7e5c0bf1e193ce661e8fbc9e43163c0fa4f098c5a3ee21dbc48b076d3c1e3168fc49e0700247db83b90ae6465a77ec2cb03e53bd626e906b29253bce0658fb89ddb09fc8c881f91dae3eca554c40306e60fb23cac5730f2a3f141428fb704fe3ee41468fc900aa099c8bd877f0bf602cc36186c71f8e14dc2944795850a3edc038827f1f720a347e4805504ce02cc06184090e3a38143ca92230bf217ec2de86c30d8e3f0c7e3852b098213847d88f0300170c440a4400783160154168800524e24a9c93f800b03d5001600280071551237e133827f05023ed47de81a905a207ac90588de9dd73f0ca258fc084e701c413992709dd3402c202840308123f047e18fc90b0e512a76bc1ff1f760b947da4ed186fa3bd2765c6231f913b267d78ea99c823ec2751c26704d209ac1378fb71f6a517c7e44e9f84063c326fbc35f1f7537260938fae88631f0c2184b7386d63eea287c3cf1e1910d64308fb5035e030c3da87bf100649b43bf841300b20f3c21a850f0ae6465c8b98fb7051645ec7de818b1f5e07dc3f1c2e51f75143e1e784130fc64d8c1db8b731f86143c1768fc68ec309d43b04bcf84fa0abc1208bcf1f6a3ecc0ff8f0c9a7b1084a494c3d85c23eea5e7d1970b460c2c7dd486184023c32176c40505da200c93683b506de0dc44308fbe85db09bc06184050bf217ec2d986c3179e0ed493687c3086a14b49c7902300563ec40c381851f7a3ebc1768126979f0dbc9c74861a8c2138426e8fb110c2061c0c28fb31f7a3ebc5e781fd1f692f3e17692a496e7002413780c3080a01643714b65882615dc1da87af0e961fc66e687f08b0b3a7c935457f8b0a15fa576c3df20812b669be8ee126a505ae05a8be502d637a2565c5e1163d2b2625784b51a79281e5b98c3d064e2f2a4eecb7306560ca45b049bf937e2b2c56d833115f526fe5648ad9064e2bb24d2c2a5272e281a152c2a513b91eee5b28bce8eaf3c840978f388d9b1b34117822b1fa11b367e5822d20e50ec64dc8a3885470a8c07b80fd14dd0a8e4df81011349094601681bb216a0e9a040c2a901021222045c427011503ee33383b0811748fc2cb802d0785020633282a90616020403a825101f619a415182a90d9a37249678e2d01161d5c316852d025a00d47688d9d25ee101402f8eca8eaf14b40968035080210ec6ce8ed08d9b05d46f7408185523a8c3ab808105560aa411486cd0ea902063dd80c10eae17ac35c8251006a199415582a904520c2c75186cd01021c2c93681ff1d02188ca5a858f1dae15cc2d28ecb081252e425183b68f771994154830b29751d5e12886670cca19a41e2862d0b620f640ff8e930b1e0e9677983cb2965094633386650bd609443dd83a5085a37dc1e283d50c461d5c2d84df784a20aa47648ea2874b37dc3dd824104a2199c33285eb078a16c431686230ae631a43ab8ea91e0e0f2c13a83a51de537de1288ec90c5a37da764c2a901f61eec76482290ea302e43a84ec98cd23c240998dc89d4719941858dea9d170dcc6c34def808a04426c3d43f0b7a1f863e08e6f07d91d5e1e28649045209046f885d31dd63a8c77683cf04ea3b9c3f0858f25461c1c7458ee90eae06a4a0b482f809e0e9a3ddc2a90e21094615482510e23199493343a5a5463bf41b987ba81f71994154830b01f6361c00b82ab074a02e44178dea874b007401183ef01f6361c33392071cc200d415582a9045200ac00b84010cce19a40868def0342055c6f5852d0876020476887110f1e10d41e283d5074a3b22a5dc62d1da152e633386650396335a6e4c6650616383207dcd8705560aa431680d10056005c07d4d9d8182372207dc6670cca19a418581991da238340ab80c102661c841d38ec8811703ec0454d878552122207dc6670cca367407d84950396361a6cec6670cca19a4248849b1b3952de21383c29b7319941818db8a4bf497c21854b5a32e464413154b3873e3baa6f8c6670cd20e7a3f0c7e11be151b6060946d1cf239aa761cefb1d86484600683b2955714e440349cd936603f455544db89b64842152c2a513994fee076814c98db0cac9fd4ba7974e30541938c6ca92b1364a304f1581be043a752c1012929272e28192909277140475248fd8d3a))) (q (ReplayFast.packedGroup 6 0x9dc7dd41a581ce3ed46fb800b1f5e039c7da80f11f760b447de811d1f82104c0c2826b00de015496c877f001e15dc43940f1823a0b4c7e0400f823a3f0420980e71f6a15dc00581371f5e0614037805504d603446eb82cb057a03c4223812925b21c747ed92a70e961ec4247886103d6003c0d281ab076a1d340338208825304747e0800b1f5e034400e8023016e45ec05a8fc50836105c7e385951f85039e014812901ce3f2c7a18fb881cf04a4167802901ce0cda167c11d1f8200740118413080a3f247e2828d19c104a60148129051630f40f94129825215cc7de85830b120b3c08e8fc11f920b4e20982d2866f04747e082d380163ebc037818501a209ac24192a6859f04747e08fc90826002c7d7818500de015413580d1005600a416582cd1f723f2c0f9944d1c0a4b640598fb724461dfc1888149098241ac61c8fc30b7a238c2fe8e071f8d054620c8fc4823b002c7d7811d02a23ed47dd82d11f7a3c34165821110c23ee413bc35f06890846140815b84023ee20a8c58f02a1033e0058faf003a008c06741518056056c1e140cf82a2033c7de936b05a23ed20adc00b1f5e09ac0688401084a107c20c8fc71f863f140c6807322f6056c1698efa82b7002c7d7842509023f1a08ec11d084a3f1c0058faf0802063420c8fc522f60344135841f1f8601cc24092a6823b00ac8c0800b023a45f43818f0d04223ed40ad8fb907c23f148368fcb1cf225e47df415b805209dc13f815a84233c3408e917d0e0608041088fb9013209da108c00b07c20f7c836923f1f89047619b8fbd023a027c13b8fb91e1a084414582ce823b002c7d780d102390cde0058faf01a2062c08ec11d05a741b4786427780163ebc02a826b00560b4c13f828104fa3ed47de8fb7031601c413b927122f6309c7e2430fa4162352169c01d00464bda167c023003a02d40058faf005237646ea818d030a3f1c7d88e2b01da164c0fa415b82b63f242cb81f4859b09fc0148efc84ef49fc48188d484334a9c073c2cb03ed018e39d82cf246606a4168867905320cda005c00b00c63f241468fb5050637da031c2770016039c7d8806f01d603a41358dd91baa0b347dc827f0432018c169858b1f810b4e7da8057082638148bd8f0680c7086400582cd1f7209fc7da805701ce3ec41408fbd04fa3edc188827700de09ac3ae8e0505a63f042bb8f0d00c627ba169c00b016600ac1e1421981ce3ec400582cd1f720a047de827d1f6e0c4413f8fb5035209dc059826b01a200ac93e9223043205242d985bd098230e47e142cd90c23ed43f88fba84ef002c05980e71f62007401181871f7a3aac1458f0d1f7208461008fb482ab15cca254129a2f63f148118f0c8017002c7de92af1f75002e13b8fb500ae039c7d8806f04d6034401481870a321664108923900161004213842908461c747e08fc71f86055426588e306ee0c443b683f08017146407580e91bb237542bf8023003a02d410892390a3216640738fb1030e09dc7da80d1005600a42c887e302523f0c402822722da3edc260800a825300ac28c87e3296e3f042cc80e71f6201bc135818704ee3ed402b80e901d6008c00e80b50b221c740aa92d924660844717923901a200a46ec8dd506ee1fcc113861b1f6e1b0c36881a906220cec33c8663061e052416982cd0a7a177c09447f380ae37646ea85b307e213046e686630b961fca6e6c6d10a551f8e28c859901ce3ec4037826b030e09dc7da80570056008c00e80b50b221c740aa8211247203440148fc71b9a3f0c26588e306223edc11385b307e20ddc3f14dcd9f620fe4402c0570b6617343f9d3e31f6d16462c88fc708221f8ea5b8fc08b2352dc7e084051f8a16442058fc28b23110c9c786010a51084628c859901ce3ec40c382771f6a015c03780eb01d209ac6ec8dd504221f8c20284031f823f0c2c8944a8fc714640738fb1030e01bc13582771f6a015c2cc82110046007420087b9a01602d22ccc01d004602dc8bd80b5083a3f1228cc0e71f62061c13b8fb504d6034400e802300523f242cc80b722f602d47e284190836105c7e08fc71f8615dc36384cb0a3220143dc94450fe61db62d982271f6d14668bd8fc508363f1c20b8fc30996026491c876d028a14640ab852d230516667e4859901ce3ec4037826b030e09dc7da80570eba1c740aa92d90efe1d2c01587e31f8e37342bb8fc128960efc6118fc307be3f142658e4d1f7d373636382771f6a09ac01494450b66089c7db8dcd11a91f8e3ae802b1b3e3f0495282771f6a15dc02b80e71f6201bc135818725b21d2c16588d503d63edc0d288611f66452c7dc475d8826103c77545998b321a2c95245999f92039c7d88187064a09dc7da805700de03ac074826b01a200ac00b80291bb23754331854f0a8e089c7db81a90622166433c8219045216f47e1875d042248e40a481d709823ecc8b681c91f8e1b843638c368ebb00ac20083f88b3301bc13580d10eba49f491c8e050292104c20784c11f8246347e142778fc609da2c9c5930b32198a13bc02903e509ae1358267005207cc13582771f9209ec79c43bb824245fc111427784d6099c01483ba84d73ed41358fb900463bb413b8fbd003a3aaa776cfb504d63ee413b8fbd04ce485413c8fc904e23edc13380290c26089a764c6d30b96198a171c18f254a) (q (ReplayFast.packedGroup 6 0x198c0c58fc700c23f0c21084dd26ad052604f8f0d22e6080c7d9409f9f7206947848fc5013e3ed413f80cf8b1e033a04fcf091f8a3ee40d2805f042e027c20484031f923f0c141807b0169027e7dc8ecb1f7205240db8fb704e23c247e2917b1e1a014c04f807124e249fc46a82cb042e069402f800504223f0c03d80b5050207ac7de42119f7205240db8fb704e23c247e2917b1e1a014c108809f842e06dc7db81a91f763ee40d2805f0292027c754828106be02d431182af00f63f241148fc30b7a1d8210bc1b71f6e09c47868fbb1e123f148bd8fb9034a05240298401084a107c2138fc71f863f2410882e3031a3eba108c5bd00e2220a0dbcf0d1f7607fc7d98fb906d606da0d2c62d1f8205247868fc522f60f3c20281a51f864d8c936843083d70b446e441a5834a01ec9b58fb51f823c340ff8fb303d60aa412591a083d73c343118fc91f8a07fc7d986291bb237540db8fb7076e3f1c0f586c1049e07548f2936f271d07ae78681ff1f6606dc7db83b71f8e10141e7917b029252547df83711c422d9483641b784fa222a0d2cfc102923c340d286230c5a3f247e281b71f8610847e383b7179e3eda0dbcf0d079e45ec9b1926d0f8650fa0d2c2a916e6149a0a4cf0716e637646ea814904fa3d520a4d17b0c463f240a48fb50aee3f042b981a51d9a3f0c7868fb70356479c7df41ab881e0f5474541a5878a05247da8b730c463f2413c83e107be3f147df81a500be37cc7db857328963f143e0852d03410696212841f1f8e3f0c039815187be3efc1e28f0d0fc2145a0a4cf070ae6465c7db86231f9209d413f88b702923f04786840122f60edc7e384211f860ddc78691911f6600d413f81f50346483c0298dd91baa3b5c7d78fbb1e8251ac26f8fb0829309fc0678150823b475c0fa40f1880a0f1c41940cf836e3c82031c42507860f648bd802d06de0e047e18403232e2f847db8d871f91003e209826f1f96003c7db80710252008e1e8887523fe3ef41728faf20da120c0c58ec2801f465c094400b8a9215c2004c37915d9001e9678005805604747e0800f1f620014200841108163f1c0318fc2800b001c7e480f11f6a00147e3801d004629346fb4007819e00147e3801d001e3ec40a48fb9042e3f140d5800b1f5e03c47da800904d604747e08577000e3ef401192f706c6143c78684210a4e42ac0ff8fc30f5e3ecc3bf82411dde17e2067c1ab01e23ed408e8fc100163ebc13580cf03d63f242bb8007034a3ef2067c0b3035603c47da80051f8e04747e0800b1f5e034404a917b1f963f147dc80cf050609f40908fc91f6e1cbc2bb926683d706ac0788fb500163ebc13580d1051e0a247de8fb703160b4437941ab823a3f0400584831f5d06961408df6829303c4094c8611f6903c6078812904fe3ee47e5800b1f5e0a2c7de818b0f2904a60058faf023a3f0424180f104fe3ee47e5800b1f5e0a2c7de818b050a3edc038826b01a200a410c40f1801e3ec4077802b002e007401180291bb237540f981f50b062dda076c4211b61039e210806389c20fda004c01d004602dc8bd80b508363f12002c029000a3ed4031828b1dfa00147da80630516002c7d7818d023a3f04245800f1f6203bc076826b01a200a46ec8dd5131a1cc43d880e7254e01c403980091f6e3f0c1dc857323e607ec2e782ef0cc5039e01480f080c700147da80291f7a039c0318fcb1f7209fc078c1290ae607d2031cfbd01e204747e080d100163ebc073898d0e621ec492980051f6a0634245800f1f6203b402a826b00524a9c13980091f6e0ee4142857300c607ec7e482f70d121b1c4c040f1823a3f04068800b1f5e039c4c687310f62494c0028fb5031a122c02a826b01e24a9c1398f0281e3003c7d880ef1bb237547e58fb904fe51ac2b9812881cf00147da82cd1f723f2c165800b1f5e063401481f70f2a07ca002c00b1f5e001416881491f7900164308fb9023a3f040738fc90aee03c40058faf031a122c13580d102520014953414990c23ee408e8fc101ce3f242bb80f10a0e0b2c7dd835f06964bac18440f1823a3f040058faf01a209f41408fb71f7a0b44187898c81cf21847dc800b1f5e063408e8fc1091609ac06882830b32018c95382cb0355018e014807100e63edc8fb8fc2801f018c0078fc9003a008c141859925ee003c7e4800b1f5e0614037811d1f8201541358401084610a420e871d1f863f1c7e287b101cd018e0078fc900163ebc0c2806f023a3f0402a826b1f723f2c0a4871d0f62018c2118429083a3f0c7e38fc501cf0ddc245850f0765018e7dc8fcb00163ebc0c2826b00de01540a4871d0f26039c7da80f105a23ef41658063001e3f244858fc7069a04747e0800b1f5e122c0c2802b0d86146c26084cb07ee3f0a0a4c00b1f5e039c7da80f105a23ef41658fb900c6003c7e4811d1f8210444858fc681e33ee4031811d1f82007401180f11f723f2c19b40f1880210143dc40639f96003c7e480e71f6a002c7d78185023a3f04068802b01660a3c1448fbd1f6e0b441888063066e0524208840b09823f1c7e18c390c2a14aa007c0e71f6a002c7d7800f034a3ee47e580f11e1a0b441088fbc834b003c08e8fc101ce3ed42bb800b1f5e09f47db848311bd003e08e8fc101ce3ed42bb800b1f5e003c0d28fcb02523ee40d5c2d11f7a) (ReplayFast.packedGroup 6 0x1ea632487a885c71a8c17149cd880a42d2124c249237d026e910809a934b1a8ca27498d8172515a242c2a9090925e609793f092c311fc4b0496b8bc64d1a441c5eb1105259e2f18bdc928f01b47ec4945819238d2494cedd0d4a0284351918c89931a7c264490b8bc64e7a481d0b727d5238e2f492c891bf1a0c923414b802e052a30fc6bb0c3d23562f08946847f178411f432f86820cba460c50525152276904889c9117178c5a84883863a507a43ac61727a521ce15d8d7290c30de41c1847a8a1b32c4664850d197d20d62e885d7084e3e1a419c1d503b206c4a414831818a38d240ac3dd1679201602591c28fe70424086804d1d9d047e0c2811e8fe308b4a3447e386424d221adc35b0d811f8614485cd1c8d1f4632991d2831f063c36392fc8f831f041e883cd07923e8a3e0c7c107ae0f4c7d347c1a2660f647d047b9a16644823d7c5010a751ea6328865f0cae0b423cac107020a15423c9c28b03f11dfe2f58dfc8edb181c91247618a4237a228cc5eb05521464a0f475da43e1f443c2474d822a16c23a5c67f075e49ca08cc2b9209503ae96780df01d6453a08bc119022e486239ec66720cd1cee2f591848e5f1dfc2fc47238cd23b52390c34311dd1c7698c88c0834b0c740d2470f91660e3495b881b248a2062379d0ff200a08b488346cd8bba178457b457b8a8a17c42bd46799c2213a2321c5211b8518de34493fe8aa7153c2a982268c6b34d42578a468c2f185c24f93d88c2f185c25184af1945185e5058495141917f670a9399194a28bc2508d2c80fb01f43668fce858f0ad416345fb8592226c8ec42f985ee0be4145811c8b7b0a2c0fd43f187e21b72005c5e5001516663a782068b2f072c2c845958d3e0ae49794593807a0e44a2880828b231cf435687ab0ef2160a2c6c5e1039a144c8e585838e1e157a2bfc53d0c6622bc2e9455d8f3e501a28dc3290e5514660ea81d90bd64b7228bc4a31251143e29f867b0c85138e15a8dce891f16249a044358d0e147c30b86d8886319bc94943f186da293436d407d80fa1b34838823321050e161c29180876f029c0cc43b5939a040407b8a328767031404843538c02489219dc8350db902663d486ff07660264034433785160d12187c3270662314a17ac41707ed0bbe1f08b3c85db035439042e78e7218dc2ae42e38bce4a020a4c31d02910b4e022881485a30e141df42cf83964c72166c5d7054b108c4794273839609cc164428583960ad494942838bba342213ec327294109e635191b884ef18146d0426b8ce219bc6a8826b0b3a353a135c2770a0219a46ab826b0ce219cc5d4866b0db60cfc6378343064a1b644b5866f1aa2259c31a8ad91efa2cbc2ed85dd2522354c2a78e43251909de3388d2b1aae09ac3388673175219ac36d83430db2147c4b5896704f2040413b42799aae09ac3388673175219ac36d833f18de0d0c19286d90a3e25ac4b386350c620b148e58e750f322acc1a984f9052645d42ed8e7e84ef39d4559427391361582135cd570ce219bc3038d50843300ac00d810883db3cbc0f684af096a34b210bc07b084202d2108c6bd06d907b67978d5d1e5e12a469941eb83d640840998f3c83d704c40978f24836f286450f84a7144d06ae329866105ed0696154836c82530174094415b8bda15c2081c723020505462f38dfc829317aca4340f18cbe194417a40b7880e063c3e7409f851e02d2031d19b055d003e15289a506560cc44ef4007809250aa002c005001e032c7518fb8800b003c77480631f6a00147dd82e1106100160078ef3000a3c341018201000e3ecc0d78fb4800f003c0538f0d040207cc7da40059f7a018c7da800500de3ec40398fc300e23edc00780a91bb237548cb8fbb0b061a2c16f866309c65042002c0071f5e062c00780b7014e3c34029927124da052404f80051f723efc1018fb3128a45cc7e0857301e10526805800e800b003c05280a3000a37646ea809f1f723eec16f82e702523a7c7d94129835e3b4204fc0cb001d018e0078f0d0196056a030c3c50dd5009e1f086ea8047161c8a6400f813e04a404f8fcb1e1a014c0138267051a0a141458fc91f6e3ef4038800f1f8a10240308fc1079e080c7d981af086a008c2b985fb0bf21b1c2de8fc71f863be4176926f1f7d008e786809f1f96009c133828d1f920a147db800f1f8a01847e082031f66102403880231f750186030800f1f8a009c1428fb7051a3f24059809f1f963c344bc858f1f7e3b340d58fc280c3027c0138267050a3edc0078fc500e2018c7e080610291018e786858f02a2018c7e34149801e033e1d583e4801f003c39a8fc080c33c341018fb3035e3be2007cf0d00c2009c1468fc9013e080c7d9800f1f750186013828d1f920a147db807105163ef4133809f03da033c7e181491f7e0dc4030414998d25152067cfc91f6e01c41bb80618ae6104c7e58f0d00a600141018fb31df23efc1e583b524da4b3c938818b1f5d009e02e809f1f963c3402980611f8a48ec7e18073004e3f042058377040618847d98fbb1f9245cc43a88a905ca09bc2b98fbd1f5e062c938926d07a20ed2013c0611f8a017420c80b5004e163c1f087d680c3027c7868dd91baa033c7e08405029215cc2c4858d0b063f2413782031f663eec21a887511520b942fd85f91f7a0b7c7d785b30d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c418381d3122a16ac4218629117a3984031434b80ba0d2c4678f1f03fa3c8a467c1ff040640f2058c8cf0162210e009801d0212007c0e9800110ce16ac31488bd11ae210c7018dd1205d235e00088670cd237b2058c013003a233c084801f03a610f400088670162029448a85ab117a0d2c42186691d5e1ebc1b3852b22b2187491248cf832a0002453c001063a219c009801f1c4e41a21ddc0f71c250d2e02e90291e3a080481642b1a07a3c8c0ff902c853b19a4280929081f303e480d42978002004c02d81eb003a075a125c3a9011d075e0ca8108824313ec13c40dd89fa3a9a000c8d710ce02bc125834b24123d5400088a70402080c7934001815e219c125834b24123d5402e805b00023cec028cf2d1e6d0006057886704960d2c9048f55014a06640ba816502ae21e446b88cf00be017402880011eda3dd47a58f111e4e0a7414b806f030a037438387cf080a239429b9016800302bc433824b069648247aa80a5033205d40b2815703ae0ac402f892d03fa3e147a7848300020b2c0f483090b4e25da000c0d9030a017c7c2800102420eec39487311eca49f491187b1028a42ac2608f8b24ca426c2d98f0f03523dea496c0af10ce092c1a592091eaa0ac4052819902ca21e40eb88cf00be3d8c7ad8f4909060a7414b806f030a03642d7830905964a9c20884051ed214dc7b3434b91ae219c057805b1e8e24b42448f55069607f47f3492d826604c40ff90188697016c7cf424b803e075c00981d9056216b418541d790f2219c05781d7049602047aa424b849612240eb886707523caa125c1d711ae219c052805d00b604c412582011e8e388c2f58199245232ba125c8d7026204cc158805b003e229c80f8e3306960c2a0ebc24b03ad229e46b813100ba016c83982af83fe41e20ebc8cf114e0a6405280af055e235c000805b0026007c0eb892d03923d6c0989072849702940cc88a7015e0abc46b805b0026007c12589351056087c787813100f924d628182b110ce4d54185434b90ce02940d0834b033124c62d7885491af21542d788d6924b13041fb48e580be01747bc84111ee9235e18582b09197199c2f6915c90af3a8c84a46378a7e09ca1a5c3210bda4fda179c09500d100862d58020858b122c7c842b190ae23941a588cf00b607ac07982b10ce63e92158c05b03d603cc02e801d05e6458c16288cb056218da179c05d00b6472c3cc84a306aa235c19282f291cb24944a9434b924a254c05788e505960d2c46784a300b625fc7ac832b0262423a472c05b03d603cc46792ed11ca1d9c4654517926a000428b8854924324848624925924a45949764925919e02bc2d79165069624942d18931065624da498c00100ba3b7c49849258b5e4b1248fc6830d2924761958ede922b017448848cfa4ee233c2d2891e919f25f402f805d119e245448e90c5215e24862bb90cc923b49dc2d59046922f10f431749158026007c7619276919f248402d897d00ba245419282f3119e17bc33792770b5624740f492b70a7e4e3248ac5ef12fa017402d8983119e0bcc49286d7122e49dc490849b092a250ca1e8914924b24843f58924930749dc4be81e90b56188c4c18992924349dc2d789209ddf03cc23e497d92fa0c2a776c04d27253ace4f983f08cb717442eb828928c51906143865a8c7318e4162863b0c823aca762c50508f9201633493f508e220122e0cec50b813bae03b80b488bf13ec280845e9dd31adc29d40c39dd2400c0618ffa9dd302ec05e91048ed71dac11e4edd8db20d3276bc06d00e63f7a76ac6631d97137421094109d8716ac0ec4a0b8ce2282a0f6c50108f906de0f681b69d53120c24091129d47120424191309d3f117422d802e9d171b6c2954e7f887a0f92262c6dd098a14ea73cc1cb259a143a717c04703b138ae221862e9c4337ec36f4e078d321a7c62141a9835209c410a4e058bce155c10e85d29bef13e408086e69bd301e485f4dd98902047a6ebc53f1bab072c2b04d89a60e36226e7c50b0a1232f26e6c4ab094e2c126e4ccf109f22a8a6d8cd3f0c5d1fe63fc80049b431b6c52686dc9b0f01c4134927099a34d94668849d142935ce038806d1fe52386470820899774d945228cbb0966357226dc4df0226136c23b4d5788fe12048494d519a3a178458e4d33a7762d2c2ef8d969a5b072c695d33921c5332610c922c997f0c845514cb18a3a21ea652c0a90331328e1a1861899030e142cd4c538c021b6261ec6750a1646da3bed3450efa51d25facc6d17e9309e3088e2494ff29fc07b89e0982b108c1fb4bdd85724b7c1624bcf80ea096a5e2cbc506912a2635f841923b926e60fa919704fe096a1d8c9b9076203dc55847d183560a2c3e844d19512040460a415d89e605743a0873f234646ac2684bb589e604fc07b8c8102b928dea388198936f26dc07b949e936f28dc08089b6901f0c9c4074ba997fa13dc54042f98cbe0be22acd3fb0ab205325b9c2b516cb072c9734b51856a4b9a59ecbf7094e2ff2597c5dd1a4d2bb668b84a719e52a16542810118212b6618e830a9567089c12d4a338b9e198a461c8c309c9196e32a864d0cb619847e84a2f829a13aa506c3310e55282e339866d1769131606684c48af719d42bd49ef8cee4bea11ec5df0479277e2f19412829700a40a54941863e25020b0c4f902c1) (ReplayFast.packedGroup 6 0x333444e8cce86a30cec30085e31c9e0d1405382811b610a5e3ff815d099e3bf43408501052e28440758b0706a2311477e85a30d02133c334884d0ed72c2c0e482990ed6336415a8cb496172dcc585484d8c02178c4268e4e86a32f4456e858d1d3e0a643a787990cc236340ef835105f92c1e9d18efc8fff05746268bed160e0a641ab8d910f31057635084cf1dfa1dfc0ae8cc119961a0400f8eb7188a0ad40e587ff0ee639444c14f0796ae528c5f84ccb97d6278424e8be6998b2dcc6624cc1852e168c4b28be3056a32d45b28cd8996b260c549c53f03964e9a508d2eb0c421eba4b2c6810c024bac2f58601109e393c02f828710a905760ae892f999632d424e8a1082bb1a84267877f15262fb44978efd0a020a5c4b28cc10a0e04fc50880f702b93c16300842b089e4c5a453c5e30c021a1c2a788a712cd3c0e334925a8e1f14fc337870e9dfb28247518c9e8fa71f4c26a4ef7841e47d2779c5ef11de0c9463e484d909a017a777c38d1ddd3bb63f387a523e93bae15a8e12898b131436c4edf8a023abc28e8ed1a8f61fca761c4f319293ade54684f7192d3ace5f98c51064e2e226d0c3631b413aae64c8b7925d23272753d08920ea080c79e4183a3c2060a73dc5051d5e11dc23e845908ae478473d4ea58dba4db436d4cd799ae28442518cb49d47128c6494e9f88ee11d40798afd071a44d24b2c681098a4baa08cc32712ca046273dceed07452cc6598849b1601320632e8661190139d60cb8be4855b0ab443c8be5278d143e281850e9c8719c44d0489b9136375a402c5230152149c0b54001800220126f4c0011bd138e60008eea9c67000474f44c5800213126d0c0011b4120d600088348f2b00043ca43f180020fc210bc001042d1546000855084ef000413b4e27800248ea003c001000d380e0008ed0813f000404f416b800205aa5bbc00116ed37de0009484934700044d142a180020a824f9c00113e531ae0008c6a99c300046704be580022f92526c001149937ce000942a9ba300048aa4dc380023ada460c001118136b60008df299a3000497b4cbb80023c124a1c0011d550fbe00083ee926f000471c4935800239d2472c0011c8521e600091a0816b000405a4437800210da017c001005d1f6600091408f9717843ec444b88961f2a3ecc1cd1bed143e00093d0899f32443ec85a319261f6426791c5193624d4224801f125a2de2267cc91099e2f8c3ec8c9910f2168c27d850e90f3133c5f187d911ca326449b8cbb1286260c43c4cbb8d021d8433286a10a3a21ec653814d08ba1562653c51d28864f6c274493799322f8c26787d90a2e168c287c50f0922324a472c4cf0fb22f8c49b8ca709fe1a8475d8aff0b462394654450f996611242874931850e393a3eccc9122d200043ec84cf0a3a21f427d8931088610ec4f986210dbd32b6375859a9523000418f84ff109e09e432287611c9e06444f947d98fb2327c2538c9692ff178457e47d9899e145c4bf87d91307177464e47d98fb22f8c15a801f1d4a2a324bfccd7092a32d24bec4f915191f668b4897d17c6133c350851d10fa21ec64c89830752264c68d897f193e324c64e86710fb1264e00086891cf5260e000887d0a3a191473d497f92fe007c414929d188a3274107913d16f125fe00f8b0d16124b94566497d899e25de8b485178c021474052851708561a24771896a92a703dc854494389f213d454849379926125c50449359422125c65a49318a3a14ea496c1cb124f14fc48ac2b325ea49621a8c32506a1143e15a801f199a32cc87187790a1d239687188d79136487a467c22728f20a1c36d48bd8bc21774585483d8a9e20f2453c6eb10791dae3b591d88fb30ad43f4846d1c25133e3ec8c9517c6324464c84cf193a17742788878913b487c0e482990ed71dac3f744cf992a13c422580fb193614fc340860125d6393c283832501f6326c5f18c95003e324c33d82b5099d21e600f88778e7221b68d190e290ab00045a38e4324c5213614386a1037e2154a2e405f9b7e017c4b547d99922213464f40fb800221ec39286070d0e1a842f1854f12ce31a4a46915f10aa0fdc782925d107a0ba400d82ab01f61ae49a5862e899f1f64267878707ce0c541058dbe90cf178c2a78967291a457c1fb802d2615217e00081911d65215632994111d96370a426c495192511ee1ce88c908f5211e0498847008e002a421ccad2792335a28bc4fb0a3a197432884e50b920292246c54912d50a5e34084fd021d075e000848c821f000428e887d098a029628e86d880bf1554590405d99a232ea02dcc9102022a32010c5e70d81007e34f8be2803b184443b401386c63d52000c01f0042000402e805b052e0bfc009885f10aa169c426805f09060074837405f803e008402f805d216200760e5886c802721e40008013003a075c43380210cca000443c80a50a020a5c1b386c108fa42e42d78020814b004c000801d021e21e400f851701490a5e0108931052e21e200fc021003e004c0ec85ad124d145e000805b06d607aa010c0210a2d0d2e18e873c83a707f46d640b18c523742057cf771ece07f47c440638bce174a010c8790002219c010831d055217ac3918063114e2274052cef70695018e00085ab063a0294009850324561462010c063087a1404010406390ce02bc0528013003e)) (q (ReplayFast.packedGroup 6 0x289425a84af0946003c339868f1ab634c479586911036472c182888f01e607aa007c011001e2742008c00f09462e3a007c011001e1a3c4e4809d8ce61a4440d91cb2699004604e80110b562a3a06bc9ab09e62872008c09d0022288204ec0d704fa2f9c2d5809c81af027425a84b7094631c43398c49127603cc7d2409d93f6128c67c867305663e2a01fc9ad092a26ba007c00f01ae281455386730d22206c8e582b3111e004442d803f2532286201fc68f135226b42d084630eb226ca008c6730d22206c8e5888f155e00fc40c877b0566509c3fd869b0bba150475687e9038a0274a37938b25e60adc27983750dda00442298781093e0e42553c6730d22206c28985010566384c079847d071a2194510893b151f286c24f8a08940b003c0ce43bb8bba288206bc00f0776128c257867301ae2a9a1ddc3bb096e128c00786730d22206c8e58a050b56225c5474a058a0219cc348881b23963d643f4838d264211f21ddc4b5001e19cc348881b2396225c54e40d785660eea007c00f140a19cc34888230f3e20643bd881b0e92472c190815705664b6c44794270382027451085ed257e278a04ec03f0d22206c3fd869b0a823ab43f481c525e6035c1ba809d1311281600786730d22208c3cf88190ef6206c8e582b325b6223c09782db03fa0d5a4fdc4b5094619cc348881b2396144c34d8d59111e03cc6e6400f8d1e3e9c502868f060a27ec3348f5507520d1c0078ec693f727fc24d89fa9f4f1a3c50284b509461a3c7d38c710a0a0c847d88e2e9f4f0acc25186731f4e3eba7d8c6691eaa0ea4a1e83470d4a4d440504faf896a128c6384fa798e63e2e348881b0d3615043f492f3071a3e2a7d1d1cb1f43072c96d4f8b888e3b4a7c3d20f268218ba7bcc5051ef13dee1908f798b5638ba7b6c20122013d9e1db89369ecb13e44d54f59956a225c51f4f558d421dfa77ac38308e91fc605c87f084a306bc1284ed788423bd26edc0cd1bb5052e015814a822f01bc76b405580aa045a09cc06f02710b3616685d29e9f1a648ce4ec98d423b22176c13305d9094600c82509deb0e1c77a4f39818a522a6ffd20328b9240e6ff89029b9b17744328f39071a13b423e4b23a6fe37342588b229e933d247a5c495095e279a7a4c9e509463022640c65319013d1e25b849f1485343e2f5872298db4cd46874c4f989e0fe40898c6c9e8719849fd94429e830e3c50c44658a821fa423286f09e7b2a842798d089e732684338867326be12d44e94f2fa67e4f02796ca1909463392795c127120a11648a74f2780560fe2791caa109f233ba76ec41b083a3b72662c6710ce62eb21cdc39b009611f2656d2831959281e18e85eb198a12124eec9dd140d3c869868cea953f2a7c6754eab8cde3aaa6a3d3bf1a1d32f66a384af14c92e8e5e084a717452b265648cbc9e2317a4333919a9e1b2e4c27a8b8c9e130c1c1b64f0794f213dc5c94ee1954a13e46794ec398aa13e45454a9f89f22a7a0c7c415031d30663669301190527ae60c84a313d53aae3388673175d230e27d88c29d3f331412e48c38ca2230a717d1a50229389606282609b63313c7574d91827e49226c6cafd0bbe32726c4c0c904c1230e32e851d11860292697c3210e79333e9b78d7f0c260fda5f6c3430c1e23ba2a3c3970a8e0e745f6409b81360282665c0a7245533269c184a7270d331647c8260998314246c748bd917a526c6974cbd94a2129c5184cb5872a3742659c4fb0d8132b66c48d7098db43f42108c4e837f06fc2ea4c4f88aa13f451780e109d5146618e8518989b0d0c5f54bf58cd21a9422a86628137050404d4bed8cd21f645bb4beb8872110405a445d868602d222dc45b08ba0fe40a684e897cf128c25b8be696d3141432e879508ed2c2e12e8e2f04c1260e4c18c98960f51fc23b4a11896e32f231ac635092a128c51c497d92fa357c25a8a4692fb126c7fe471d88aa1c72287c419070910de21b850e925f10d4651893490bb21742149224821f13ec08748bd8946125451848a789f61a943348eaf0fe603849fa854f28610cd69638ee106691c7633486a50e3922767618a8c912725f4648487785664d3a402c76b193d1ffe8f4819a8fbb00ac0a6476b8ab22f8ca4b8c988c3b14342858511196515660ae8ca0899f0cc48a1929d0fba141ca29813721f90d6e105857e861f0d6c5b4835b061e2f421adcbf5064e31b45c54297995a38920aec6a1099e19a477e868102ba0d6c14b835305fe0cfc42e922527561c9430e86231e06067c29184550ab213ac1a8ccc9271d0a5e14b8351099e3bf40ae835b125e22f47554351852e3bf40ae81d506a2133a1adc50106b345941b391650d42263c1b0889286a31a0433486a10c02178c72788a725d60d040fc884d09fa521c1ad835912210a5e77e84cf02ba1a8418e82970bd61c8c49789831d550a5e2f586a1063a1c8c0a4860125d6418c98b415d899e3bf414b815d0ffe0d442d1889d0ed62b743ae8bee86a31a8434084550cd2393ca2e93291b7d0a5e77e8351052e1ffc0ae88050b4621dc44ecbd103962d446274877917a284445e889d003e21dc2778cc49423007c5f58add27622fa2402c6810c02178c4278e4f25d60d0c4024351852e1ffc77e868106a228445b494a3189d28463ff8efd0d02168c0ae829706a21dac783489d960a) (q (ReplayFast.packedGroup 6 0x3c1c20e42138d22206c8e5934d26a63c1c31d89a081ff19bc3398bc081eb167403f8237166216742f4807f096212dc9c18a7115a622e45a18549001619cc1598fa5256e03cc07f80f510363abc8e58c0d25b617440e185ef042508de0e383ad096236346388a45108e42b411b8fe4875b2e4c68886cf2699084e0f488190ef620843db857d0e960eb45ba415b962a12c400f8eb727162b3203fc5ab0a0205fc333807f063a17b439e8cb30cb21a8c32b942908f6056c0508b5b23d60a1c71a8141042501fe03f817f0bd2199c280868f060e08346f6407f8b3a01fc34783070a9a07dc488407f8d1e0c1c0bf820d0bd2199c03f8b23073a159c6188ccf0c42515434686f91f7627047a381c7218d1a36795868d28ce07aa667c68f060e17a4317848f122130c676f8c310876188422189f31b9930c673a862e964705fc00585e523fa25dc4298fe692ef18bc237c19704ed10769c58bc109622e12195c41d085214ea0bfc17f001e0d1c347846f060629141958c3088df003c522868f060605fc00583991e860d1c618417f8b5605fa1cbc6bf04c905fe1cb800f0d1e25dc007817f001611bc007821b12171804485837b1d2d0e5e0078d3102fe003c0058397199e086c485c60119ae3a5a0bfc00f0b561a3c3338ffd12163f24591809d02fd242e7fe800f00163ecc49985e50a923fcc606890a9ffb3ff4805c5ab26c9400e3008ff29ffb003c2f286a306461c8a7e4c32302413ece3118ff29a63145c0ce46158bca002c2a49385232a3f2430a8fb3043e34c27fdc5ab02293fce74b85e51fce18bc29388f29fcf18848a98e969fbf1784567483d8bc620f27ecc4fb09cd3f2e9a4942e986330c48614fc9a6de3a5c10f80b311e53d0e7a1849f061d36fe31087c08c3b18740ae45558aaa180466b8dbe9f8f07a463a4f85921e3dd40fe8f849f8b180434385a5052f153c14b47658c0218bc5f585b084771d9411d4eed9dda476236ac5eb0daa1b5c42a46138c2a184c05a4fc389ea2c3a4b8c6070b4a25c27dbc5e3233106f635081bd119d18661a0861897472e8c4d042b98ce60ae48e349eb954613cc68549e793ce27aa32ac65f0caa3edc10d896a93cf12d424d89e69e0b3c143008fc186823efe5f593169f7b178467c4fbba89a50d44884fb983ee51340dd896a9dab18042f18dbf0ba21944498488b8c0215249b78e971daa0fcc053888b0b56111276ad1451266087a07cc1e9023603e252acd5b09462952412d1e1104918463089499273a086c1a24c278d0e1a842f3854f003a3b5461349319f6a24c47db455f875e157a19cc3390f5d210e45588429f6f0d147274d7f88461b621c5c38b005d16f634492cf05ed11be667837b1afd07ee0fd85bd08dd3c9e793814c9f6b049490086da9f67006c00c86150c26087c1fb85d69f63174c2ea855507ed04b609680049f5f1fe48154fa784ee174a1c5ce3307153e665658d1e99af2c8471049b38d1e26cc66b4339867206627c5c6710cde35825d1c66f0ce62e8a426c601109a1b627bbd3291b613d667c08e2a9e1f4ae4692432b86563d0c24a87ba96db3b3441c85d0951302cc0fd407d80fa04b478749499d9a25240168b6c92572a241e047a38f4624aa5d3c86523aa298a495d12b07a23e623d1c3d707923e6a2bcc92b1885157e29f85790f46157a4ccc6a513312db62aa8d78844b1734112497f99d6178458743f592fe32621c5c3f507152d6e87d825c91573d647bb8d4486572e9c5b6832906562d6a37bc6f711553dde1c78d1c9eb30e3c6784f439a022e3c1958c569de341fc1e88f3699671a946594949877a252476680b3037d35e62f1890b0ba1275624c89d498571a7434f8c2a86670ccc6bc4ec7895e3cb23c1d37109cd0f3e25184b519ed0f2e4e881e914450816410878318e208121e3c3cf078e0f2c1ea912e879f44b47cc83cf225531c66388b789d5b3c740fe8f1e9cff109c36c4e1d8a0a0e7a6e6c44f0dbd308e611859a907b17fc41e454d8bd215342b843c79f360f1c7ce4a45a89a123c9b74a1394263dba02ec05d26ca29126e3c50123093576098907a9ab33dd41e48f729a63002c6f98d7e99eb33d47bb83d721e933d61ec83d31ee5284e87483cf21d927862e985d500f6075a4e7c39f0f811be65098a1513c2273c37c8a1699df43141e790c8994f0d040b54c7598ea3ddc1e68f7498eb0f441ec90f698e307a464d4c49814e066a5f3c241262118768c087c08a1b18742868dcf19a517062e091d895330f5c1e88e1d0406433a52bc5f70b7e0f1c2fa47b98f722a648c58f92948b295c25984991489295e52b84a11ab92dde6e38f93079a3e42594c48b22492a9e6c1914d25d52a6684383c71f1d0d36059834c94e742148934a058e9e08224fdc6a509fe1cf2087c689021d1fee3fd8cf493b350f48ef8e7e939335942518a60936712dc24f8a3e935b33e42518a2093532fec2798a8091bb19c413587fb89e62a623c0c68909f61474052867908460fe43ee8ca68eb31a2405246ed88aa00441bd84ea8aa33bc42a88b768c7b19bc3388c748b434f2c5c6446f851a1b6a231ca7302022ca2229ccef09ea344a173c6911036207428982e6872318f4237426380f201d413143758a8a17c49d642b78bd623720e2cf430cc5004622a931321f9003e007801113b2128c5d84011801e) (ReplayFast.packedGroup 6 0x1a2441b4123853a0d6c087850105de18d411b86a10d12071417388c311ba121434884f31036048c40c4237954a301c15a93df046d18d62ee8aa11a4e300c3508689038a28945da8282853b043c1ad829d1ef90b9e1738eef0c7508de11b8e12853b0bbc2f088890bb603d414e86a90d22206c8e586348d5319c442a8d008c6b21546038d7d14510a76191829d1645048e55081231501119e1608aee86b70d6c95888230f3e03d42338635167e128c5fc4635a80e278a233cbd325a203dc4fb435b81ea26a2087c8b9021e3df42ee8a34821f0bbc07a86351d860b044ca85e706b63b8423384f309f2043c6734467952e043c8b3435ba562208c3cf835b09f2501c5fb435ba56220648a1866d0d522a0454b82b525a20d6c23386f08c6b0bbc4458a8b0c6a0b9c536863b02022fdc34f89a10ce23392536ca9708d618ea31ac5e114da18d442ac6890c02213c42a4a6da7ae25fa444c889154a29b43448a7895174ac440d91cb181926a695888230f3e2a2ca038a80890b1e041358f3d0d221fa42a08484838b19a40e248c38cd226a45d481c588aa230c0e2435ba4c20ca41ad4a798c0221565f688550db120de33485e3290e2132177ca7905de03d4347830303963df473088370cab003c32a8b59184e0ad42188b9494f329e41778b9a94f34ac440d91cb1f42525c5ac463384164eca2aac55512d518c653c810117190b9e17386330c6247b213ecb9b18ca09f46034c0b9c6a0f9250ccf6514312df67a08a08932b2c3c27c8a6c8c772654318863b1c251bee36f82110df52d6e23b8b0728b611d2597c55b1e1d1bb627e86ec802313f40084013a42e004a566c65d1dad21562f5885486a310841a848678bfe219a42fc31d10bd196e351865a940f0c8473d47d389e61f4a0c7c27b031d08e6355823885030aa450340138502004a55ec4fd1da23aba4afc65327dd0bbe0e58aae8247150417787e881eb257c091888301ea21745f6893681eb03d44afc12311161c544af835314d3346c7be495f8e2a3df441bcacd25be3f7a38ac88b1359084e2f18fc50e2a31a2091c2130246222c68f8b2f1ef9121640d881905df0e34922421382462dd418e82ef04262bb43348b5a84270bbc091821316ea12141058aed02922a946038d0d03963642177c12316ea2e8c31a42138246222c68f412384262dd418e888b0d1e17ac1548485110606544a08089024619a4282877f029209e432c864f0cae29a498280a1064a506c3f580290bde18bc17791470b6211dc1f1895e8247048c41b84a7186120de109819502464af4618412396ea084c0918213032a222c564421396fa2dd44458485041620dca4b821324ad20de6058149106e2af44d5c4b5135520de958881b0e92472c61791631c9203dc41b4c2f93da12d46174bb98bba3e845cb4b7da562206c8e58b7517722df4606cc0d095e30c6a4b8bf6981b26ac4f18d4114312ee65ba888b18162df63348b7d1771302e42d92d113da12bc60741238a0a19a418e82a9090a09e4091877e97730c742f582a9090a1c8c091d1f302460b525d1c66916f9295699e8a5496fb1a8c2f38dc696eb222c5ba8b7d1f323df25becb752686525c56f4b7591162dd468f483d8dd620f25bac88b162e4ac440d91cb11164f945ff4b6d8d1e16c25adc50504f12cc63148f0296470b0458f49d99d9e2762582c31f1e112b4ea3b8d46959b3e847ef4a8f9a0a178458949fb863e2662439c32113f5151e33386a5203a115476788730a8d29c60fa891094232844251849f142d28465088a4693d316ac64949cb8892492a4e0c0b30691242e4878f851ec50be632e865705f122e634781b6911716ac23d48479b623abc767837b189d1d2e72b81408afb3a642be8cd28df3141400b810703051b3ea58944709cd1a3614489368c2f50a40504615a7e64dda2f6cc49044d15f624f8d5e88f72a3c25b8ea2883b1a3c19743f19e5a3b1c24a8a1a865f16ac43a423781ee28a2109ca81040b03dc4f1415b867e1a241f8407f840a1a3c03f815b001e0c7c7bc4205846e056c0058399040a2df20adc23700fe056c007831f0cce1a3c2f489331332084c19784848427056c102866700fe003c18f85e913322ee42ce82371e1a4e245d1415b80161074347807f042617942a4815a883b01fc34784ff1ef6084e347807f046e084a166cb6b16b249845cd415b859a086c005815b12163fea1d6cc0b01fa27a211bc07f0d1e05fc18f8321001e002c7fd85172005081603f868f0bd208142d5811529523d540078303148a152448893cf234d081603f868f12660814190817f046e003c24289fb065f3fec1978226846f0c842ce893303ee17a4005854902b63fec181891113f64f3c4854205926617a403f86670d1e0814109800f063e26649ca930319924e2a109c00b02b63fec4459002840b17a403f868f02fe0c7c007800b0a9235e47e58ffb0a2e30320bfc5e90cce272c7fd415b8bca1a8c781831f001617943338ffb0b5626643008fe7262e185203fc5ab00fe185a07fc5ab22d101fe2d5807f02fe03d6347848505525134183891080ff03d4149859d00fe12c424d80ff038e2c0207fc205256e326a03fc0f50b3a483c2f4807f01fe1a4440d91cb02b64e0c2a4800b16da18b45c9934d160a3f1c5a140f580fe167407a815b82b6084c318866f0ce6)))) (q (q (ReplayFast.packedGroup 6 0x18240e783f925561b7c310842328f2188c94a88730bd216a40f18303001e16ac0f881390f723aca0f1c31d0fa104e62f485710b3a47fc2d485ab06de07c41e385ff0c1604e41008cb7221611fc887413980a6070430581e70402078c0f49109221a442c53b8b57006e101406081390a29182e18390e48bff07c41e385e90ae216748ff85ab18e23dc21fcc5ff07f118268f294330bff4e3c21186de8ad3336c67185f119bd07c62ce85ab1d9907be0e581c715e906ae0e38b2480cb15a42cd868b00c904162828eaf27863b1422c882480cb15a4032810506423d542f5866927863b1432c838d195e25f4a408a54820b15a42ad8a6880cb05dc03286690ad2166c347855b020a0c2c10681070a0a169457283a306f22ddc4c18f7c820b041c319860b0c1217fa032c5690b3614142ad868f08ea196403280f50efe0752032c50508ea115c32c8105020e19a418581d703de07c46e8917901464d9c0328caf0356187c6ed85a50c3918ce08380f523a207540f081d90f2a4c5c0f78c228bff03d48e881d50a32021c05a459b81f6003a2b4c5690b4a1a8c3bf868b0c6915a62a785ff12ce31a42ad85a5289a1414994915f0b36194c583847513362302199c333195a3592112c1d50b5606c438c942115ae089430085ff0e990896112942115ae06c42b484ff03aa045471786df0fc63edc3198d3e8ad32b5ca1081d5022a3a5c43086de844b140c56b81b103aa0454717856924620c7c8f2898b2842089436f8517164118ce05391448aff18fc319857e9137226c8714beb839a0ad47254bcf93363be25dcc0a706892ed62d4815c9753100c3fa4b9b8f4239325cbc7270f4e122c208921112d90cce656833296d73aa4846847f21150abe1578b6b172e07f47c284831e6d2e5e7b184831e692dae48782030402419253ac1331d3a04c480d42af94ea120c83982af1e75215e6ab88569647049c469801700561d9258acf9b079a3e72580c3850f812bb654c8a7507923e0a312c6251bed2b2e47f8806954b462469f4aa1a3f204cc0978f3e9377007c5508aff1602125c4dd4aa1a73627d254ed44d241e096a54bc8d907ed2a460538dae95171f0434982d094f30f347c44a759f0a42f2539c79326823d4207ccb79151a324464d80f9192529b60f4811b203526b634286948fd71fac1df4413882a104c89149ab9b06453436c49a994e63e524d1c689067e18523c1c4ff0f05075e32981d6932b43a420890ee929b3a3c906826092630c940d248dd832a06da461d40f17c23d42444c219129d1f467128e9e83571f440d548778a4e14aa128c5e9289209440fa48619e2e2c823a5c5e90cce37b435186a50e95172e6c1944b077e0e0c27244dd89ba148a112c1250b9608944c54841894a481208ec1f52722047241ec8410e5520de94e8ef290072cac0808a74890b4c5c21c85b0857b178496b415b863a056a15dc66105760af45838477090a04223fcc0050ff208cc82247eb843221822dec029057616f22afc8d907f90e2e0e6855e83af197433093e081bb0374083810503ae0e2a3b2c3a308f11d8649b82608df33f0c58a46a9827e2fca32ac689109918d641e89668acb178c7d340218d460082044c0890df1150e13b8fbe83570d240d544a780f22f3a242ccb513450bbe329865d05dd117694291e085cf085c6bf41e58c9e49420f0c02d24a903ee0e2868f0ab6078407a835b23a20aa42f58b05068203ec0f286870da60b667e085b083cb17ac154816b188e06c446740fb952203ec3b241e1838a1a3c2ad81e10a0a03d41ad91d105521dfc58281910cb206541a6809f262e11141f1847483c30714347843105520b9c07a8b0503820c9422e8aed0cda4ac43f591111036206420a851323961dec8ec8b9717720acc9bd926925f245242b2942705b207940f0804101a6150c2fc8803129a1ba222ec19503890b9e2ad81c508620aa434780f5160a0c940ca82e7032216c422e85ef0fd62bb222ec31f0bd60aa498b8e05087232ec58544318ab60d6e0ea80f485df24c44b54249860e06920e2c55b038908de2d288991892460c5f5861b262d071612481c5046d09f624d8a1a846f043c0e08aaf021e0704160800f17262dac56784a7171a19a411b8b9518d2082c32a8b5924c209f2124c2cd04910b9e2f18c6912ce17fc0ea8241249a4c5c2d28806859b19cc43b810e8493071408781c117263c1c9508b97059a31a44b385ff03aa092498b84a70a322e3400d931905e90b360e08237172907160e2810f03822abc007810f038241547ef82e7172a31a4308820b05990b9e08781c1046f10c415a8b58838b071408781c120aa17745578b96838b043c2f181c518d2259c2ff81d505524c5c10d8e2b1c4d071608781c120aa043c0e08aaf021e07045ca8fdf256e2e8c40d8631235d043e445810f1359048e34486130db223bc28f845c821f3df409185dd14aa0d6c07a8123021e0bbc0e2823705ce13f44be8689090a18d43448bed1c9e1554192820b18fa1d243cc83548c6b03ec7278c01064a39dc95b448597a6316407d8e4f027e317c192926b23524ada173c5db021e19a417780f505ce12143448bed109e180413c85550db2090c8c4816a890b0bbc2ed810f203a1a2444586011c9e1d841f7862f189a3dda173cc07053b4f7c142423793562a720e2c3231596) (q (ReplayFast.packedGroup 6 0x39c3df907a9017101c2988d9c900b120c37c48038a62463c87747f98dd643aa3fbd4a506e621c437f47e18fc23b3c38c87e322ca286c50f849b144d1f8e38c8525149243ba3f0c3e30fc112f617d8fe8853f0a7c25e47e18c3e20548748473009a1c647408e85152234fc71390ef21d611fc5728e3f1fd23dbc3e2c3d103b91efe08f909883bb07744c647bb845208b411990dd044a42ba3cac10d0212039423a476ba54a075c2c547538e7607523a8c0bd24be020a3a6d2cf20f51c5e204840721e2293487746a9a1fa0432074c0e9259d1a369dc904c8c3f1aa47b7861f0e2e439c05180a9014e334486f8f6f0d1a0334876898d0ea21bf43828229046608b43d0878f215e43744058e4721e216cc2e68aa921d51c5e05180a9014e334486f8f6f0d1a1c6438b87508e333dbc30fcd5d0266187a38bc229046608b485790dd009e440a37cd2d320f51aa60628fe88d1b033487680a9078a0f4c1e690e7133a43a231fcf1b213100ee3a8803b045208b485787e121b918ce1f087f68c3f4b4c81f44f5839a34aa229c63f0c3e071c30f868d0c661aa4229838709e91aa630f868d0c660a643548f0d0d0a13d419a8e011ca223a2354c61f0d1a18cc14c8bd909e91a3634693030d4a187c96184ed1e220b046a3468d89da4b0c98186a51e22351c27692c3063e4c0c352868d131e43e234bc20f18511a362f1861f039a114c5a884f48c3f187c31fd0f911162b4a18ac29323820c52319d43918b513d65fe84f517ed187e37c92c309da3aec35293028c3b32ec6f48e8a8c070c8413c45c184f22d54360444b8a3e38821c8c7c507210a965f6885d119e3ed40d8893711050a568948b29212107464e7815c823b170458a40b78b5616740e88d8d120d001605b868f000a1ebc43a40b7800a14ec28187af016e0a5402d8005016e1ebc14a811d19210a562a582a4823b14ec00280b7023a13ec28184ed0f5e0a54225854b8ade0e7a225c2a5082316a464c42a5804636fa14ac295071e4f145468c8f17c50a562ad839f0382043482f8f2907b2325422582c8823b1ebc678800518ed02de05b811d1a3a1ebc00280b7023a210c1cf853b0a061ebc08689b7039640ca08ec005052a324c00286231dd214ec3588023052a168c3d784fb0a0613b435f86bb054a104430282af1f0e1a1408e441182ba3e040cc91c526820aba152d2a5238a0edc652893704ca0fd44dd4295800a008c3d789ce816f16a43d789330b3a2f84002853b0a061afc35d8623193e02dc418810b107209941b78f85038e31d41e6880303fa413a05bc53b0d76001464f85710a9641043e040058f5e14ec281861d08221afc35d80050c46099434687d0800b14ec27d87af0a06187415283e522be188c1d985ab021a043c29685af136e0a04002902f205a40e481d8f1d206e40cc0368951163a0c2c1b080bf17520a5481880b70f7d10462d5810d021e17bc05484270c0632942d78c0b110626dc31180050502347458e8d25205a08b477642a58a7613ec152850310621ebc086861d021e0f1435f86bb0a5a188c2d582650b5e00244db8281206a40b481c903b1e3a40dc20880bf08fe458230ec7af0b5607842d2882f296e0f92305c41b0169182603e87f91f5d17fe00c8dd28b830f641e8912e899b4334883823320090c4e0c880b48503072c0e38b4a828f00b435186a1028e0c4c0508141068e47aca0d921b03c2479435986b10b5238bc14043138d4a1a8c00d802b005a46346f98b5d14ad0c3698280a0828f17fc35286970d421a8c015802d0c1220142d181f70b76182c30e8b83170e2e2c5c285dd0be219d4186862328f20b548f180db03fa051c1898ed90b8213345bf461d805a07dc2dd86a303d23354a518cd88c172d5c0f48bee8c131acc35886a50b52331c7178a950d52484a2ffc88b0ed5058672f81608a2b1ab489f89a0891b46c48b143fd9362146a1fcc5df28310f1e2ef820f117e458a1c3c299070d0e2640d81c110d50e1e0e3813a86df523c1ec83cd1ec50c3e7ad83d121790afea3091530a7505e6555906102f10aae2d485ab03e3222c64f41d18d224ac43378cdc82733c5c1fb83fd00160bd409c85e9084602cc0f841398152152403d85e91f4e02cc10f802926ed002e09c85a90b5616742f4800b038215bc0e882ab23ca0bd41fb83071d9a1ee498a8b7919361d4c65042ab8b520c1c0e8800b0ade04e42d5859d1d9a06940078241057e05e418742418c4609049b741d1827216a40e880a907ee3c5c1558307034a1eec15fd0e51eda3e320e8c00b0ade16a42d5859d1d9a17a40e891e505ea0fdc059842303ce07c68b7862e83cf1ee464f41d1801616ac2b781390b3a3b342d481d10606079c3dc8b8919c6314448e8cda83cf16ac1068621082e11145ae936f10961c5c46541d1827216a42d581150bd2395c14082a9063a1a8c2e6924d0c5e232c403400b8bd250a400585a90b56454c445859d1d9a0c1c0e7cb77193d00be0e881cf005d078e1808685061504e609c848d03c616ac215842122963edc2158537100d078e09c85490b56123421584210bd215c4479851d03c6032c6d641e3900e3eda09cc72500f617a433383f9005a00ac1bd8389070e16ac2b881390b5210849a8943309b214748c383ef03c62fb48b993dc83c71a8415f86630da230fa09cc5e90ae2) (ReplayFast.packedGroup 6 0x2e6068803b207e3dbc019907b01a6009c87590e906ee102c02c80730e320f14509862121e20364877818d12da2ef43948731034639bc3d883ed077216cc3e485f31df602fc05c90df1fd2091411040d98c3e023a068d07b090643a204ac7ad0f6245f438282f32849023e29b8d3e810700ec81f871927ce3dba030c75f1cde39341c984c10ab605742924039807640fc06880d30e99009e04190ef00c23fa41f38e811d0a3dbc01c80e3017e43b486f80271b4e43a41e8808f02fa05ec315408f88fe00ec81f8719128a043c873846b053e2582041c421007640fc041909901aa01847f487190c3e039487380d90122023c0ab801b1ede262417683f70e3e02542608c8c81b300ec81f80e521ce0104041909901aa01bc0308fe90e32187c11480e70036011c9c78f6f215e16cc029821704ce086c86e81a7042a1d6c95486e9294a0dc406c90ec81cf03948738ecb084200ec81f8083213203540308fe90e32187c7408e852456055c4c4871f025605f40739295029650c42608145030a061c83d90e505d6049a073c3211d020082072c0611fd2187c7408e0b292a511c3018e3481c73dbc06080388107187c0308fe9010648ac00b814c810701840b38fe880c301ec01d903f0e323dbc05c806121d20f444c680e3213205641768083001a021487340e387ce039487784e1089e0f9c07290ef09c23dbc03090e907a2108405c90ed001a055c9d7852301ce41ea030c3e701ca43bc7b7838100c2038a073c7190a5a039c87784e11e3600ac59040e7880a2e5c99540e59ede02e401cd0eb007640fc7b780330e3200e440590ec807300ec81f8f6f00661c6430f8417007211141e280690dfa1e9c39387b512f241ec1f1841721ce258487492a30b6601ec30f8db704ce1814878841502aa17e206cc02721d100e67b78039007640fc019871921ce0f5c03486fd0f4e25840c090e8807300e4316891080730f8c01d861f009e15bc21d8039073e52bc4cd87d908ed00e62228501073d003687680bd007640fc01c871901b2439c1e9846b209a164c385800d02050366876803b207e00e406c90eb080620143a840d9a1da00ec81f80390e3203648778531080e36747b740d981b201841bc8f6f01c701ec38c898d22be039c260808321310366876803b207e00e487483cd080a1d42041c03b207e056406a86fd0dfe04ac9438145007640fc0ac861f0312061c87790e5084232ec4a18082810b13048a94045a94a16d45d4403b8df204448748e811d0a00ec01580e301ca011487684190c6501167b7803b022243a406c90e71d023a140228409010a43c201dc0d921ce00ec01ec3d71edd00ee01e80030c3e047c877853721da3dbc01d87e0823f047c84c80030a5a1c642408dd90e6245f43c88703097211847b7803d0e3226346f78fe8823f036401e8b631d9e0432088c0d921ce00f4001852d0e320f2408884610a0211d407292d320f6120ca2c87cd0f4e1c9c5cb8223023e43bc31f90ea8223044487683ab00064b4c83d81430a6e26520a1c03d01b2439c1e480030a5a1c642418da30f5a45f43b4811f097e426408780e1239d044606c90e7080a01147b740d981b243a47b783d1028643b47b7803d128a3fa406c90e9009a1c644c686fd0e061c9c3b4817508c2044406f80e120f64264241811e82eb000c296871928b21be20a1c0d921d200f438c861f079a050c3e192a91b563fa44c68f6e8287036487483cd080a3dbc001852d018210ba06ccf6f01b21c0487640d981b23fa401dc71907b22634382878f0dfe4a1c05c80030a5a10bc204840321e243ac03d803b0e2e437a06cc61f007a36aa022c0030a5a1c643fa403d9d0a3a04001803d1fd2187c022824a810743743f890de807b00f48738157000605940ca90990df21c640c280830a6e43bc6ec87292446519426084cb22a643aa041cf6f0172014c03690ed01b2020c202840321d243ac1ef86ea81b33dbc05c87071e15020e0c287190e4e04ac3e787370286099c19682cb068a439201ec03d01723dba01ec6f902ea120c24090e921de059484c80d9030a10940018195007a140c0ab87191d023a0c041870b0e0e494c0958737028a050c260915f0a5605dc875929113ee131c2ed880e830310f43754175807a055c386871922fa047c0b29098819f263405c880080071fe40ab80030f7e0f1438c80cf1fd218b47b790df0f761d52067c7f90006011478081811d023a1412c4003819e05d4873804d1e2a41ec876880321de1efc1e28719102a43a42418f6f0f8a000c8be811f2132138487581dd097920560ba90e707be1efa401c0cf100641ec06f817517aa439a401c481100643b23fad4a50e0a1e3c3fa48038a621c6451e41758c3e43b47b7817503351f866d58fe882eb1c640ab81750fc11fe6067810c8fc336cc7f447bf8bfa033e38c87e121da033c4028a0f0f7e43a43fc83790fc243b406785311ad643ba3fccf6f0fc243b406787bf21d2439c76788030e325294382878f17521fe2402c3d91edd1f1638c800322fa047c5b190988f7f1f8487683cd019e201464940cf8fc243b43df90e71d9e1f1406790e88f8b1c647b794a50e0a1e3c4018ba922be43aa067c7bf0fc2033a3dfc3c50fc243b4230839507be3dbc87484bd100a1c644c687030ed21bf439387c5097243ac29890ef25a6))) (q (ReplayFast.packedGroup 6 0x377c2d480570db623bc8f281e32302003c0f3405780ae002c29680070ade2f9c31185e90b3a51246d380271d7a093c43b4057801614b4003856f0b562f9c31185e90b3a51246d380271d7a093c2d4851d0b963b3c7fd87c1003e224c05b8c9e804f1a940a092171cb617dc09e80db0a5e16ec9a88713012e01c405e80570865002e2d4800a802714e429b843b08b63f62005c00b1916009c00580cb00fe066400585ab0cce004c0bf8ffb02ee1b6c32980d280ff188c00540278b56009c005836306d202440ca85e90cce08343608723007e042c4db8c9f20ae0f64792402780160d8c1b486670bd20654065859d0ae2512432b86510c4603c439191590dc201fc08689b720a234a2005c00b0156222c01340ab800e17a4333836106ce32cc048862f01ce185c75e40918cce17a4659843b0a721702013c5ab001606542ce8d21000e17a43338111004e18bc21d85370a7208341a5835d286638444889197012215e42b4873314d6019ca48409fa576432a048d107219a080c7cb407d8be21332013c027051a2442013c00b000e167408880ab19c216ac073861b085206542138197041a0d2c0488125122207d400c802902124b3c04f8027142a01f458640ab815602b430d4111832e044473a860f0c1a08c445b89a282231a842f486670c5e1bec29c835c801716ac2f4800b0c5e14dc088811506161b7c710828b122104462f4800b1c560662005c88b0b3a002c306860f0d42001c0888503126a34bc48488c5133e0e1c49141118b3a002c307830b0222153453841118b3a16ac41c819908860c2c0e7400b8b56001c2f481151eb20662003c11f0016001c98c85a9065d001e08f80070222501208fc00b0b5216ac2a485e90ae20e7443a4111801615242d485ab20b221d2005c00b0555040e2d481f0813f096c4d481ad144e01f40338ea7058a2cda005c549000e277c8fe85e901d2040c00594711976027c9b740e98a7214d4002862e8017001c2a489df23fa199c13c810328e214ec310936f01d238e40058d5509ce43f471981b111c5002e3108e9700164dba074c59d020614ec310936f232e3a5c2d585e9109604e4425936f1aaa214c1d080e8820716a400385ab0b3a15244ef83c123fa17a429b897706162dda074c549236a15c2005c5490bd23f9c1fb8571048e3c5a003c5ab000e0aa4311800b27024dba005d2b505523c5c2a486a30bd2199c00588e30a0237b2003d2b50a9217a49e786a3000e188c9b7800b0ae20dec1d087230486469a005c62326de09048da400780324ad42a485e9279e199c00586231f964dbc12180070242112c074400b8a9217a42b882411f95001e2ce85a9002e006495a85490bd24f3c3338007073a09443118fcb26de090c090894d27ba002a074c5490bd20fdc4798f17048215c2073c5350009039658d85f11631038e984883f0af5036699981c7169903565628ac3294629f2068c2811cc101160e580448183070477640bf83d2003204cc02500f2005403d81db0bce175a04acf970402441a049d2431f2d020e15485eb063a21743448bed06a60a943b0406987be479a030c3d707b242ec8ab90c0808b071c4e2403f8a06043a01ec93500771474052828f0db900e6a5b94ad2741009e817904904063c92006c7191ede00e41e2803b207e00cc006803d21ce0f7487680c100d21c143c78027287e43aa01ec039078a00ec81f8f6f0066003401390eb0e3211ac3fb83e121d900e6006861f007e46041c1804521da00e403090ef0a6e03440cd4039807200f48734061808a43b4006803f2302006c01d903f1ede1c647408e8500c24f9c4c680bf1fd2437c6fc8f01101a094c04940619926009c875840d0072439c1b9803b207e3dbc01987190dfa1bfc3d0875f07260fac2ad851102ba285a022c02721d600e48738373007640fc7b780330e3203041ea94a5008a427437e86ff0a5a156c3d0806102ba39346e790ee807f00e48738f6f001a009c87587190832109487690ef07aa52940228c930dfa14245cd4039801a0de48c0904123ce3a047428039007e03a43b5403f801a10948778f6f0e0243b406090f1080215cc029802721d601cc38c907b031a020c01f90df04de063c4428fdb21ca1b0c165834c81073dbc06090f1004e43ac03990dd0f9209d439788da807f43c4006842521de3dbc060857300a6009c87580730c3e00fc0c790e4807f02cc1b18ddf1efe090c122887b129900367b7800d07a243a2006c03b207e00cc041803f001a009c87590e906ee016403987191d023a140ee822301323fa43d881670e0a42649f380d5017e1b9486f81c3101a42bc02382548107284c876808301823dba041c02721d6003487482230f621c14041403f812a4a9406c80951d023a1401f40d98c3e066a006c61f001a066c00680951d023a14952803f83ae00ec8a78027207e1c6430f8199254a39048e29099296226dc01f8a2d027e3d22006c095001a005c967400d812a00ec7408e85001a4a940eb89ad01a74f0c43a40d180764f0c2fe400da1d211fc87780951d023a1400680d1254a39040eb89a30f061f8a068d0e908fe43bc006861f034100360ab809500763a0474285030a6e4a94967800d07ca075c0158fe908ee3ce41d340b988521b5ca054095a0f643a401390eb007640fc38c8f6f0066034405c80950445) (q (ReplayFast.packedGroup 6 0x28b451a869d083a22f42ee8596809b0fc406b868f1d9e0e34026805d0076284433687e9048101367678399009a3cbc01d89c91d5e03cc12292b10946206c47b89ec809b3b3c1ca8eaf0dda03841c6804d01e6115480e866901ae1a942cd88651b8615443f787ab0ef2208411e916313cd08f601d8d2281af035c51a42239ac6128c52e40d79d5e3b3c3768165108d02ee1f88223047a00ec7578ecf01e602ec06b86911036472c1218007048a128c8b189e2848b4b4460d424393920e6450840d78cda4c7c5058547139102ee11e8ecf071a3abc07986ab0b3622cc121905b01ae088c11e8455203a1a947a38d6719262da405d4243894619c477589e2847b1c542cd823d0446035c3558245094624f467e854104860e3445987e919f619b44978d00848f328c21b4245944a286c2a086710fd20e34121cec501e60b3a11ec23d0446001c790423d847a4f346a984951a7108f61118f2d08d213c413587e881af08f43fd823d0946035a120c007136508f64238223047a001c54f423d844600ec355810f1e463b840e092348447088c1e78a1e844712d413e4051846a29d4111812f00a108d61588ead04060804814422394ea3e7a110c5871ad64baa10bc1fd1ec1085607e8638841317ac0ea41f1a58e2ff20f3c29900ce0824228878483c70acc404888e83bb17841c540bb8a0219a434580ba83b703cc31d41d78a7e3e840e588cc8387072c51f41b18f2a11f20d6c2ff0419063e4de86650ab6063c28081ad0752281c32c8475264a07840e585b6835b14042ad85a30cca17ac5048f7716b61fac32986590cba198422b86950e760c040e581a70c5a188417a85d1035a07b43f2879525a60bec00c825b1372506c17e41ad8ab6266c5e7894504b60edc11341a78cca0dbc5e78a8a831f19940c783a90ab628247a0839f0b7d06860f083be831f28240e5855b073e3d0408685a3031e40cc0f08f2907b20f4482f87d720b9063e2d18a091e820ed444d89e5134e0e3c27c8101031b072c164827307221dda0c4d15118661ab414981c10f1a2d3c12e41878a26072c6de4185809a086408493250ace4fd20adc5010cb21a94769914f057e0bec04d40cf8c96056a018c031019d06068ff8a9c81130c8404441598ca205620bfcd7b0ac905f63348dc682f700ec4b2408f819a023a0bcc18528c905d634d846482b7196464041598c920be20aac4fb0d9d052e0598edc828f178c4a4414589ee08cc11a933a82871a8c352814711a105060e0851482730ca42bf412b8f364722092c2ff02b504866778f5c81770aec3314041839a15042ef82b5041e4b1c9248e4b0eea1dbc02084870f7a4a7446a823d0b86171463e80bb02b209ec207818724f104561079163078e20dc3b741139dee22849704111838e23849a941058382043a061c1cb0532163450240a5864a092201ec76f22861dd43d58ba714a2275c0828a3e807732c443e851d09f60294061819302ca510c274865300760b9c01e40c38a3a029408986a8814b02943ac8601014a21f428e89930f010296088851d014a1a0419d40a58222145c00780070a3a13ec29686a51a42048409580a5024a194c32284e52886512c5dc913b068a02cc1458199022a0c140ab8169001a104c572857726b648b4061912120024474455868c82570484088881e824b044428b800f0a3a13ec35280a50ca61914272944328963b947718bb922760d140598305033204541d482950de62cda090c1110a2e21f428e84fb0dba1b7c329860d0c1e1394a2189351e4d047e4db81c510b504560b38f66822321f428e811118d6065c5cf80b48223147427d81950cf2105c29d410b839635da082c9ed141a2982078ca1b13ee27449988a291eaa16344de40e7884a39fa06dd2c1264902dea5480b681a745941b09170817b0c7c08240b7816e0e6405e8669016e1a848b2856b20c102f6003805c816f11f423a87950cba17a446440ab8732140449d804b0f2902462ae86ac80ff16a47fd4057a58e2fda011c1010c71004e2dc924e80172fb44724007800e17a400985390a6a001431785031bc1001e00985390bd214d4002862f0016140c28085ab0ade16a4003931706c60dac08686df0046327c4db9052804714042768a11195632e2009c00b0b3a001c0118195032e23e43a580571d7a0d9c08885e9000e008c2d5800b032e065447c8057069647943338e37029a3af41b385a90ade1674009807f077a02440088874812306540558179012102ae3dc80919b1a22743b88ca080ff008c2f4874b08760cac31740578d4a395c04d4013801616ac01191e50b521674690874b0bd215bc00380130a7618bca0485ef1b7e2fcc66f8b0d004f15141fc40138046065433385e90b56002c71b814d000e16a49ac91e5032e23e42b7859d038210ec02b87d70026026c0bc889d18662fca011c6670bd2008c03f800b0b56009c02b809b22ba15bc2d4832302ee3b1443a40578876001ca194027804601fc02b802680ff16a40058817105a05fa02bc00716ba4ab443987dd0025009e333809b0752008c2218198804716a42f480270c5e0c2c2d580230b52002c2b787b91df9009e005856f0b3a16a400385e90a5a2f9c31194491b4e009c75e824f1bbe015c36f8ffb1bc1015e005852d000e15bc2d58be70c4617a42ce94491b4e009c75e824f0a4e) (ReplayFast.packedGroup 6 0xefc2ff81f7033e07a42598baa833f324c33280e10b761a4c0c2415b80ce12cc5d581e91e3e050662481f881b7324c0338cfb00fa471406d810d095a2e7433e81e903c63c7c53989f90662302206dccfb238a036c0a08ad1038e0b240038775261e2eb20a0c501238a0b8c5d8815b05921dd43d591d90281056e28091c5039605065d6815b0695036e8e280030a0233ec1b080db0286073a06dc2b31926019c0f491ef000e02ea03ec07d0b4633ea05ec54f0b0e457c2e840bb839602ea03ec5af00fa067c8e28573005a07dc64991e728e633d40f48b8e80fb000c8e2807d19260c7c33281eb1e223aec0a0839f017a1a4c06d419f8ae6324c03e83bf033e07ae28285030bf9067e18f86651e223aec0a0839f264a02f20a0cae50f8101f600191c506c2050a031d47319e9000e0cf86950ca6247c8b291c50b5e16a403185fd08f211d4767895b0fca086435f8525077e04a448880030c5a2ddc286406380c6072c2d4819f00fa1a543278653032a3b4c0a0810d03aa40ba031c5a90b5e32640cf806300fa1a543278653123e07b40ca8ed3028204340f5947320a507b62d485af193247140f68bad0942275a0f6c5af033e018c34a8653123e47140f4800d0bfa04a435f8474833f16a40cf85af1932247c8f391c522ca018c34a864f03d605040d281cf1c3a1ffa0f5c1d503d628fc9de8b3283d707541d784a1008a43120e7c31d2955067e031853f071a01f413940e19ab20f5c1e890f2813f0efc1e0802d1511018e2d486950ca603840cf809f00fa247c8b291c500c608a40ea81cf1796365406c82b30bc2398c8ba41cf857a346204fc4ed08ea114a031c0e100fa247c8b291c500c62ebc5e58bc717822b540e58b61058e1dbc8a189310e55018e070807d0d2a19ac328891f22ca07ac0e591af24d220ec3ba876f0f564a748ec809f1b1e2d0c6c58bfd066231f410588af00c5027e48f916503da127453281eb039601f48d7883b03da12440cf80e1123e1a5439589ef064a06940ea8b27039e027a0f6c91f19f507ae070891f1ac2361424c85af1931073e767916a833f038403e891f238a0e340cf85af0b52073c0f58b3509322c220f5c19f0b52471448f807d01c20e340e785af226a326424c8d60839f2f046c28b4305660734870419f8b52067c2d7839e833f03848b291c5033e0b8c28287ff0349067e0cf80e1123e45942d785eb034a0aa4403940c8007000c86581ff1f29067e07086950c9e1dfc8c140e18d2a194c0708501032a16bc2d48b5a8283199439d85eb055203a2070c195021a247c8e292a501c101f60a0807d123e33b407e8a22828301f434a80f30ca6247c8e284790b5e16a49fc812701c307ac511407d81c2247c8b291c500fa067c0a08d3503d20034094831f039d0506070869501e6194c48f91c50281067e070869501e6194c48f91c50282067c0ab807d01c2247c8b291c503da07a4006848f0d8a1e4c8ff81f7241e04a400c802904220c74268882b13c22cb418d820f1a9107b60cf815700fa038448f91c5017e073e24786c50f2647fc0fb920f025200640148211063a20ac4f081cf0be2446c266833115c1073e542846306623ffa0cfc07d0d2a03cc329891f238a073c0f68223091e1b143c981f7241e04a400c80290422067c18e882b13c211dc5378aad0be21bca111c0bf01c107b6070891f238a0c7c09480be839f01f434a80f30ca645940e78195278633a424e8a38839f01f4070869501e6194c48f9165238a2ac40a0c47703d21afc00681298f26483c1b6407da2ca118403e80fd039e04a40a041cfa2ca291a0a0c0fd00fa45942488a58825306541d8407d8252065423080e10d2a193c48f91c50cca040407e81e9001a123c362879323fe07dc9078019005208440cf836d13c2461441589b500fa0a8a094c4610b5e17f2070c5a90b5e03cc34a8653238a038423c93f9024e07ac4e840e1a38a2e348e280fd13a616bc8e2849316f1028e6b28c1b065231ca017c0cb0d7a1acc6fe831d076e067435f866901c2073c0f6914f0ca6198422b8459044614ec0cc8339259e028c094802f02821b5470b4141a29e1164967831d0d7a1acc6fe800f060205040f58a6714be528c4ed4223863a067435f8222839f032c35e86b31bfa0c740ce80070fc9038635e86b31bfa211a065c6bd0d6637f418e83b7194a032c80e8cd1126e096c757822700521fca065c1cf01c21af43598dfd063a0edc35f81990362032c00c8ab2839f1af43598dfd063a067435f81cf044714dc51b41db8c5a096a0e7c0e10d7a1acc6fe831d039e0664065825b23e616bca1d41cf863a1af43598dfd01c232940ce810f0cd226740e78ad901d60ce40cc86810196061412d91f300a20abc50d41cf8d7a1acc6fe831d039e05068b2833881c31af43598dfd063a2d9a06bc00703a902ee0e38b32809b035c0ed8007009a038406b80bb139205043b8404d81ae01340edd00b1e5d013606b824101ae038400381410d3602ec02681050a2905061dd84a319f101360a080070d42038434d80d7009a02ec0ca8dfd001e176c4d08e431f1625d41234141800e038434d80d701764b2c0a0810f134219c46628f8b12ea24ba070c0d714aa001c11140d781ae03842518a2481c333f406bc0d716e6279a06bc5dd009a02ec8bb838d03b607b2026c04d0176))))) (q (q (q (ReplayFast.packedGroup 6 0xce2f38557043a00ca01cc6bb03b2098a019c5d3182a175a015c6ad22ea1de415a82c9038e2baa00bc04f07c9000e7068e0f0d8100062d7805b0bfa016c00b8003238a1994015831f0a0a0004767895b1d8a111c32c80f30b520d849db8c2d0b461dfc2d78279033e04bc0a740018056471400b92a50002167c2b5806903da3c0a000d1c500060004247808d289a1a4c1c6802b002e4a9402d80330b4e0f7c1ca81b914e607dc0fc879303da06ec0598f0317ea14a483585db10ae00e40e5833316d6080c6dd403980720144271849d17f9014624e942280674714000899b02a500062d180010056471400b92a500d207b459882ae800300ac2828001006615bc23a4033800200ac32c856d1e05000601581d50002256c32c877e8003000c8e881e103aa481c01591c5002e0c7c28292a50cca013c0ec83a3036606d434983df17ea07b40008257030500ae019802b007b013c2b781e10b5e0e8a01cc9e3007a4b1a015c0030d2616a48e2801700b600cc02885af00562af433287e508fa11e459186b10cc2460c0698039070a143481280f7151901462d780030066016c3328a090b521f9423e84790d621a4c3308039a306201c58040338056016c00b91c50072018c02880b1157a2924230847d08f21aec32e88d30ae2036c81d8f6920ee4344019848307ae4354504915f07c243643fb90da80a3018c001805b238a02c423c88d300a2312404f40b1800617fc10c8017238a241402d836b1892460c0ad81f30b4e0f0c157406380060dac031408da41e1cb42cf85a71335018e03185a3238a016c0a0406380b6005c8e292a523062f3415740398056005c00191c50cca1a048b892eb254a0d7c24782af0d42039c2c380388057199400180630d761ac402d84fd231200aa031c0030cca018c32c80b100b6018c22a935d0a4a115c8e280b7115207cc04685ff08f902de031845708b2196407c81cf016d03e600b80c7238a4a9415740c783c635aa046c017238a4a9404682af14e6167c2d38619133607ca05bc1d525de15bc23e408d87be35aa031c00300c6005c8e292a508ea2c1c23b8219021217fc04686ed09d60b8c2108e37016e031c5ad899d148a0aba063c5a703c607dc15740b78cca0d9413c408d88ee11d402d866522d6149435085af0309018e70c8b0724f611da02dc00300b6140400b91c51e561994031853b03d60d9c5724063832a000c02d85010b5e005c8e28f2b06c20dac1b38143131e02342cf85e51b060d4405b8063055d02de53981f9016636c4295408d80b614048e285af00060dac0ca80171e5619945ad845708aa35ac046835903aa14ac15780b3013f168c0fc408d86c2050c39d405b832a471495285a30b5e005c8e2805b013e479ca39808d14120f2c67a408d821a128407c405b8b5e005c02d8a230942125c654405b800616bc00b91c503da016c50480b7075e4e144e881f703d23dd42a5836b121d016e00b800300b607b4332836722ba018c001810d0b5e016c1b5808d002e4714028944d0302182415188bb000e06aa05bc0030b5e47143328a090d2627440f480e10f2629cca0187a313c6111c34f8331125a001c530408d800604348e2881701922514915801903ee014450480e103d2274202dc003021a16bc00b91c50236031c3e0805b06d6023405b83b2818f4e1471a81f7018e152c157411b800604342d78017238a046c9c281f7041228241d7854b06d6242a104c0030a96014208dc003021a16bc00b91c50412046c3e0805106d651340c08609041d046e0868017238a47fc3e0811b14da125c5bd420f892e2bfa104c5af0f82282208dc631076a07a408d907f20fa3f3474490808357072c0228497035507b62ba84830be907ae32384810ae9078e2d38d9e833f01140e384a115f9056e00b8003238a0dac624918303e6460415741538b4607da0a7c14f094227520a7ca09093a2e02097c67f056649a43ba876f0f561dec378812f029e47646c5849d14c5053e52d849d1b0904be159867f03d239e42a282db0236297200bc5a3002d01461b58050802f16bc00b41278396071c58b411d891a278a06dc1cb144102de11a81f703f2060400c8cca80fb20cc13240638ada0822015c36722b1005e8e28c9319f6036c4e9867d03d2005c0f1802b00fa479c031407da38a036c4e98cfb0cfa07a400b81e30056324c03e80e08057274c539802a80fb036c03e91c513a6005c44787750f6e1eac67d867d03d2078c1c68dd7147e02dc5398a45148e0dd452140b7a38a274c64980b71e3e0f4482140b7821a11cc05b802b8056291a00bc0db00fa26bc07981011456005c1df91e7129d005e001807d1926036c4d780f3020228ac7578cfb238a274c0f4868f024e047400b8361254a113c718812f1de250943988791097614b40cd412f80060d9c1b091c50cca07dc0fc802d01663124a0a850115c904768e289d3192631d45398793148e0474015c33113c5005e4d780f3020228ac7578153029e005c01585a90ec9049e05381f9019a31d206dcc9319f601f48e2806701b6056c0f480f3000647143328361033e1b140fb91ff03f2483c014802d01660534093941515420d9c62486932806117c4c780f3025e1d5c7cf8f331e6a08ac18885eb15c5067e09792a51e6d056e07b8a7a81b7324c67d807d0006471406d815b0432) (ReplayFast.packedGroup 6 0x113443f407381b601ac4aa806f00e601b408c811712dd0466279806f00e6391439f874323561e7473484d280d703e4010811900d6046c44a84f11119046e27984f912b901ae035895501b61a0408c84ed098a141c07c80210236220427988fa8237008403780731d2a3a843c580f30f8e453c22384d7025e225208cc95501b61a0407c802100d601bc03981190a021314283811b0fb6134c44a88fb1d4204be07b8862823700843a2878d1d2a01bc036815f11010466037807302361cfc8d5929d023203e4096ce9511f5046e010806f00da057c4468845092e224208cce3b09aa11344ac40db81b6008444f80f9132201bc039806d1302045e22687d281f3036c08b80f91219045e07c803b17fa03e447a849d13c503e601080f91d42045c44680fd108903e607c81179d5e03cc75040f9822e01bc0368119007603e4674411981b601bc03680f912c5045e94b8e4481f3058474a40db81b603e40378071022e391439f929d063223b208bc021110d03e6084891311da01bc038832906321e1c8d18021110e254c07c800710d103e6871886e81b70424489402192aa042408d80f901b600840378071022e046418c87490f32501a08cc06f00e24da446341178042228c03680710532071c11d878481f3008445280f911cd03be3a48e9481b7008434080db26e603bc08b92eb1b3604642e68fb4823324dc4a3411781de036c010868100de01c408b81191c9e34f48508f4d1ea2251c30789f100e201bc84f86a10cca168ca358201212d0466077802101b6045c08c86d726e61a04350852309fe50c4566866500de01c4331812d05ba4282096c07100de429ca568337212e237c4a5944b0aee428a08cc0db004203bc08b86d700e201bc85381190ec6174a08cc06f00e2153c2ab894b2896428c2bb940f212d045e9b986810cca3ed42e68f5109ba37fa077c0db0d02008433280ef1f6a17349758f5109be37fa077c0db022e03bc07693730d021a84332806d00e245c49758d9b068a409c7f782dd0cc6172422e8169133103be06d811701da1af49b986810d421994036807122e2366c1a28fef05ba236448140db8d42008433280db01de0464010868100de01cc03890a51f6a0a1c0968763037d04b6039806f00e2429401086810c023ed208cc0210d0201bc0398071023242947278fb48233008406d81178d421994077c17102e61d8c36040db8d021994039806d00e23fd408b8fb501b645c47a884df0b8e1c6c32d40db8d0201b403980711fea3ed408b86651bfe0a1c26f86011bf50086332807300da01c401080db029e04647fa8117025a45c49758d9b23c23bfc01480ef1d92089a096c02100da01cc08c811701b647ec7ea814f2022045c03680731bea0c84a55816f149204b478c4119829e036c010866500da046405993730846107c1a48153030647ec0978eff204e1a8c2e786630d0a1a0c0ad894b0d8a05e40a04119829e036c010866500da01c40c08de5128e054c08c86811dfe2a5a08cc06d00e2476c7f8807100da251c8fd8fcf1fee457c6b9848b0231054e010894700da01c46f2814f01b60c8433292eb02a648341a38eff10221a142af415380da00840388ff9029e4bac7fb80db02a63fc20c0c14f01b60084036909b25d606143428683068e252ca2586c5030605048fd8180830b053c06d909b25d6199474781831dfe409c09786a31465060e0a792eb01b60084037806d1fc23f8c0a98fdc8303056c0bcc11900da054c807848b1fad056e0369009200e3f4c245896f1302142c4b441538d8e04644cb85091321053e06d8021275245ac332807300da37d408b91e11dfe137c01486630a4601b403980711fea02cc21484250aa6252c70d81f51fd5046648c8981065223d2010c1191c7a008427f8eba8043053c08c8e3d06421994037807300e2054c2828dfd004209349ba90a482a724e449f806f00e638ec3ed878d02a33a54476414f864217ac7a981191c7a1dfc0378073029e24344c889631c761f6c3c68e94829f0c842f58f53023238f43bf814f127e01bc0398e530fb61e340a88e9511cd054603780731ca61f6c3c68071063223c42548850829f01bc0398071123626145fe8ce9235a0c620a1c78d107904660b986650c06046208dc5030236269408cc1191d7505067f690150aee4032097d27523c10466039806d00e21a9471e812f1bca04646fa412fa44e38f208dc5af02360504281812f028603e447a84a111d5050e035806f00e622c44518e951d421e2c07987c71d5e453c45a86531ce23a4428384c5118d046e0a080fd1d42228c003811a828301b4038884910a23a543c4848711aa001c437412f80de01c4456936911e1046e036807101fa08fc7508900823349d48f141098002255207cce95056a1e1c8d1935281b713fc3528eba81a7036c06980fb01cf126c25189fe81b703ec62b80d39172034c06d80e701e3126c5fe40e7a56e20643bd881b0a7e19bc2cd86a30b6607140ab82c101ce054456740e78e920c9c89e93452482165415c81a9089a0fec0bc40d381a6036e67b84b51435034e33886911032450c40d88b9038a03ec0328c01172a344408c80f0816f0cf405a40b1855217ac653409f80660762028c01500a102361b78c7503fa07fc53c890a80c70c1c42f405ba5ba0992019c02d0065014601291fd0071)) (q (ReplayFast.packedGroup 6 0x178c64e807315fa07349fe8be2810f000477e40738d7a3bf435786bb295501c69aa8c9880c70ad40ba40518dd620d42a787a8804713e4011403f820a4b1a01cc8b9007e00e40318055103601445f68039168e001c19082b71269018e5a3803b002a01c43008e4f0bc61b647d88bb90c39014601d80510dea23f437b874680a32fb401c8b47126a00fe08780d7024600ec01c80711c9e2d1c42786010db21b5402f80a7197500e601c803f003a00ec34486c300a212ac24a80a50d3a13c4031807305822c42039c49516662eb47de938a80c700e401f849500a2018c00e86890c8a44640e28ab5175a306c0808bdc80730074003803880c7021c039801d0d4219141d486810d1201c401d86871a42014403193611a7600fc97a876f25320352043c6810d1201c43438d2100a2018c00e803b26c234ec140891500e71a043448071007e2ecc24b8a2680e300540074051800e007201fc01d000e007401d86810d121a1c01f8d211a762e940288d44807f1a2400a800f003a191401f81c50a06180c03882c1197101c600e8689002a003c0e285030c8a180c4bf803b0cd61b0c1e280a50d221a7440d89a123964b8c2d0403f8d120054007801d007619147908ba11a6e1a74557938b038225fc01f8603021d018e29f85451b2d00e601c86811a3900e601c86810d0e34840288063089233c2031c68119fd014649686a703ad00e634080da803b1a040db401b8b12489200ac88b06b601cc18f801d00e201342f380990682005432881e50da6174402882f51c4e105c150801b010e20cc4a04015823601cc02685e700e202640a5831f003a1a3c0198063002a00e48f8407182be00740568ea5015a01cc08d8191063e01c41b68135030501c61b580708133046c347830700e60c7c1b6809901e902b608d8073032202b411889f2815b01cc0c880ad03072f9498b4181a40e03d20afc19500e7057c087801d00e601348e88f048163293c0f84099863a0d8c1b591d100e23682039cb6d00e61c94118860710f61864343801d021e219c1ad921d063a17ac15493171b1202c2039c76d16d90076445801d030202640a480730da21c740874073803a026480e8073111600ec91280fb009a4a2476783e31f6d0266445803b0132020c07d8ac8830306440c0831f087e0074290868f13e602d45f68b0483030c7c21f807300390266445835a803b013400e8191013214cc4f986130dbd02661f9895f0c8500760268c53009a1944445810f0d1e026400e8601085625ac1a082d9228905e6445815e82e74b6c9638b5882e319ec4e5416f8b5601720b5ce9f28f205a600c922b00b50456789820680c307340304041808204520b0cbed0d1202d40b5885d0a4d04ae00385ab0b52017202ac0550d2219c49588d0080ab048c02a86910cde19c4958804d06a615f42d28d6880ab05849b286910cd601347278325109e16ac2d28c4d1f1618f47db81cb00aa04aa0b0d2b112f9048e3448b47009a18042f1884f1c9e048c4a18e2a82bf07540874055a346207442c4021804201520aec0210dc5056e01086ee82a710a441341518a3e18720a7c1c72859050e1548cbb0bd61f420a0c14318f901862f085908017156c00581d50b46072c03086c30002002ca1b80a5028218941b741418d8602941e28aa680c3002c36181cb00c202940a0855b03aa168c00083c5154e053c2508067018631ba0a7c9fd14760a641d790bc8283002c36180a5078a270a030c5a30002002c36180a50ab631ec59d81cd03aa030c14c8061061d032e33d81dc8017002c3618141014a156c2d1817b0d420f1455387c103a22f3c0658d0e828300049db800b22ca0c0416e85a30d8602941e286a10ab62a9c0e581a680eb3f449c882268017459436180a50ab6000418083c500161884975400b954a002c03c807523a2076a097c001202503e617f833f01f104b625084b31a9904a600093a2822f0b2435587750f564aca052cd0d014a045c0ae81198b5e342a08bc5ab0b52331a052c68f022e0464094859d198619bc09692b710321dec0418b7f056607a405282d6825b04642ce8cc30cde2c0c348881b038e472c9638be88253045c2d58119823204a408dc11b01e904a607d8a4b096a35c208cc195021e001c08c80fb0237020c0ea4119800e353c08c84951a6d046600386a10cd214043a94117992a045c4458d04822f31645fd82b5022e034c3448bed0232213c7278555064a313410583151f6d04661418f7c822f09ac14241098d22206c8e592c717f503e634085bd11861852077c1e91f46072c2cc409d813a08bc1198e9a813b39641168e5c80e7148443c40718d120db411882ad0d0e1a243408129001a0694038807303d21a0404e80db8d122e6204ec6870d120694340807109361a1c3448129034a1a040388073001a07a45c940738d021a243438d2101f61a1c3408d210936127c66685ab1b0901c609480711a422cd404e8bae80e3003403980fb00e207a45d584b113d101ce05f8bb280e302fc5d6406f800e3c3a020c041004301cc01080db10361a44338806f00e223d407c897280e701cc077802081f3072c92440ef8b3a4adc4a540db8e920542039c8ed01de206a036c10d0cd2519a035c1cb05910086010888700d603e403689851c8a1cfc94e812c80db0424035806f00da01cc48d89190a12) (q (ReplayFast.packedGroup 6 0x25ac10586c5044a003449080870f0e022489e8bfa8113002c01b8d0d1a1600e47aa803515e1021e9968d0a80a7342c01a8673025631e46128327189500de5fd8d0b167e316401ac035006e342c00980fb00aa206c2ad80151a1a002c07a809f038202248d791cd075900de685801301f6015440d851301ea07048ec8d08806b342c218801280430e3c00f400b943a0084005801f00a6021c01b810f038202ac01a8ab925fe015201bc087004200dc02940879536014c0e280551036472c07b81050591014e0058119003d002e00584b71a15013e03380c2806f001c2578d36801716a401b804f004214046528a370a56002c2508d4e809f12b46734021953628740298d0d009e03dc3b38bfd00420206259801e804316bc01040738b5e007a029c0210b521b0c00580a51ae212cc52540218042013e01b8c588043340c68580210936305a010c2b500a6070496391cb0f32013c9638779104601540104053821e014c96391cb0f320ad4027cabb0256501c6198d770ee634342ee8325064e36040278e4e80a7043c095810a809f1a245dd40378002342c00a8d0d0cda0414084401b85fe268c00d80f8806b07141668bb68043043c0e08aaf1721004e0958d0480130f4c00f40038c8a008400180090c421b6a004c0d70041000e04e8009004210f43f684410836004c00186b70cce192432286b90cca19a435a864b0a5231346538cbb0a4605fc01c84eb255a00b41818b0b00e5008635b864b002600d4275809d00061ad431784290012008404586670cca19a4291852b0c1e1b5c1f2949d126a39d402740358cca19a401a8037007606da01bc07b00061ad431780090b4a027401b80b902a611bc5e24037806e027400186b50c5e10a4294403780061ad431780090116008403d809d0852199c3328669006e029c49a819707ca013e043829b27b900de01a80030d6a18bc004808b00f6004c325827702aa0f9201ac09d00061ad431785b9013a000c35a862f085200843338fb701a230e2009c09d006a1384210800900061ad40768013087a3edc94a40358116002401b83e5001200d404e86450836110421e862119761b6c704403580061adc33386b90d6a192c01a85ef009e014c0ea920704c247840b38a2e80a7027428380030d721ad46d4825d01a900de01b80210131013e02980090116192401085a5013a1ad42eb803501720f14001804f1b4a02041008e8d1d263a1c202826d02ba062c7208e228103002404586490042169404e86b50bae00d405c83c500063afc75c8eb51d3639f4202827102ba062c7208e28809f0274004803500ee110421e8be51c1100d604e80770012008400186650d6a18bc220860b052200d439083411b720c0c7588201001900d600480030d6a013c31740218cd20024010843d0882027420d80030c8a1ae433286b5006a036401c897103f61b1400c81af04ba204c0408b1c81b3008406bc009009f10f4704809c806b0024010843d0882027400186b90d6a16948cb804f04ba1fb40b08e088043022c00483c5013a141c00186670d7219a435a862f0b4a0ffc2f78be11f0e465c12e8019005a068c06a8da91ce63974736915b1cb23984029840504d20b941708e1f1cce062c6c3926d25520e9c01a8e6b28da27341b8802081ab199c3328669050200e406a408b80120f8404540d598ce0362045c0030d6a18bc33380ad011603460f080988013002406a80d68013007c06b80d100061ad43178009294d035e06b801f013a199c32286650cd21ad46f88dc1079237143108d830e6a0a5c02688aa81af007c00186b50c5e372c1e683d31b8a00246e040d5803e199c334839f07ae0f44773409d813a03463328669036e10f443a40ad884e2f0a04ec6b70a76199433481b68133026404e8da90402395204ec20303a502660018db51cba07fc73e404f8006199c35c86b5035e013a040c003013a379c6ee822b1bc5010e0668cba806b00d46e080431b51013e58581d4806f013c333866907d1000e04080370006007c3328669161e12ac58e40378cce08a40ea8098806b00dc01a8e6a813318b404c8da90cce08a409340998006199c33285b1013239cc056858f03fe3a4a056c003003e199c33483a48133000c038c3d9003d00c61e4801e80071adc33386450c9a1ae433286690d6a00c40868de106d60d8c038800305ee26dc0c092ce806302640ab8665061612240188deb14821c440ff800d04fe02048d340318cca0c2c1e280310d6e1ae435a8131026638b496980028133199433488dc810f1994183807080e7199c33281d501a101c635b86670d72199433486b5021a047c001401f9dfa168c64d8efd0b5232640388073003e260c2cb4071820615640388087188901c677e80990cca01c488c8a09151a03dc05640718d4603540388dfd1c2a325a06ac34f033902b63b38be281333bf42d480731932007c1fa859680e701cc6508bb51df901ce03986ab1dfa16a464c8099015a4acc0e587e70fde450c3d28779059229fc77e84ed0d56199475d86030d4a2fc45f484c325a902b677e85a919320ad43558a9281333bf42d48c990d5634b456e407380e63bf42d48c99243e1fbc3bc81c9045213b403893e5059207545ab875d17a20bfc732898f063e29fa039cefd08221aac0eb40718d7a1aec3578efd00e2156c2ac8087188a) (ReplayFast.packedGroup 6 0x7c424d8c1a807f015440d91cb006a0374347803f150602f4963403f80aa206c8e5803501ca00fc60740e5806a12546a08c1a81bb037402a881b239600d407280e7007e2f6a073c0551036472c01a80e715f2043c0e082c901ee27b2073c035167e2a0a072c035007e30da06ec035059a2dc45e480dd15f22d7a06ec0d3006a4adc5e340d38b3a00d42d289b2818f1a2c2d2863480cb36645a68c37070e321202bcbff006a317401a8b3f1a3d00d606980c700ae00d406e83210bd601940708c6518ae317c95888192286039439180e681cb1a8c3528c610016144436440e180b21dfa06ec1c5021e070402a881b0a26476402b803501a6031c07080dd17f2300c5d180f081c3043c0e0940118c9034e0638057006a00547aa80dd17a5031e06980c700ae00d47aa81230389034e06989e6818f034c0638c0681a7031c06e80d3053903760e2810f07120152069c0351eaa015a063cb3f018e1a8c958881b006a279c06f810f1502070410291ae818f4ac440c91431036144c02b80c701a617742a08865071a279c336924481a733f4689851b1805031e36180e12562206c8e5851300ae00d42ee886523b20e340e0810f064217ac07780df00ca002c32c8c890ffa03cc8b18c0080af00d402b859b01a6000c0e2405781ba031c06e81c100aa206c8e5805681bb00d408780dd0d1e039461d80de81cb00e402a881b239603948718c0681cb525c59e40e19806525c69340dd81ea015440d91cb0382015c063c1c100aa206c8e592c71e9500d62188034812f13940054063a1fa002a01ac09701c2031c02a881901ba00d407280ed00c6049c2ee8b5315f22ba2093c0ed15be0394070803501da03746208747018e015440c80632396144c59f916316a62cb4236886480c731043668afb15b62bdc62a87470cda018a072c06501ca03b62c680e081cb037401a8aef163e2b7c07291b2806b03b42ad80dd1a3600e4032870f006903b6070858d15bd0376076884f01b903b61608adf0582119c06380ed00a903762f186a3018e038428980390c021a245f6810b00ca11540df80d5289625ac29e855701ba0e346ea40ed95f22c7a063c0e1239611ec2cd80d30b4a031c2c689bf1a46208c3cf83552749038640d883b00aa11ec2cd80d3087a169428180c726f2038429d92b70a0e32f44ee91b681c3140c35185e301322764a1e81771d5e453c15f865d0b721742063c03900763b54177943d084223cc7694097838a043c0e080551036472c28985830bc2510202cc20d069e0d8409e80a106d60f9c38480590d4a1a8c11482d504da4a6c94a93510802025c0ad40bd838203d40e58d1c814f029c153933a815b055c03a40a78d5608e40b187410e86468c3ce82c9028a0d5a046c31f01b500162f58535013a001498b40878202161203accbf0bd603b201ec01f071a061c23d87b30e9e10b40e5803d00ce12841ed820719fe18842d18f6b0aee33ea01ec70108f6289c0008acb0002007c0e5862d031e0c3c14c89f6805f159c045402582520094017806906f20f7c110402f8b5200f47a891710a6a00942d7807503263d44000802f0d420c8c08c4075a95e2f9201ec5af00ea4bac8b282e10686009401e802f003e16a40438ddf0119021ea5788e480eb1b5c3108126804b16bc00f803d22ca0004340830117da168c5a38aa700e636fc31684431ea202d4012923d014d00f656b802f807a4bac01d844f005d00f6310802f807a00bc03a81e1018e02b497540758b3e16b4553403d805e00f4039c7c107ca007a017c02f0d0218b42d485a30b5e2d1c1f794af13561f0400f402f894e01cc03a868104b600bc262803b02a100be22185eb00e600bc03a825b010e02f42d7801f12561f0205ec5a7003e10d401d86810d421f042c380bd0b02163c7a880cf0c82022a039c6a101be01ca053c0e112162bb454c83c9042d01ce0008b66805f00bc03940758d760e5a017c25b078a049c28f853500761a0430e80a70d4205ec1138075133600bc39e4127800a4baa001c003223101d60018074823f000c301411b8006170208cc003233d0436001850e8217000c32a4109800627ea082c0030379040e001884c81f7000c16840f98006162a077c003196503b6001899881bf000c1d440db800609e206cc0031c05035e00182e881ab000ca3140d18006203205cc003230902ae0018ae4814b000c1be409d8006457204cc0030d81022e001866281130ad4621408780064a4201bc9e10ba6037c1858158806b0b0458c4013955e2efa007caaf1741002e00785a9006e004c63c8013006e27f401a801f00ce002c5b7800f01de168c63d40378002003a005c00f0b522fec682800f001600d401b81ad010e007c0e592c70eea1eac76d8dd70bb62a3c1c78dfd19cd021e00785a31a0d014e1df80691de900de0098035003e27f42508c6e8027004c01b87850b1a1e6201bc037143a003c2d7812d003d00de01b800f0b5e270a01bc03500062874009801f001644642508d5316e6305a01ac5af001f000c0058d0b006e343401c812b1eaa003c01a8bb700aa207432a8a8f1aea1ce40918c6c806b00dc685800b1a1a00e47aa82c11625003e029800f001600dc6868d0b00723d540329337155d003e001800b006e34346858039006a0b2c00786011eaa02941e28573028e014c42686510612)))) (q (q (ReplayFast.packedGroup 6 0x21741a9801d0625006e00a85a900360c8415b8027024a0042013c01500363d542d789f4803716bc00f86810b5201040088bed003600a4013804d0bc618044278c53037e05840568c7f23124ca442040ad8022006c01485a9008202b405888d715e502b62d485af0022006c01481ef003e2bbc90f87ef0ef24b1c24c8bd6809b0c940f78c19009a3b6c3f78779016207bc60c8edb0fde1de400f92c70966278a026cbdb15ea320c15a8696804f004400d80290d0216a44778e4f0bde01345ed8af5004e320a026c0110b52006c0f780290d02393c60c8edb0fde1de447785ef0b5e007c9638adb01962f5a014c04318bd0056008804302560054014801b0b6100a601486a1016e04640268322802b02b42d7804d0256003c0bd804302fa005476d87ef0ef202fa014c0ad009a04ac27680bd0b5e0064014800e817f4b1c164817f01ee00fa05ec043025601042d880b98002067205bc041244a0672056c04d17da1a242f1860106a6314c0df832301b61364081404d809a0042041c17d00b734b405a404d810601040ce402d98322bdc64384f517bd007600c800f01da0074026402982f64a82008c129002100760e692c70eea1dbc3de929d056a044a008c04302fa04c400880bf06060014096934d0eea1eac90f812b001d004609880b5008605f4020920f268207e40fb87931f7200a401686db0dbe00649ae801d002204dc0a6814f0efa3d545828aee8087168c02d859d02f6003c3928043042600648ec87ef0ef20cfc0b9405b8086168c00240438c0e1a1c392887b0d42169402189670a9e3b2c37580d68087181c021859d00b617ac2d1809f0c5e21ec02085a51a7e0324007841b0d0e006495081c104b604148f980ce813f010435084530efe052a02dc5a52646168c0bd81d5008621ec047801f0242163c4884043852621ec02d859d008614841f785a3042605ec00c812d027602d2021c62910f616742d1800f0086523400c8b730169010e02d859d0b4601040a8872500161a74149832507de21e40ac804280b7168c0a24041813e0094003800f00b600642a0803b001604240968127016a010405a844d039a1504098867f24961dbc0b9409f8d42037c01d802502f2041c003800f00b600642ee80b5237a03dc0bf405b804a001c007805b000a2154308817d0a7e000c01d800b0d3a049c09181070262113405a82b3276a04fc1938787062d016e01d800b004a001c0078127021604b42268131039a040c01d800b0d3a0094343892702f901660a98d0e8087454409140058086005c00282a9025617ac0ba839f01d216fc05c4043802e00148b44017800a01740a4831d055217ac2808d0f01b650741864005800a006400b8043043622642a14047826251f405a4043802e001400c831d055204ac2f5881104be011c74f80ad013d005e09584410b4a0314441851903c202a41e18016800b001402c9317088210e418e82a90bd606940a1820d0086034413040598b4a00142f582a9122e4c5c21c8441060e16cc18e8899055217ac91280b700b23a7c6248169044d01660be812b063a0aa42f580ad00b2034408d94830416016c2f880e680b7003c05e8eec800b03841b085eb055216cc2f7812b001e0c7444c805b17ca083404c8005046e0344a4188830416030202dc31d032e064406287d100b617b2070c5b30b4a06940708f8101060c1a070c1a50bd60aa42d9831d01c202cc9268f31013200140cd831d01320344a41805b044d038618e8899055217ac07080ad00b20c4c068811b0512520a070c31d02d502260958019001e03840938123030202245b24181803206045b98bfc83030ff405a4087827e021a007c00f1a3902b600780ac80eb003c03a4089801e0222037c00f00dd05fe0078a268057003c015417d801e34820bdc00f050105e600789ea82eb003c4214167801e2cba0b1c00f1855057e0078d3282bb003c703415b801e37220acc00f1aa1055600789b682a7003c65f4151801e4cba0a5c00f263505160078956827b003c60f4135801e33c2098c00f173104b60078b1c824f003c67f4123801e318a087c00f1a2904260078950820f003c55140f5801e2afa078c00f165503be0078b4481db003c46240e7801e34a2072c00f188503760078d6e81ab003c6c940d3801e352a05ac00f1809015e0078aea80ab003c609404d801e242201fc00f150d00e60078ac6806f003c59b4035801e2ada019c00f1e1d00660078d24802b003c9ac401388aa002a007c88b001e0054190804d0bce034c347801311320aa408480331616086c0c880b504ee1212009c0350026015a00acb750027003c069804d0d1e005401c803f0026006434485050d46178c3008bed18a606fc765847701aa00da00cc0130d1200fc00780390a0a013400c81070bc618045f68c5308ee087c56681be802700e400a803f001e1414069804d006a04ac177847701e6004c947881a807f003c7aa8038801f04ac007401380aa3aac348400f8026015440d91cb001e00d40724013801e0b3401a8bad09362efa007c00f007205e40268035007614044d9810f0736027a007c035007e003c1668bac801f00d401f8013021e070424a800e802700fc06e804d02f2179c351803502fa043c0e0849b002500fe06e804d02f2179c351803500aa206c8e5803f02fa039608781c1258e) (q (ReplayFast.packedGroup 6 0x142d7805900ae448202ccf93005201d48f3911e80af01fc7c9405580be020467440538efe003a025c01b00a501260008ca50099011e0008300804b00140248ce90b5233ac00080050b5e011c012806718aa3394061804a804b00142d48025146228e4030818e8097001402d818e80930004296819c808f28640028ce50b5e016a01fc01f121500060008004807300840c640379f1a01fc03a911723ce445201ac165033900ce00285a3078100ae86a807f1ed100a62d18004804711d423c895b004600a409582d30d7e1aec316807c80530014013847912b600a4341807304320efa014c02708ea1ac4039802901f203ea014c47908ea008c4ad86b10cbe01b2013c5af0009008e00d8b06803b44dc03f8fac8037001428285010171005600280b9001f003c3598015003300142808001004a168c2d48b5b13364fe432986610fb203640978049259e26e470b93d50331005600286bd0a0211f40d88ed3111201cc2ff92d305f6012c329865d0026027c2d1812f0c4218b44dc85d104b6506c70b400f800a16a42808d0f0cb22d6a002c12b0009001e03b807a800b0014003801500461414008811f0111001600880e7000a048c00380150046055c00d80b50652007415a800f004e1a8c00c8541024e19dc2268f4e804f001c00a802302ae016200ec015000e008c0ab81270a22006e01d8058802b02d400e812d000a48dc0914007800a048c08380b50022006c07340058022009c05f8005002a001c0bd800f0bf6006200ac015000a031c0028027017e00540038c6902f6082c164876f253a011c0734027802a169402e4015802a001c0b740178026025a00ac17d004e008c00b817b001e14fc011801702b21a8c2f18f03002a00440ae929f001d009e011801702be003c0118017004e05f2011c02300de001401484530056030402a402b805603f40bf402b802200a40ae845300460014037802a8053001c00780290046140c0468019000a05ec05f85fa8053001c011800502f602fc008815d00de02da011c06f0052008c2298135042a05fa011c135024600a403780230eea1dbc3bc87ab22864a7405a8007001e1a7c356801509e200ec06f801d025a07345f585630032178c09c4023800e003c8718123000e003c014801100de039401180b10066015c0e692f105861fbc7604033800e1a64007811f01be006401d854109e247b2011c02900de008c01f4029824604d4014806f0066003c01085a5010500a6008806f002a01ac09a8029010e00dc01a8039038e1b9a01cc491012100d600880390d3200d201bc491006d00d600a80a7092200d2014c06b000e05ec00a815500de00a437340918d320372043c01101aa1a6407a80ef0f9603fc007406b802a0044037815d00d6034c048805480d701ac04384910279021e0378015237a00440ae85eb002a01bc043406b802205742f5801500de01ac0628087807204041948153031101ae008815d002a01bc0648bfd0e72001c8d1806b001d01be037832f02b101be05a806f02ae004404380e702aa1d9a043c005024501be037803b026a041c06f80db021d01be00280b50022039c09a80db0246043c194806f0006021c08340a78202029a060c0c11865036e248812681af33ec2888cc0807300e406940d1a64a11d2067c0711f21032e6cc8b49186a48dc64140c9807e040402a40b18192140c021800f0022032c0b3810f016a048c07380b121c64fb4194876f0416450c6348c3d02f9032e27680b5016230ca03dc07b001503260088ffa818b00548de4039820200e2060c1c701e102fe0ca800102fe03dc0008106817b1a8ca2a87de816f005437340978082025a058c1cb001d02b6009804108ed027e20b892480c31a64030401f879a007a03fc3d1003d01d61eb801e80cf019c00f405f895a007a02dc4a1003d013e1d7801e809b1304295400b89d6002a021c4ff0015010627e800a80771a940054033802201fa014c699003b0044073401b8652254c0bf4015802a006c345815b02f2229c0a5401b820e006c0ad8179026202d4267876f112e05fa00ac01502f9006e0a581790076039a00ac14b0d56001c02d800e802300540088bed00360d3c00e8033234e3eda00ec015005200742d48d1a802b00742d780151eaa16a41cf804300662a9c0394033803a16bc00d834f00822b2a014c011003a16bc00f85a90036005402180410d4200a40198ce90efe2ff452780b1056a1dd43d5804d1682294414c80670221013676d8b43009e294a019c029003a16a400a86a100661a7c0268ebb1eaa13b42cb8cea809b00742d485af003e027c00e85a9009a16bc03a804323ce0754019801b003e017c1b7409f8966011203ac01d0b5e010c5538073003a16a4026801b0066017e31088ef064a380458b404d80661a7c02081cb0b2e138c22984ef071a3b3c0054033803a16bc00f8029003600cc2d489e300ce01340618ade809b2b9c0e381e6806700547aa8bf6805300742d7801f094a010400e85a90b5e1184229801f17fa30cc249922e803b0074095800f008605f40ac8027816a13d4096401d802a3d5409a801502ae01d4095800f00221a2405a801d1c9e314c02f8325041631f44368786803b00540ab807502c604ac007804302fa02d429f809f006620a40b881268037006c0918015000a00443448bed0256) (ReplayFast.packedGroup 5 0x15cc00285d11af63b340348c090efe0052002c5ef000219740018027000a0e34010802319c900160028c09003611dc0798636800b03f431b400393c6009c09585e70006174c32e8a2111360e340118b7c8007000c105812b00c2070c9f6400380f2009c09585e70ae6003403b807904160ca49f6811d0282072c5288003001e216a000c027025600142f880010ae60064004802c8033016c6b1400980ce030c58d40058be2000403789c70532071c19a89e2800317c4512812b000a00042f88067004a002455094891ebe072c043806b18690016033800500a6077c027812b00ce17c400c8329022a072c04340198be23072002c5f100a615dc02785bb010200c402a8f73003625ec6ad80050031014e2f885730102016c02a804b12f6356c2fa805280ab017c2f8808306523042012c067011e022c494805f00aa037c012408f8ae6012c7cd808b8aee3dc2000c5f10002009c4f1805b183902267ab85771ec501a629f802101fa09ca000c6c30be215cc0958089000201a40164089804e04ac2f886750112021c29f81cb258e1dd43b787ab24961584223838d0046025a044c325144a01ae095895327d2072c560876701e603f45038d4280d3072c9f4400985ca002202ec2e10011015e16f800880a3023400f4037825600da024c56b0131011e3d780af003900fe03d80490f5d00de238801b264e2d6c0bb8165001600dc04780bd0182189c04e403788e2006c5ad8177264a0dfc99382fb133600a401f809b006e18a404c403f801202440dc940f0142022a01bc99b237600fa01ac0ad006a018a019c53b00e61094026401f808e0022006c3c101520142004c00900d6022400f4009801202240354009804e02c4004806b011a017405b80368013002400680b30256009c019806b011a07dc4cd80c8801b00240fc808d00d50026006802700110036488800d0256009c0d0400d801a02540498577130d00263108008803f009c316800980ae002400f8069019d002600480711f1d03260648f9100ea4472064c03100fe3e3a063c0c700e2007c7cd40c79f3a01fc897401d803a01c400f8fa8815f14242888d16807f00fc05740c580fe434a057c90b00fe02ba000c001019500b6000802c80cb000403240c180022b2a05fc0011381028e00080a2817300043ea40059d76001205bc00113b902d60008dda8163459400240a7800223fa04bc00113e902463498004811b1a1400240898d060012043c0011905020e0008c5480fb00040cc407b8002067203bc00113ed01be0008a0280db0004500406b8d2a0012030c00118ad00d6000803480bb00041a340598036004c06880ac80af))) (q (ReplayFast.packedGroup 4 0x370c0178058801b01040098b0708ea02b401d8063002e49ec0b6837b00920162002c00d000a02b2006c015001a00a40258047009a02fc21480c700320074194805b13c5007602d806c8033013c001913900e23eaa00ac00d00b628a2006c00d003e00fc282802900c233ec00787af000a012c0758033009a453c1c680bf0852108432c865d018e385c0ef91970bb200546108d6d11360e1c0518d2f16710056030832901c63072007c00919ed003600485070f5e02bc67b40098a5a00a405380b90a520f0401a8009018e007403980470a16035c1c68c21113604ac05140098a5a0302002c029009600dc0394003803e00062b985ef0002000c013812b0bc607540a38005008a00240448f6303be013c01882070e9e061c51f400983aa1a8c028807500e201fc86780c50c5a242c02b9197014a17540428059073d00162b980010006009c0a3812b03aa016c05d8005026601d403f9035219e00dc8c9400580060004013812b00b602ec2f78573028e07542f1808900ba3d147af862f0d8e02d47b440038bde00040028009000619d4030832900c21d9c030812b0bce501c3cc87970e92450c09c91b700c20ad407b93e903962ad408f84c900850026001802700b500162f780010006009c02d80050256306a002c5ef0002000c01385e70d46) (q (ReplayFast.packedGroup 3 0x1b2c5fb4009800e00040088cf2800f001c00880fd1452000c33a800701fa072c4f186cb00ed001e00380270071001e0e58116800b009c02f40018022009c002801b000211d423b8701006d000600280cd00fa196400f808d000a1984086800901be196400f808d000a1984086800705e200a422b865d003604ac3108627015607540bb809f08fa17440068cfb0176003c000800a801f3dac03f90d6801b04ac0cf812b03aa00ac288800b807a0192004c007000a0bc4004807b001e02bc095877f03aa293c0154007803e001401d80410026003405680070016136c0b680aa800f01040098b0708ea001c01d808d06f6) (ReplayFast.packedGroup 1 0x9c01480030002000c02f8a22800300046764003800e04ac0018001000a33aa003c12b1442000e00080070106002400186750396)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37492 : (runProg 6 (evenMask 217) (s37492,get4 s37492 0) p37492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h64 h68 h76 h79 h80 h84 h90 h93 h102 h107 h116 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37492 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R Z6994 u28 28),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),(R Z4833 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1977,Z1977⟩,⟨(R u120 Z2853 120),Z6108,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z268,(R Z4067 u93 93),Z7222,Z268⟩,⟨(R u71 Z1163 71),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2196 44),Z5636,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3045 121),(R Z6410 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4399 u93 93),(R Z7688 u28 28),(R u26 Z459 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5249 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z6664,Z3353,Z3353⟩⟩,⟨⟨Z696,(R Z4619 u107 107),Z696,Z696⟩,⟨(R u65 Z1698 65),Z5447,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),Z5833,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3579,(R (R Z6829 u28 28) u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7043 u28 28),(R u65 Z27 65)⟩,⟨Z1072,(R (R (R Z4853 u38 38) u76 76) u102 102),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R (R Z5558 u93 93) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6180,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4196,(R Z7333 u28 28),(R u7 Z317 7)⟩,⟨Z1210,(R (R Z5008 u38 38) u102 102),Z1210,Z1210⟩,⟨(R u44 Z2251 44),(R (R Z5662 u38 38) u102 102),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6460,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z519,Z4462,(R Z7749 u28 28),Z519⟩,⟨(R u126 Z1546 126),(R Z5268 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2441,(R (R Z5745 u38 38) u102 102),Z2441,Z2441⟩,⟨Z3413,(R Z6736 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z4718,(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R Z1760 u102 102),Z5467,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2695 116),(R Z5960 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3620,(R Z6856 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,Z7098,(R u1 Z44 1)⟩,⟨Z1103,(R (R Z4871 u76 76) u107 107),Z1103,Z1103⟩,⟨(R u120 Z2075 120),(R Z5583 u93 93),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2947 57),Z6248,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4239,Z7517,(R u7 Z341 7)⟩,⟨(R u26 Z1296 26),Z5043,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2295,Z5681,Z2295,Z2295⟩,⟨(R (R u126 Z3210 126) u128 128),Z6516,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4524 u38 38) u102 102),Z615,Z615⟩,⟨Z1588,Z5292,Z1588,Z1588⟩,⟨(R u57 Z2512 57),Z5773,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,(R Z6756 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z864,(R (R Z4775 u76 76) u107 107),Z864,Z864⟩,⟨(R Z1816 u107 107),Z5489,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2740,(R Z5998 u68 68),Z2740,Z2740⟩,⟨Z3690,Z6894,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4016 u76 76) u107 107),Z7153,(R u20 Z155 20)⟩,⟨Z1126,(R Z4893 u76 76),Z1126,Z1126⟩,⟨Z2136,(R (R Z5604 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u121 Z2963 121),(R Z6362 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4354,Z7581,(R u65 Z418 65)⟩,⟨Z1372,(R Z5225 u93 93),Z1372,Z1372⟩,⟨Z2336,Z5704,Z2336,Z2336⟩,⟨Z3263,Z6584,Z3263,Z3263⟩⟩,⟨⟨(R Z677 u30 30),Z4576,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1638 80),(R Z5426 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5802 u107 107),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3525,(R Z6798 u68 68),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z4814 u76 76) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u116 Z1850 116),(R Z5519 u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u62 Z2790 62),Z6052,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3757,Z6929,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7006,(R u1 Z14 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R Z4838 u38 38) u76 76) u102 102),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R (R Z5542 u93 93) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2857 120),Z6124,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z290,(R (R Z4080 u38 38) u102 102),(R Z7238 u28 28),Z290⟩,⟨(R u71 Z1171 71),(R Z4978 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2206,Z5646,Z2206,Z2206⟩,⟨(R u121 Z3057 121),Z6416,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4416 u93 93),Z7697,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5253,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2402,(R (R Z5728 u38 38) u102 102),Z2402,Z2402⟩,⟨Z3373,Z6688,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4630,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),Z5842,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3594,(R Z6834 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z7082,(R u65 Z31 65)⟩,⟨Z1076,(R (R (R Z4858 u38 38) u76 76) u102 102),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5562 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6190,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4211 u38 38) u102 102),(R Z7359 u28 28),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),Z5015,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u44 Z2255 44),Z5667,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u62 Z3182 62),Z6474,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4478 u107 107),(R Z7767 u28 28),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1557,Z5273,Z1557,Z1557⟩,⟨(R (R Z2452 u79 79) u107 107),(R (R Z5752 u38 38) u102 102),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3424,(R Z6740 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),(R Z4739 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u102 102),(R Z5473 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z5974 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3644,(R Z6866 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3983 u76 76),(R Z7118 u28 28),(R u65 Z68 65)⟩,⟨Z1108,(R Z4876 u76 76),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z5589 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),Z6264,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4252,(R Z7526 u28 28),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5208 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2308,Z5686,Z2308,Z2308⟩,⟨(R Z3232 u64 64),(R Z6538 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z625,(R (R Z4532 u38 38) u102 102),Z625,Z625⟩,⟨(R (R Z1603 u79 79) u93 93),Z5299,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u121 Z2538 121),Z5785,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,(R Z6765 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u20 Z877 20),(R Z4782 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u44 Z1820 44),Z5498,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2757,(R Z6008 u68 68),Z2757,Z2757⟩,⟨Z3713,Z6900,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z163,(R Z4023 u76 76),(R Z7178 u28 28),Z163⟩,⟨(R u7 Z1132 7),(R Z4900 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2147 44),Z5610,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6368,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4374 u93 93),(R Z7590 u28 28),(R u65 Z427 65)⟩,⟨Z1378,(R Z5231 u93 93),Z1378,Z1378⟩,⟨Z2345,(R (R Z5710 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3321,Z6606,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z681 80),(R Z4591 u107 107),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u80 Z1646 80),Z5431,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2590 116),(R Z5810 u107 107),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3531,(R Z6803 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4818 u76 76) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1888,(R Z5524 u93 93),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6060,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3776,(R Z6961 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,Z7024,(R u1 Z18 1)⟩,⟨Z1038,(R Z4843 u76 76),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R Z5547 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2862,Z6136,Z2862,Z2862⟩⟩,⟨⟨(R Z297 u102 102),(R Z4087 u107 107),(R Z7256 u28 28),(R Z297 u102 102)⟩,⟨Z1177,Z4995,Z1177,Z1177⟩,⟨(R u44 Z2243 44),(R (R Z5653 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6428,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4422,Z7705,(R Z491 u90 90)⟩,⟨Z1461,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1461,Z1461⟩,⟨Z2413,(R (R Z5733 u38 38) u102 102),Z2413,Z2413⟩,⟨Z3380,(R Z6718 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z798 80),Z4647,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1734 u38 38),(R (R Z5456 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2651,Z5848,Z2651,Z2651⟩,⟨Z3610,(R (R Z6841 u28 28) u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,Z7086,(R u1 Z36 1)⟩,⟨Z1086,(R Z4862 u76 76),Z1086,Z1086⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5570 u93 93),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2938 57),Z6200,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4219 u107 107),Z7494,(R u71 Z329 71)⟩,⟨Z1235,Z5020,Z1235,Z1235⟩,⟨(R u44 Z2259 44),(R Z5672 u107 107),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3198 126),(R Z6494 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u44 Z555 44),Z4494,Z7779,(R u44 Z555 44)⟩,⟨Z1566,(R Z5278 u107 107),Z1566,Z1566⟩,⟨(R u44 Z2459 44),(R Z5757 u107 107),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3430,(R Z6747 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),(R Z4745 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,(R Z5477 u107 107),Z1779,Z1779⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z5982 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3651,Z6885,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3995 u76 76) u93 93),(R Z7128 u28 28),Z88⟩,⟨Z1114,(R Z4883 u76 76),Z1114,Z1114⟩,⟨(R u57 Z2102 57),Z5596,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2955 121),Z6284,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4322,Z7543,Z387⟩,⟨Z1358,(R Z5213 u107 107),Z1358,Z1358⟩,⟨Z2318,Z5691,Z2318,Z2318⟩,⟨Z3254,(R Z6550 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4545 u38 38) u102 102),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5308,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u121 Z2547 121),(R Z5791 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3510,(R (R Z6769 u28 28) u68 68),Z3510,Z3510⟩⟩,⟨⟨Z909,(R (R (R Z4802 u38 38) u76 76) u102 102),Z909,Z909⟩,⟨(R u44 Z1827 44),(R Z5509 u93 93),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2766,(R Z6020 u68 68),Z2766,Z2766⟩,⟨Z3732,Z6906,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4030 u76 76),Z7203,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z4930,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z5618 u107 107),Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z6380,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R Z4383 u93 93),(R Z7596 u28 28),Z436⟩,⟨Z1386,Z5239,Z1386,Z1386⟩,⟨(R u62 Z2354 62),(R (R Z5715 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3327,Z6632,Z3327,Z3327⟩⟩,⟨⟨Z686,(R Z4596 u107 107),Z686,Z686⟩,⟨(R u1 Z1663 1),Z5437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z5817,Z2611,Z2611⟩,⟨Z3564,(R Z6809 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z961,(R (R Z4822 u76 76) u93 93),Z961,Z961⟩,⟨Z1897,(R Z5528 u93 93),Z1897,Z1897⟩,⟨Z2836,Z6070,Z2836,Z2836⟩,⟨Z3784,Z6973,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7039,(R u65 Z22 65)⟩,⟨Z1049,(R (R (R Z4849 u38 38) u76 76) u102 102),Z1049,Z1049⟩,⟨(R u71 Z2010 71),(R (R Z5552 u93 93) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2869,Z6160,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z306 7),Z4100,(R Z7322 u28 28),(R u7 Z306 7)⟩,⟨(R u20 Z1193 20),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u44 Z2247 44),(R (R Z5657 u38 38) u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6448,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z500,(R Z4435 u107 107),(R Z7738 u28 28),Z500⟩,⟨(R Z1471 u30 30),(R (R Z5263 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2425,(R (R Z5738 u38 38) u102 102),Z2425,Z2425⟩,⟨Z3386,(R Z6725 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z4672,(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1752,(R (R Z5462 u38 38) u102 102),Z1752,Z1752⟩,⟨Z2659,Z5859,Z2659,Z2659⟩,⟨Z3615,(R Z6848 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7090,(R u1 Z40 1)⟩,⟨Z1095,(R Z4867 u76 76),Z1095,Z1095⟩,⟨(R u120 Z2062 120),(R Z5577 u93 93),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2943 57),Z6224,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4227,Z7513,(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2264 44),(R Z5676 u107 107),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u126 Z3206 126),Z6506,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z602,(R (R Z4515 u38 38) u102 102),Z7826,Z602⟩,⟨Z1578,(R Z5284 u107 107),Z1578,Z1578⟩,⟨(R u80 Z2495 80),Z5764,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3446,(R Z6752 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),(R Z4750 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5484,Z1791,Z1791⟩,⟨Z2731,(R (R Z5990 u28 28) u68 68),Z2731,Z2731⟩,⟨Z3666,Z6890,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4008 u38 38) u76 76) u102 102),(R Z7134 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z4888 u76 76),Z1121,Z1121⟩,⟨(R u121 Z2119 121),(R (R Z5600 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z6354,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4336 u107 107),Z7554,(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z5221,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2323,Z5698,Z2323,Z2323⟩,⟨(R Z3258 u128 128),(R Z6568 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z657,(R Z4555 u107 107),Z657,Z657⟩,⟨Z1633,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1633,Z1633⟩,⟨Z2556,(R Z5796 u107 107),Z2556,Z2556⟩,⟨Z3519,(R Z6794 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4809 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u44 Z1836 44),(R Z5513 u93 93),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2771,Z6032,Z2771,Z2771⟩,⟨Z3739,Z6920,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4042 u76 76),Z7216,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4955 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u108 108),Z5626,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3031 57),Z6400,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z453,(R Z4390 u93 93),(R Z7633 u28 28),Z453⟩,⟨Z1391,Z5245,Z1391,Z1391⟩,⟨(R u62 Z2367 62),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3339,Z6644,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z691 80),(R Z4603 u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1689 65),(R (R Z5443 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z5827,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3570,(R Z6815 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R Z968 u84 84),(R Z4828 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u102 102),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2848 u56 56),Z6084,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3801,Z6981,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R Z6996 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),(R Z4834 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1981 7),(R (R (R Z5538 u38 38) u93 93) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2854 120),Z6114,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4068 u93 93),Z7227,(R Z269 u38 38)⟩,⟨(R u71 Z1165 71),(R Z4973 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2198 44),Z5639,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3046 121),(R Z6411 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z462,(R Z4402 u93 93),(R Z7690 u28 28),Z462⟩,⟨(R (R Z1442 u84 84) u90 90),Z5250,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R (R Z5725 u38 38) u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,Z6672,Z3355,Z3355⟩⟩,⟨⟨Z703,(R Z4620 u107 107),Z703,Z703⟩,⟨(R u65 Z1700 65),Z5448,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),Z5834,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3589,(R Z6831 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,Z7044,(R u65 Z28 65)⟩,⟨(R Z1073 u93 93),(R (R (R Z4854 u38 38) u76 76) u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2019 71),(R Z5559 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6182,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4199 u93 93),Z7336,(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R (R Z5010 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u44 Z2252 44),(R Z5663 u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6462,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4464,(R Z7751 u28 28),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5270,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2449 u79 79) u107 107),(R (R Z5746 u38 38) u102 102),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3415,(R Z6737 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z811,Z4720,Z811,Z811⟩,⟨(R Z1761 u102 102),Z5468,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z5964 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3633,(R Z6858 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u76 76),Z7100,(R u1 Z45 1)⟩,⟨Z1104,(R (R Z4872 u76 76) u107 107),Z1104,Z1104⟩,⟨(R u120 Z2076 120),(R Z5586 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6252,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z4240,(R Z7522 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5045,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2297,Z5682,Z2297,Z2297⟩,⟨Z3211,Z6524,Z3211,Z3211⟩⟩,⟨⟨Z620,(R (R Z4526 u38 38) u102 102),Z620,Z620⟩,⟨Z1597,Z5293,Z1597,Z1597⟩,⟨(R u57 Z2515 57),Z5775,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3456,(R Z6757 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z4776 u76 76),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1817 u107 107),Z5490,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2741,(R Z6000 u68 68),Z2741,Z2741⟩,⟨Z3691,Z6895,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4019 u76 76),Z7155,(R u20 Z158 20)⟩,⟨Z1127,(R Z4894 u76 76),Z1127,Z1127⟩,⟨(R u44 Z2140 44),(R (R Z5606 u38 38) u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 Z2964 121),(R Z6363 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4356,Z7583,(R u65 Z421 65)⟩,⟨Z1373,(R (R Z5226 u93 93) u107 107),Z1373,Z1373⟩,⟨Z2339,Z5707,Z2339,Z2339⟩,⟨Z3318,Z6592,Z3318,Z3318⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4587,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1640 80),(R Z5427 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2585 u58 58),(R Z5803 u107 107),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3527,(R Z6799 u68 68),Z3527,Z3527⟩⟩,⟨⟨(R u20 Z921 20),(R (R (R (R Z4815 u38 38) u76 76) u93 93) u102 102),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u116 Z1856 116),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6054,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3762,Z6931,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,Z7016,(R u1 Z15 1)⟩,⟨Z1023,(R Z4839 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5543 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2858 120),Z6128,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z294,Z4082,Z7241,Z294⟩,⟨(R u71 Z1172 71),(R (R Z4980 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z5648,Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6418,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4418 u93 93),Z7698,(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5254,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2404,(R (R Z5730 u38 38) u102 102),Z2404,Z2404⟩,⟨Z3375,Z6708,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),Z4636,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5453,Z1706,Z1706⟩,⟨(R u116 Z2647 116),Z5843,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3595,(R Z6838 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7083,(R u65 Z32 65)⟩,⟨Z1077,(R (R Z4859 u76 76) u107 107),Z1077,Z1077⟩,⟨Z2024,(R Z5564 u93 93),Z2024,Z2024⟩,⟨(R u120 Z2920 120),Z6192,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4212 u38 38) u102 102),Z7367,(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),Z5016,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 Z2256 44),Z5668,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u62 Z3191 62),Z6476,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4486,Z7769,(R (R Z545 u79 79) u107 107)⟩,⟨Z1560,Z5275,Z1560,Z1560⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z5753 u107 107),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3425,(R Z6741 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4740 u38 38) u76 76) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5474 u107 107),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z5976 u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3645,(R Z6868 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3984 u76 76),Z7119,(R u65 Z69 65)⟩,⟨Z1110,(R Z4877 u76 76),Z1110,Z1110⟩,⟨(R u57 Z2089 57),Z5591,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),Z6268,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4314 u93 93),(R Z7528 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨Z2310,Z5687,Z2310,Z2310⟩,⟨(R Z3233 u64 64),(R Z6542 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z632,(R (R Z4535 u38 38) u102 102),Z632,Z632⟩,⟨(R Z1604 u79 79),Z5301,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u121 Z2541 121),Z5788,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z6766 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z4799 u76 76) u93 93),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1822,Z5502,Z1822,Z1822⟩,⟨Z2758,(R Z6010 u68 68),Z2758,Z2758⟩,⟨Z3715,Z6903,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,(R Z4024 u76 76),Z7179,Z194⟩,⟨(R u7 Z1135 7),(R Z4903 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2151 44),Z5615,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,Z6370,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4375 u93 93),(R Z7591 u28 28),(R u65 Z428 65)⟩,⟨Z1379,(R Z5233 u93 93),Z1379,Z1379⟩,⟨Z2346,(R (R Z5711 u38 38) u102 102),Z2346,Z2346⟩,⟨Z3322,Z6610,Z3322,Z3322⟩⟩,⟨⟨Z683,(R Z4592 u107 107),Z683,Z683⟩,⟨(R u80 Z1649 80),(R (R Z5432 u38 38) u102 102),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2598 116),(R Z5812 u107 107),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3534,(R Z6805 u68 68),Z3534,Z3534⟩⟩,⟨⟨Z943,(R (R Z4819 u76 76) u93 93),Z943,Z943⟩,⟨(R Z1893 u38 38),(R Z5525 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6062 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3778,Z6965,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,Z7026,(R u65 Z19 65)⟩,⟨Z1044,(R Z4844 u76 76),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5549 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2865,Z6144,Z2865,Z2865⟩⟩,⟨⟨(R Z298 u102 102),(R Z4088 u107 107),Z7258,(R Z298 u102 102)⟩,⟨Z1182,Z4996,Z1182,Z1182⟩,⟨(R u44 Z2244 44),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u116 Z3106 116),Z6430,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4427 u38 38) u102 102),Z7715,(R (R Z492 u76 76) u90 90)⟩,⟨Z1464,(R (R Z5260 u38 38) u102 102),Z1464,Z1464⟩,⟨Z2415,(R (R Z5734 u38 38) u102 102),Z2415,Z2415⟩,⟨Z3382,(R Z6719 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z799 80),Z4648,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1735 u38 38),(R (R Z5457 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2655,Z5852,Z2655,Z2655⟩,⟨Z3611,(R (R Z6843 u28 28) u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,Z7087,(R u1 Z37 1)⟩,⟨Z1088,(R Z4863 u76 76),Z1088,Z1088⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5571 u93 93),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2939 57),Z6208,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4220 u107 107),Z7496,(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5021 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u44 Z2260 44),(R Z5673 u107 107),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u126 Z3199 126),(R Z6496 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u44 Z561 44),Z4498,Z7798,(R u44 Z561 44)⟩,⟨Z1568,(R Z5279 u107 107),Z1568,Z1568⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5759 u107 107),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3437,(R Z6748 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z845 65),(R Z4746 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z5479 u107 107),Z1787,Z1787⟩,⟨Z2719,(R Z5984 u68 68),Z2719,Z2719⟩,⟨Z3653,Z6887,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3996 u76 76) u93 93),(R Z7129 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R Z4884 u76 76),Z1116,Z1116⟩,⟨Z2105,Z5597,Z2105,Z2105⟩,⟨(R u121 Z2956 121),Z6292,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4328 u38 38) u102 102),Z7547,(R u1 Z389 1)⟩,⟨Z1359,Z5215,Z1359,Z1359⟩,⟨Z2319,Z5692,Z2319,Z2319⟩,⟨Z3255,(R Z6552 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4546 u38 38) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5309,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5792 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3512,(R Z6770 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4804 u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1829 44),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2767,(R Z6028 u68 68),Z2767,Z2767⟩,⟨Z3733,Z6908,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4032 u76 76),Z7204,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z4933,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,(R Z5619 u107 107),Z2180,Z2180⟩,⟨(R u57 Z3022 57),Z6382,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R Z4384 u93 93),Z7605,Z440⟩,⟨Z1388,Z5240,Z1388,Z1388⟩,⟨(R u62 Z2358 62),(R (R Z5716 u38 38) u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,Z6634,Z3328,Z3328⟩⟩,⟨⟨Z687,(R Z4599 u107 107),Z687,Z687⟩,⟨(R u1 Z1666 1),Z5438,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z5821,Z2613,Z2613⟩,⟨Z3566,(R Z6810 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4825 u76 76) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,(R Z5530 u93 93),Z1911,Z1911⟩,⟨Z2838,Z6076,Z2838,Z2838⟩,⟨Z3786,Z6975,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7040,(R u65 Z23 65)⟩,⟨Z1053,(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),Z1053,Z1053⟩,⟨(R u71 Z2012 71),(R (R Z5553 u93 93) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2877,Z6168,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z308 7),Z4104,Z7325,(R u7 Z308 7)⟩,⟨(R u20 Z1194 20),(R (R Z5004 u38 38) u102 102),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u44 Z2248 44),(R (R Z5658 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6450,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z503,Z4443,(R Z7740 u28 28),Z503⟩,⟨(R Z1472 u30 30),(R (R Z5264 u38 38) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2427,(R (R Z5739 u38 38) u102 102),Z2427,Z2427⟩,⟨Z3388,(R Z6731 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z4706,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1753,(R (R Z5463 u38 38) u102 102),Z1753,Z1753⟩,⟨Z2665,Z5871,Z2665,Z2665⟩,⟨Z3616,(R Z6849 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z7092,(R u1 Z41 1)⟩,⟨(R Z1097 u30 30),(R (R Z4868 u76 76) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2064 120),(R Z5579 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2944 57),Z6232,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4228,Z7514,(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5034,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2265 44),(R Z5678 u107 107),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u126 Z3207 126),Z6508,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z605,(R (R Z4516 u38 38) u102 102),Z605,Z605⟩,⟨Z1579,Z5287,Z1579,Z1579⟩,⟨(R (R Z2501 u108 108) u128 128),Z5766,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3447,(R Z6753 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z853 65),(R Z4772 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u107 107),Z5486,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2732,(R (R Z5992 u28 28) u68 68),Z2732,Z2732⟩,⟨Z3668,(R Z6891 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u76 76),(R Z7136 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R Z4889 u76 76),Z1123,Z1123⟩,⟨(R u121 Z2126 121),(R (R Z5601 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2960 121),Z6356,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4340,Z7558,(R u1 Z404 1)⟩,⟨(R Z1365 u28 28),(R Z5222 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2325,Z5700,Z2325,Z2325⟩,⟨(R Z3259 u128 128),Z6572,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z661,(R Z4556 u107 107),Z661,Z661⟩,⟨Z1634,(R Z5421 u93 93),Z1634,Z1634⟩,⟨Z2560,(R Z5798 u107 107),Z2560,Z2560⟩,⟨Z3521,(R Z6795 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R Z915 u90 90),(R Z4811 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1841 u52 52),(R Z5515 u93 93),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2772,Z6040,Z2772,Z2772⟩,⟨Z3741,(R Z6922 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4048 u76 76),(R Z7217 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4957 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,Z5627,Z2187,Z2187⟩,⟨(R u57 Z3032 57),Z6404,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4391 u93 93),(R Z7643 u28 28),(R u26 Z454 26)⟩,⟨Z1392,Z5246,Z1392,Z1392⟩,⟨(R u126 Z2377 126),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z6652,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z692 80),(R Z4608 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1692 65),Z5444,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z5828,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3572,(R Z6818 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z969,(R (R Z4829 u76 76) u107 107),Z969,Z969⟩,⟨(R Z1921 u102 102),(R (R (R Z5534 u38 38) u93 93) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2850 u56 56),Z6092,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3803,(R Z6982 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3822,(R Z7000 u28 28),(R u1 Z12 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4836 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2855 120),Z6116,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z270 u38 38),Z4076,(R Z7228 u28 28),(R Z270 u38 38)⟩,⟨(R u71 Z1167 71),(R Z4975 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z5642,Z2200,Z2200⟩,⟨(R u121 Z3048 121),(R Z6412 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,(R Z4406 u93 93),(R Z7692 u28 28),Z473⟩,⟨(R (R Z1443 u76 76) u90 90),Z5251,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2393 126),(R (R Z5726 u38 38) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3359,Z6680,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),Z4623,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5449,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2644 116),Z5838,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3591,(R Z6832 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7050,(R u65 Z29 65)⟩,⟨(R Z1074 u93 93),(R (R (R Z4855 u38 38) u76 76) u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2021 71),(R Z5560 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2914 120),Z6184,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4203,Z7337,(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R (R Z5011 u38 38) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u44 Z2253 44),Z5665,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6468,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4466,(R Z7753 u28 28),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1553,Z5271,Z1553,Z1553⟩,⟨(R (R Z2450 u79 79) u107 107),(R (R Z5748 u38 38) u102 102),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3417,(R (R Z6738 u28 28) u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R Z4734 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z5471,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z5966 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3641,(R Z6860 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3975 u76 76),Z7107,(R u65 Z66 65)⟩,⟨Z1105,(R (R Z4874 u76 76) u107 107),Z1105,Z1105⟩,⟨(R Z2078 u102 102),(R (R Z5587 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2949 121),(R Z6256 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4248,(R Z7524 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5052,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2299,Z5683,Z2299,Z2299⟩,⟨Z3230,Z6532,Z3230,Z3230⟩⟩,⟨⟨Z621,(R (R Z4528 u38 38) u102 102),Z621,Z621⟩,⟨(R (R Z1600 u79 79) u93 93),Z5296,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u57 Z2518 57),Z5777,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3458,(R Z6759 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u26 Z873 26),(R Z4778 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨Z2744,(R Z6002 u68 68),Z2744,Z2744⟩,⟨Z3696,Z6896,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4020 u76 76),Z7174,(R u20 Z160 20)⟩,⟨Z1128,(R Z4897 u76 76),Z1128,Z1128⟩,⟨Z2141,(R (R Z5607 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4366,(R Z7588 u28 28),(R u65 Z422 65)⟩,⟨Z1375,(R Z5227 u93 93),Z1375,Z1375⟩,⟨Z2342,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2342,Z2342⟩,⟨Z3319,Z6600,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z679 80),Z4588,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1643,(R Z5429 u93 93),Z1643,Z1643⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z5806 u107 107),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3528,(R Z6800 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4816 u76 76) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5522 u93 93),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u126 Z2803 126),Z6056,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3763,Z6946,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7019,(R u1 Z16 1)⟩,⟨Z1027,(R (R Z4840 u76 76) u107 107),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R Z5544 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2859 120),(R Z6130 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4083,Z7245,(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z4991 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2208,Z5649,Z2208,Z2208⟩,⟨(R Z3069 u107 107),Z6422,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4419 u93 93),Z7700,(R (R Z489 u76 76) u90 90)⟩,⟨Z1458,Z5256,Z1458,Z1458⟩,⟨Z2407,(R (R Z5731 u38 38) u102 102),Z2407,Z2407⟩,⟨Z3376,(R Z6713 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),Z4645,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R (R Z5454 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u116 Z2648 116),Z5845,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3596,(R (R Z6839 u28 28) u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z7084,(R u65 Z33 65)⟩,⟨Z1079,(R Z4860 u76 76),Z1079,Z1079⟩,⟨Z2030,(R Z5565 u93 93),Z2030,Z2030⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6194 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4215,Z7490,(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),Z5017,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u44 Z2257 44),Z5670,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6484,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z548,Z4490,Z7771,Z548⟩,⟨Z1564,Z5276,Z1564,Z1564⟩,⟨Z2454,(R Z5754 u107 107),Z2454,Z2454⟩,⟨Z3427,(R Z6743 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z827 1),(R Z4741 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,(R Z5475 u107 107),Z1768,Z1768⟩,⟨(R u116 Z2706 116),(R Z5978 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3647,(R Z6875 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3990 u76 76),Z7121,(R u65 Z70 65)⟩,⟨Z1112,(R Z4879 u76 76),Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z5592,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2953 121),Z6272,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4316 u93 93),(R Z7530 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1352,Z5210,Z1352,Z1352⟩,⟨Z2313,Z5688,Z2313,Z2313⟩,⟨(R Z3234 u64 64),(R Z6544 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4539 u38 38) u102 102),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5302,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u121 Z2542 121),(R Z5789 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3508,(R Z6767 u68 68),Z3508,Z3508⟩⟩,⟨⟨(R u26 Z882 26),(R Z4800 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u44 Z1823 44),Z5505,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2761,(R Z6012 u68 68),Z2761,Z2761⟩,⟨Z3725,Z6904,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4026 u76 76),Z7185,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4926 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2154,Z5616,Z2154,Z2154⟩,⟨(R u57 Z3019 57),Z6374,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7592 u28 28),(R u65 Z430 65)⟩,⟨Z1384,(R Z5234 u93 93),Z1384,Z1384⟩,⟨Z2348,(R (R Z5712 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3323,Z6626,Z3323,Z3323⟩⟩,⟨⟨Z684,(R Z4594 u107 107),Z684,Z684⟩,⟨(R Z1654 u128 128),Z5433,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2599 116),(R Z5813 u107 107),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3550,(R Z6807 u68 68),Z3550,Z3550⟩⟩,⟨⟨Z956,(R (R Z4820 u76 76) u93 93),Z956,Z956⟩,⟨(R Z1894 u38 38),(R Z5526 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2816 126),(R Z6064 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3780,Z6968,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,Z7035,(R u65 Z20 65)⟩,⟨Z1046,(R Z4847 u76 76),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5550 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2866,Z6148,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z304 7),Z4091,Z7262,(R u7 Z304 7)⟩,⟨(R u20 Z1183 20),Z5000,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u44 Z2245 44),(R (R Z5655 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6432,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z493,Z4430,(R Z7733 u28 28),Z493⟩,⟨(R Z1469 u30 30),(R (R Z5261 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2417,(R (R Z5736 u38 38) u102 102),Z2417,Z2417⟩,⟨Z3384,(R Z6720 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z800 80),Z4666,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1740,(R (R Z5459 u38 38) u102 102),Z1740,Z1740⟩,⟨Z2656,Z5856,Z2656,Z2656⟩,⟨Z3613,(R (R Z6845 u28 28) u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7088,(R u1 Z38 1)⟩,⟨Z1089,(R Z4864 u76 76),Z1089,Z1089⟩,⟨(R Z2055 u56 56),(R Z5573 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2941 57),Z6212,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4223,(R Z7502 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5023 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u44 Z2261 44),(R Z5674 u107 107),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u126 Z3204 126),Z6498,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4506,Z7800,(R (R Z567 u16 16) u28 28)⟩,⟨Z1569,(R Z5280 u107 107),Z1569,Z1569⟩,⟨(R u80 Z2484 80),(R Z5760 u107 107),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3441,(R Z6750 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z847 65),(R Z4747 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z5480 u107 107),Z1788,Z1788⟩,⟨Z2722,(R Z5986 u68 68),Z2722,Z2722⟩,⟨Z3661,Z6888,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4002 u76 76),(R Z7130 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z4885 u76 76),Z1118,Z1118⟩,⟨(R u121 Z2115 121),(R (R Z5598 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z6350,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4332,Z7549,(R u1 Z392 1)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨Z2320,Z5693,Z2320,Z2320⟩,⟨Z3256,(R Z6560 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4547 u38 38) u102 102),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5312,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z5794 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3515,(R Z6772 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4806 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1831,(R Z5511 u93 93),Z1831,Z1831⟩,⟨Z2769,Z6030,Z2769,Z2769⟩,⟨Z3735,Z6911,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4035 u76 76),(R Z7205 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z4935,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u108 108),(R Z5620 u107 107),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3029 57),Z6384,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4387 u93 93) u107 107),Z7607,(R u26 Z446 26)⟩,⟨Z1389,Z5241,Z1389,Z1389⟩,⟨(R u62 Z2360 62),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,Z6636,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z689 80),(R Z4600 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1668 1),Z5439,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2629,Z5824,Z2629,Z2629⟩,⟨Z3568,(R Z6811 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R Z966 u84 84),(R Z4826 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1914,(R Z5531 u93 93),Z1914,Z1914⟩,⟨Z2839,Z6080,Z2839,Z2839⟩,⟨Z3787,Z6976,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7041,(R u65 Z25 65)⟩,⟨Z1056,(R (R (R Z4851 u38 38) u76 76) u102 102),Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R (R Z5555 u93 93) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6172,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4108,Z7329,(R u7 Z309 7)⟩,⟨(R u20 Z1199 20),(R (R Z5005 u38 38) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u44 Z2249 44),(R (R Z5659 u38 38) u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6452,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z514,Z4446,(R Z7741 u28 28),Z514⟩,⟨(R u126 Z1541 126),(R (R Z5266 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2430,(R (R Z5741 u38 38) u102 102),Z2430,Z2430⟩,⟨Z3390,(R Z6734 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z4707,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1758,(R Z5464 u107 107),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z5954 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3618,(R Z6851 u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,Z7096,(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R (R Z4869 u76 76) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2073 120),(R Z5580 u93 93),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2945 57),Z6240,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4230,Z7515,(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5036,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2266 44),(R Z5679 u107 107),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u126 Z3208 126),Z6512,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z606,(R (R (R Z4520 u38 38) u102 102) u107 107),Z606,Z606⟩,⟨Z1584,Z5288,Z1584,Z1584⟩,⟨Z2507,Z5768,Z2507,Z2507⟩,⟨Z3449,(R (R Z6754 u28 28) u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5487,Z1814,Z1814⟩,⟨Z2735,(R Z5994 u68 68),Z2735,Z2735⟩,⟨Z3670,Z6892,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4012 u76 76),Z7145,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R Z4890 u76 76),Z1124,Z1124⟩,⟨(R u121 Z2128 121),(R (R Z5602 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z6358,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4344,(R Z7568 u28 28),(R u1 Z405 1)⟩,⟨Z1368,(R Z5223 u93 93),Z1368,Z1368⟩,⟨Z2332,Z5701,Z2332,Z2332⟩,⟨(R Z3260 u128 128),Z6576,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4559,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1635 80),(R Z5423 u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z5800 u107 107),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3522,(R (R Z6796 u28 28) u68 68),Z3522,Z3522⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4812 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,(R Z5516 u93 93),Z1845,Z1845⟩,⟨(R u62 Z2777 62),Z6046,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3754,Z6923,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z247,Z4056,Z7219,Z247⟩,⟨(R u71 Z1158 71),Z4964,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u108 108),Z5628,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3033 57),Z6406,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4392 u93 93),(R Z7646 u28 28),(R u26 Z456 26)⟩,⟨Z1393,(R (R Z5247 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z6654,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z693 80),(R Z4614 u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1694 65),(R Z5445 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2638 u52 52),Z5830,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3574,(R (R Z6819 u28 28) u68 68),Z3574,Z3574⟩⟩,⟨⟨(R u20 Z971 20),(R Z4830 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1922 u102 102),(R (R (R Z5535 u38 38) u93 93) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2851,Z6100,Z2851,Z2851⟩,⟨Z3805,Z6983,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7002,(R u1 Z13 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4837 u76 76),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2856 120),Z6120,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z287,(R (R Z4079 u38 38) u102 102),Z7235,Z287⟩,⟨(R u71 Z1169 71),(R Z4977 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z5643,Z2202,Z2202⟩,⟨(R u121 Z3055 121),Z6414,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z484,(R Z4408 u93 93),(R Z7696 u28 28),Z484⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5252,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R (R Z5727 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3372,Z6686,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z4624,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5450,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),Z5841,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3593,(R Z6833 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z7055,(R u65 Z30 65)⟩,⟨(R Z1075 u93 93),(R (R (R Z4857 u38 38) u76 76) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2022 71),(R Z5561 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6188,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4206,Z7342,(R u71 Z321 71)⟩,⟨Z1222,(R Z5012 u107 107),Z1222,Z1222⟩,⟨(R u44 Z2254 44),Z5666,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 Z3181 62),Z6472,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4470 u38 38) u102 102),(R Z7760 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1554,Z5272,Z1554,Z1554⟩,⟨(R Z2451 u79 79),(R (R Z5749 u38 38) u102 102),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3422,(R Z6739 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4737 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u102 102),Z5472,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2700 116),(R Z5968 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3642,(R Z6864 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3976 u76 76),(R Z7108 u28 28),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z4875 u76 76) u107 107),Z1107,Z1107⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨(R u121 Z2950 121),Z6260,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4251,(R Z7525 u28 28),(R u71 Z363 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5056,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2304,Z5685,Z2304,Z2304⟩,⟨Z3231,(R Z6536 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z623,(R (R Z4531 u38 38) u102 102),Z623,Z623⟩,⟨(R (R Z1602 u79 79) u93 93),Z5297,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u121 Z2535 121),Z5782,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,(R Z6761 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4780 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨Z2749,(R Z6004 u68 68),Z2749,Z2749⟩,⟨Z3703,Z6898,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4022 u76 76),Z7175,(R u20 Z161 20)⟩,⟨Z1129,(R Z4899 u76 76),Z1129,Z1129⟩,⟨Z2143,(R Z5608 u107 107),Z2143,Z2143⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6366,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4371 u93 93),(R Z7589 u28 28),(R u65 Z424 65)⟩,⟨Z1376,(R Z5229 u93 93),Z1376,Z1376⟩,⟨Z2344,(R (R Z5709 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3320,Z6602,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z680 80),(R Z4590 u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1644 80),(R Z5430 u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2589 116),(R Z5807 u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3530,(R Z6801 u68 68),Z3530,Z3530⟩⟩,⟨⟨(R u20 Z924 20),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1871,(R (R Z5523 u93 93) u107 107),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z6058,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3775,Z6950,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z7021,(R u1 Z17 1)⟩,⟨Z1032,(R Z4842 u76 76),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5545 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2860 120),(R Z6132 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4084,(R Z7248 u28 28),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),(R Z4993 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,Z5652,Z2209,Z2209⟩,⟨Z3071,Z6424,Z3071,Z3071⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4420 u93 93),Z7702,(R (R Z490 u76 76) u90 90)⟩,⟨Z1459,(R (R Z5258 u38 38) u102 102),Z1459,Z1459⟩,⟨Z2408,(R (R Z5732 u38 38) u102 102),Z2408,Z2408⟩,⟨Z3378,(R Z6717 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z4646,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1726,Z1726⟩,⟨(R u116 Z2649 116),Z5846,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3608,(R (R Z6840 u28 28) u68 68),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R Z7085 u28 28),(R u65 Z34 65)⟩,⟨Z1082,(R Z4861 u76 76),Z1082,Z1082⟩,⟨(R Z2052 u38 38),(R Z5566 u93 93),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6196 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4216,(R Z7491 u28 28),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z5019,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2258 44),Z5671,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3197 126),Z6492,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u44 Z550 44),Z4492,Z7777,(R u44 Z550 44)⟩,⟨Z1565,(R Z5277 u107 107),Z1565,Z1565⟩,⟨Z2456,(R Z5755 u107 107),Z2456,Z2456⟩,⟨Z3428,(R Z6745 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4742 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5476 u107 107),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z5980 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3649,Z6884,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3992 u76 76),Z7123,(R u65 Z71 65)⟩,⟨Z1113,(R Z4882 u76 76),Z1113,Z1113⟩,⟨(R u57 Z2100 57),Z5594,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2954 121),Z6276,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4318,Z7539,(R u71 Z370 71)⟩,⟨Z1353,(R (R Z5211 u38 38) u102 102),Z1353,Z1353⟩,⟨Z2316,Z5689,Z2316,Z2316⟩,⟨(R Z3235 u64 64),(R Z6548 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4540 u38 38) u102 102),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1606,Z5305,Z1606,Z1606⟩,⟨(R u121 Z2544 121),(R Z5790 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3509,(R Z6768 u68 68),Z3509,Z3509⟩⟩,⟨⟨Z897,(R Z4801 u76 76),Z897,Z897⟩,⟨Z1825,Z5508,Z1825,Z1825⟩,⟨Z2764,(R Z6018 u68 68),Z2764,Z2764⟩,⟨Z3729,Z6905,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4027 u76 76),Z7202,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z4927,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u58 58),(R Z5617 u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3020 57),Z6376,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7594 u28 28),(R u65 Z431 65)⟩,⟨Z1385,(R (R Z5236 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u62 Z2351 62),(R (R Z5713 u38 38) u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,Z6628,Z3326,Z3326⟩⟩,⟨⟨Z685,(R Z4595 u107 107),Z685,Z685⟩,⟨Z1659,Z5435,Z1659,Z1659⟩,⟨(R u116 Z2602 116),(R Z5816 u107 107),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3563,(R (R Z6808 u28 28) u68 68),Z3563,Z3563⟩⟩,⟨⟨Z958,(R (R Z4821 u76 76) u93 93),Z958,Z958⟩,⟨(R Z1895 u38 38),(R Z5527 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2825,Z6068,Z2825,Z2825⟩,⟨Z3783,(R Z6972 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7037,(R u65 Z21 65)⟩,⟨Z1047,(R Z4848 u76 76),Z1047,Z1047⟩,⟨(R u71 Z2007 71),(R (R Z5551 u93 93) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2868,Z6152,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z305 7),Z4096,Z7320,(R u7 Z305 7)⟩,⟨(R u20 Z1187 20),(R (R Z5002 u38 38) u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u44 Z2246 44),(R (R Z5656 u38 38) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3124,Z6440,Z3124,Z3124⟩⟩,⟨⟨Z497,(R Z4434 u107 107),(R Z7734 u28 28),Z497⟩,⟨(R Z1470 u30 30),(R (R Z5262 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2423,(R (R Z5737 u38 38) u102 102),Z2423,Z2423⟩,⟨Z3385,(R Z6724 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z804 80),Z4671,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1746,(R (R Z5460 u38 38) u102 102),Z1746,Z1746⟩,⟨Z2658,Z5858,Z2658,Z2658⟩,⟨Z3614,(R (R Z6847 u28 28) u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7089,(R u1 Z39 1)⟩,⟨Z1092,(R Z4866 u76 76),Z1092,Z1092⟩,⟨Z2061,(R Z5576 u93 93),Z2061,Z2061⟩,⟨(R u57 Z2942 57),Z6216,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z334,Z4224,(R Z7512 u28 28),Z334⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5027 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u44 Z2262 44),(R Z5675 u107 107),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u126 Z3205 126),Z6500,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,Z4510,Z7824,Z599⟩,⟨Z1574,(R Z5283 u107 107),Z1574,Z1574⟩,⟨(R u80 Z2489 80),Z5762,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3443,(R Z6751 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),(R Z4749 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z5482,Z1790,Z1790⟩,⟨Z2723,(R Z5988 u68 68),Z2723,Z2723⟩,⟨Z3663,Z6889,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4006 u38 38) u76 76) u102 102),(R Z7132 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z4887 u76 76),Z1119,Z1119⟩,⟨(R u121 Z2117 121),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z6352,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4334 u107 107),Z7551,(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),Z5218,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2321,Z5696,Z2321,Z2321⟩,⟨Z3257,(R Z6566 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z652,(R (R Z4548 u38 38) u102 102),Z652,Z652⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5419 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z5795 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3517,(R Z6793 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R Z913 u84 84),(R Z4807 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u44 Z1833 44),(R (R Z5512 u93 93) u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2770,Z6031,Z2770,Z2770⟩,⟨Z3737,Z6916,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4036 u76 76),Z7212,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z4954,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u108 108),(R Z5623 u107 107),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3030 57),Z6392,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4388 u93 93) u107 107),Z7613,(R u26 Z452 26)⟩,⟨Z1390,Z5243,Z1390,Z1390⟩,⟨(R u62 Z2364 62),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3337,Z6642,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z690 80),(R Z4602 u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z5826,Z2632,Z2632⟩,⟨Z3569,(R Z6813 u68 68),Z3569,Z3569⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z4827 u38 38) u76 76) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),(R (R (R Z5532 u38 38) u93 93) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2842,Z6082,Z2842,Z2842⟩,⟨Z3789,Z6979,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z7042,(R u65 Z26 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z4852 u38 38) u76 76) u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),(R (R Z5557 u93 93) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2907 120),Z6178,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4119,Z7332,(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),(R (R Z5006 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2250 44),(R (R Z5661 u38 38) u102 102),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6456 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z515,Z4450,(R Z7743 u28 28),Z515⟩,⟨(R u126 Z1542 126),(R (R Z5267 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2435,(R (R Z5742 u38 38) u102 102),Z2435,Z2435⟩,⟨Z3412,(R Z6735 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4716,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1759 u102 102),Z5466,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2694 116),(R Z5956 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3619,(R Z6853 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R Z7097 u28 28),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R (R Z4870 u76 76) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2074,(R Z5582 u93 93),Z2074,Z2074⟩,⟨(R u57 Z2946 57),Z6244,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4236,Z7516,(R u7 Z340 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5040,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u44 Z2267 44),Z5680,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u126 Z3209 126),Z6514,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,(R (R Z4523 u38 38) u102 102),Z609,Z609⟩,⟨Z1586,Z5290,Z1586,Z1586⟩,⟨(R u57 Z2509 57),Z5772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,(R Z6755 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z856 65),(R Z4774 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1815 u107 107),Z5488,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2738,(R Z5996 u68 68),Z2738,Z2738⟩,⟨Z3689,Z6893,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4014 u76 76) u107 107),Z7147,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1125,(R Z4892 u76 76),Z1125,Z1125⟩,⟨(R Z2131 u107 107),(R (R Z5603 u38 38) u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2962 121),Z6360,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4348,(R Z7578 u28 28),(R u65 Z415 65)⟩,⟨Z1369,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1369,Z1369⟩,⟨Z2334,Z5703,Z2334,Z2334⟩,⟨(R Z3261 u128 128),Z6580,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4564,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1637,(R Z5425 u93 93),Z1637,Z1637⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z5801 u107 107),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3524,(R Z6797 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z917,(R (R Z4813 u76 76) u93 93),Z917,Z917⟩,⟨(R u116 Z1847 116),(R Z5517 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2781 62),Z6048,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,Z6926,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z261,Z4064,Z7220,Z261⟩,⟨(R u71 Z1161 71),(R Z4967 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2194 44),Z5632,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3034 57),Z6408,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4396 u93 93),(R Z7651 u28 28),(R u26 Z457 26)⟩,⟨Z1427,Z5248,Z1427,Z1427⟩,⟨(R u126 Z2384 126),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,Z6656,Z3352,Z3352⟩⟩,⟨⟨Z695,(R Z4618 u107 107),Z695,Z695⟩,⟨(R u65 Z1695 65),Z5446,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2640 116),Z5831,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3575,(R Z6822 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R u20 Z973 20),(R Z4831 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1923,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1923,Z1923⟩,⟨(R u120 Z2852 120),Z6104,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3806,(R Z6992 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37492 ok37492)
