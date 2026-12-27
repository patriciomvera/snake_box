import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774704906874748956) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 864785694911365164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 666609718919331852) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 8781695091172493295628) (lf 2056439) (lf 2056439))) (node (node (lf 7379382255801213173892) (lf 868359) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702699) (lf 8412724206189379584058) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 134701583482922) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 936838887815544864) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 954857689471877148) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 7010438362724686807048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 7010555472807673069606) (lf 3178801) (lf 3178801))) (node (node (lf 10537312397) (lf 900814488306286632) (lf 10537312397) (lf 10537312397)) (node (lf 117111478853765) (lf 8412724223781565628506) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755017) (lf 909801897425715208) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408225) (lf 936853188446388286) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1008922876307046444) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 134700107087892) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 747678907909849108) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 900825487046672448) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254830104726) (lf 16443179096) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178765) (lf 114361557975072) (lf 3178765) (lf 3178765))) (node (node (lf 702645114753925252) (lf 7379562406379015110684) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105565935485086) (lf 116561923784780) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 8560145025396877279270) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 1026926274868150312) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106405347334) (lf 8486529217773582450784) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117020816129425608) (lf 666609715362562060) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 1071967774337515594) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 1026932874287022156) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 16443179040) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185273) (lf 8781695095570539806740) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433745) (lf 900803496814116888) (lf 1433745) (lf 1433745)) (node (lf 20669825044) (lf 1008911876761583680) (lf 20669825044) (lf 20669825044)) (node (lf 12765696389844770185290) (lf 1103512764146368586) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3211543) (lf 747687704002871332) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233367) (lf 8043699236229295472668) (lf 48930482233367) (lf 48930482233367)) (node (lf 1153027620231151800) (lf 13691076684) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474425509) (lf 747672310840082440) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 792726998811541546) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 14227947560) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1117018059967381604) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 738667310608580620) (lf 7315693613) (lf 7315693613)) (node (lf 3473785) (lf 8560289153779092930622) (lf 3473785) (lf 3473785)))) (node (node (node (lf 319495) (lf 119853881704459) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 9150449853951027707962) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858317001) (lf 134701180977188) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056429) (lf 101165136805910) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 126454038577176) (lf 5435957257) (lf 5435957257)) (node (lf 1414197357364863018) (lf 8265060189303468556360) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 69825498701855) (lf 5534689829625983565832) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195173) (lf 101166076182564) (lf 3195173) (lf 3195173))) (node (node (lf 12550643859) (lf 9150566931048665137180) (lf 12550643859) (lf 12550643859)) (node (lf 42336097181763) (lf 123159530422368) (lf 42336097181763) (lf 42336097181763)) (node (lf 108203214782563847118798886) (lf 101164197281800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260753) (lf 855780690921766960) (lf 3260753) (lf 3260753))) (node (node (lf 6778298373) (lf 125352782102568) (lf 6778298373) (lf 6778298373)) (node (lf 1663051) (lf 134699301470216) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 855785093665898508) (lf 16040902830) (lf 16040902830)) (node (lf 3539327) (lf 130849266401350) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548869) (lf 10469212171) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 900814490588217388) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 1103478675124649996) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056419) (lf 7674521155976508391444) (lf 2056419) (lf 2056419))) (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 1008908579568877626) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 134701986136112) (lf 1794259) (lf 1794259)) (node (lf 3318163) (lf 91264163037216) (lf 3318163) (lf 3318163))) (node (node (lf 1466515) (lf 94568469331996) (lf 1466515) (lf 1466515)) (node (lf 8523358271) (lf 13422641224) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517664) (lf 8559964864919107715080) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 8560081975002093977638) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 1026915279751708712) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 1008926171754922074) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738601) (lf 1044909887320686600) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539297) (lf 107764488126532) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335443) (lf 102263037575179) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 14228488236) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 134700240994326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974951) (lf 101165002588180) (lf 974951) (lf 974951))) (node (node (lf 774704907479523460) (lf 954865385784950808) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 106114751766673) (lf 918839885556187200) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769417) (lf 134702925807678) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 1044939574134423584) (lf 3293453) (lf 3293453))) (node (node (lf 954848892909928580) (lf 8265006121918684200988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 119860458373196) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 7453223270889304653832) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 936839987327451174) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 116561654906920) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 1026943868799320160) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084331) (lf 8191020978444014092300) (lf 61030211084331) (lf 61030211084331)) (node (lf 3285391) (lf 1071971072872398928) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 1117004866834595916) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 11543593004) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 16845045792) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410180968632) (lf 738672808166719510) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1695879) (lf 1026937273474383896) (lf 1695879) (lf 1695879)) (node (lf 170432221659174) (lf 1026926275271098432) (lf 170432221659174) (lf 170432221659174)) (node (lf 14698569931) (lf 134705744511064) (lf 14698569931) (lf 14698569931)) (node (lf 3326231) (lf 7010528450110397169700) (lf 3326231) (lf 3326231))) (node (node (lf 48929945329673) (lf 112160655638556) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 13691240524) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 765686709349597192) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 101166478983210) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 119853881704488) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 1117018060370149476) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 7453232280287582666764) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 1044942872669372484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 900822188511789114) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724066449) (lf 1103478676869480486) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007277) (lf 7674728322658879438870) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 136349643374616) (lf 9731940489) (lf 9731940489)) (node (lf 12685107371) (lf 116561655185480) (lf 12685107371) (lf 12685107371)) (node (lf 12913288357932668928030) (lf 7231790284410349322248) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227943) (lf 855774095059959844) (lf 3227943) (lf 3227943))) (node (node (lf 102265185861778) (lf 123155772080156) (lf 102265185861778) (lf 102265185861778)) (node (lf 11953940559313576148996) (lf 1117018066141511780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288167) (lf 855758700689211400) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227993) (lf 882802289893998640) (lf 3227993) (lf 3227993))) (node (node (lf 94569074278532) (lf 8456585256) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1103478674856214536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 1044936278015803404) (lf 131407076245678) (lf 131407076245678)) (node (lf 864774695634010119) (lf 1044949469739286608) (lf 864774695634010119) (lf 864774695634010119))))) (node (node (node (node (lf 548875) (lf 14228185128) (lf 548875) (lf 548875)) (node (lf 57727649128487) (lf 8043699245025388494892) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 1103509461450686476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859763) (lf 81369766297620) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 10200875032) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 1035930177333149754) (lf 16040452263) (lf 16040452263)) (node (lf 134154714497220) (lf 1103509463866605616) (lf 134154714497220) (lf 134154714497220)) (node (lf 3547567) (lf 101166881308704) (lf 3547567) (lf 3547567))) (node (node (lf 1946361877) (lf 954865386053386268) (lf 1946361877) (lf 1946361877)) (node (lf 69823216705567) (lf 13422805064) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589668560) (lf 792708304429383688) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424565) (lf 101166210400294) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 1116987273641295912) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 1035947768177016922) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757367775272) (lf 666609712812425228) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457381) (lf 1071964475802632260) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (node (lf 837765199746654370) (lf 8486484153190006341676) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465223) (lf 1103478675795738646) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 882786896731209748) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 105563317338136) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 116561118314560) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248956297288) (lf 1103509465208782916) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3244303) (lf 114354578571296) (lf 3244303) (lf 3244303))) (node (node (lf 10268893331) (lf 864776898818342940) (lf 10268893331) (lf 10268893331)) (node (lf 106115691421873) (lf 1008918473831350348) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930430971941) (lf 8781388844198808289288) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408193) (lf 8781559997477323096102) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919820304) (lf 116561923375144) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874311) (lf 15033253984) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609002) (lf 675616915825278988) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359091) (lf 882809985267433534) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 1736839) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 11543756844) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1103475378200330276) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 747680007421476886) (lf 1007675) (lf 1007675))) (node (node (lf 927837191354318982) (lf 119856968712216) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12886417560) (lf 126456722931776) (lf 12886417560) (lf 12886417560)) (node (lf 6241869853) (lf 6051162634893771505672) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 828759099465662500) (lf 3490077) (lf 3490077))) (node (node (lf 101715094462601) (lf 1026937273742819356) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033746499) (lf 119860995375194) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 7674638242969750470664) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195211) (lf 1044928579018358826) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 1026943867054456872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 16643981418) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 7010528436916257636364) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441021) (lf 999906875724726340) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79790579942186610048679940) (lf 1035953267681312868) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 1008922877246570554) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 134701315047462) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826438225983) (lf 1044917583901933590) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940553) (lf 116558701854748) (lf 14026940553) (lf 14026940553)) (node (lf 9224227824150620029098) (lf 119860189937736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321375) (lf 8191020976244990836744) (lf 15101321375) (lf 15101321375)) (node (lf 3457321) (lf 1044925280483328036) (lf 3457321) (lf 3457321))) (node (node (lf 119859250970770) (lf 1026906485403975708) (lf 119859250970770) (lf 119859250970770)) (node (lf 125907571876035) (lf 1117019165653139558) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071984270166999206) (lf 882780298453483528) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391835) (lf 1044931877553094704) (lf 3391835) (lf 3391835))) (node (node (lf 1026915284114751620) (lf 954865387127128108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 134699301781512) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007715) (lf 7674728317161321299980) (lf 1007715) (lf 1007715)) (lf 1008889888475185176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 112161729380396) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 1103478675661520916) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007269) (lf 7674584206371291693076) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136398098442) (lf 8264916047727113371672) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416605737) (lf 136351925076026) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005335) (lf 134703329247300) (lf 14967005335) (lf 14967005335)) (node (lf 3227913) (lf 1044931877552914464) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657349) (lf 8486340029205837201436) (lf 86321931657349) (lf 86321931657349)) (node (lf 864796144299262110) (lf 1026937276964044876) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 74772696530952) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031))) (node (node (lf 1564831) (lf 102263037575208) (lf 1564831) (lf 1564831)) (node (lf 56630151028807) (lf 119855224012890) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835899593) (lf 6493920523659648335884) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309929) (lf 127555697705030) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 1035937874518523976) (lf 4630585349) (lf 4630585349)) (node (lf 102266259726498) (lf 8412724198492798189612) (lf 102266259726498) (lf 102266259726498)) (node (lf 6375989323) (lf 137998776336406) (lf 6375989323) (lf 6375989323)) (node (lf 206716307046488) (lf 936830092259754004) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 647215) (lf 8265042148516679974936) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 8265123235300205346880) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 134705073340486) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 127550328864800) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 900805694495195164) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115557171377) (lf 1026932872340865100) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134550210374361710628) (lf 7010510420318724866056) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178821) (lf 1044926379995103270) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 112158642372648) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 15033417824) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742821) (lf 76971719786508) (lf 7315742821) (lf 7315742821)) (node (lf 3375481) (lf 104459510792254) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 14228111371) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 954868686601584698) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 1103489671851704356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007709) (lf 7674638250666331865110) (lf 1007709) (lf 1007709))) (node (node (lf 3288473613) (lf 123155503644696) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261784) (lf 136352327729216) (lf 136352328261784) (lf 136352328261784)) (node (lf 12839366271999406604316) (lf 7231754255613330292744) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3244321) (lf 8560081973902582349860) (lf 3244321) (lf 3244321))) (node (node (lf 828746454143238280) (lf 116558702559260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161633475) (lf 1035951073825439840) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 855785093397463048) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 936849889374634032) (lf 3490125) (lf 3490125))) (node (node (lf 3020234789) (lf 1035953265466703912) (lf 3020234789) (lf 3020234789)) (node (lf 114362699776136) (lf 134705744666728) (lf 114362699776136) (lf 114362699776136)) (node (lf 13503516619794991923246) (lf 7010555458514021908492) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359103) (lf 114355115524166) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605869320014209030) (lf 15436144742) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468971) (lf 116560715825210) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229187940496) (lf 1103509463195516966) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 1044917583902081046) (lf 17249018081) (lf 17249018081))) (node (node (lf 1543675923) (lf 1035913683047612444) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 53332690051161) (lf 6124994647185017716744) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244331) (lf 1071946878650351652) (lf 3244331) (lf 3244331))) (node (node (lf 1279072873855819796) (lf 85770363551772) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 117111747322053) (lf 14228111466) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841)) (node (lf 3244383) (lf 8781695110963702595632) (lf 3244383) (lf 3244383))) (node (node (lf 6912598055) (lf 954868685662060588) (lf 6912598055) (lf 6912598055)) (node (lf 119860459299010) (lf 137997836812296) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056437) (lf 936825694213242892) (lf 2056437) (lf 2056437)) (lf 10200743943))))) (node (node (node (node (node (lf 90117) (lf 918820090991050763) (lf 90117) (lf 90117)) (node (lf 126455045701766) (lf 954873083708637228) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 1130484879725854732) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 675621310113693716) (lf 2023651) (lf 2023651))) (node (node (lf 900799099506311300) (lf 868363) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 8486511182484352008250) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1103509463463952426) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 90165859352608) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 8412490002516081475612) (lf 14161191059) (lf 14161191059)) (node (lf 4362592315) (lf 9150611991234194735176) (lf 4362592315) (lf 4362592315)) (node (lf 53332555800609) (lf 7231799291609604079624) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211569) (lf 792724798580326438) (lf 3211569) (lf 3211569))) (node (node (lf 12684861589) (lf 116559775629352) (lf 12684861589) (lf 12684861589)) (node (lf 125907571875973) (lf 1008926170412744794) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500754985) (lf 936823495189987336) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440993) (lf 104465953390654) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204359) (lf 1116987274648551468) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 1026937274816561196) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 134700107235348) (lf 130305886822541) (lf 130305886822541)) (node (lf 991351) (lf 6494019607249497178132) (lf 991351) (lf 991351))) (node (node (lf 112710479093893) (lf 774702707247513624) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 954875284074102848) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16510501014) (lf 134705745166440) (lf 16510501014) (lf 16510501014)) (node (lf 3195149) (lf 12348751904) (lf 3195149) (lf 3195149))) (node (node (lf 7822122132367603810436) (lf 7527136358968959959068) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015844126878) (lf 8265123241897275113548) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789635) (lf 828752500516749320) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 882796791127900198) (lf 3359035) (lf 3359035))) (node (node (lf 35736342749213) (lf 1035933474257109032) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736546106338197510) (lf 1026943867457142880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093896) (lf 7453151215494289850380) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506539) (lf 114361558040656) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630683653) (lf 1035940073541779532) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 104461859536928) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315284712) (lf 101165136347158) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1695889) (lf 954875281389748248) (lf 1695889) (lf 1695889)) (node (lf 20669825044) (lf 123158187999296) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066955) (lf 134704133767248) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 8560036937906308562980) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 8265060165114212745244) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231151792) (lf 1117004865827848268) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 125909316706469) (lf 8560036922513145774088) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 8560081977201117233194) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 1736744) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 125352782151780) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 8560027917512914272268) (lf 7315497005) (lf 7315497005)) (node (lf 3506553) (lf 909834881834991684) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 14630838362) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 864793391492759610) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 1103503965503078436) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 1044936278686892054) (lf 2105589) (lf 2105589))) (node (node (lf 3288604689) (lf 10201415704) (lf 3288604689) (lf 3288604689)) (node (lf 172631513325610) (lf 112163608428616) (lf 172631513325610) (lf 172631513325610)) (node (lf 69825364451407) (lf 666607513789169672) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 936849888569327652) (lf 3227941) (lf 3227941))) (node (node (lf 14698127507) (lf 8412724189696705167388) (lf 14698127507) (lf 14698127507)) (node (lf 55530505183301) (lf 1035953272848695396) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214755541699262988326) (lf 1044936277747367944) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342673) (lf 855780692129726512) (lf 3342673) (lf 3342673))) (node (node (lf 88255274378863047984037892) (lf 15435874344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 137997836353544) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 882806691430170636) (lf 131407076245678) (lf 131407076245678)) (node (lf 9060024331) (lf 1044946171204403274) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548871) (lf 85770362912779) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 109962706092076) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 134699570216972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056403) (lf 675621313871790100) (lf 2056403) (lf 2056403))) (node (node (lf 352267) (lf 1106046) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 1103492971191943216) (lf 1728707) (lf 1728707)) (node (lf 3326211) (lf 936839987327189024) (lf 3326211) (lf 3326211))) (node (node (lf 1728659) (lf 7084387479601361141788) (lf 1728659) (lf 1728659)) (node (lf 69823350956079) (lf 1117002666804592712) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600452128) (lf 8781325793804024987656) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326257) (lf 8781442903887011250214) (lf 3326257) (lf 3326257))) (node (node (lf 2214846487) (lf 1035922479140667432) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 1026940568922259546) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139051561) (lf 8781650052977196253192) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375461) (lf 936856486981271620) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 900825483422728199) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 1117009267364134956) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027648652) (lf 137998775877654) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130791) (lf 1044936278552674324) (lf 16712130791) (lf 16712130791))) (node (node (lf 918820095555379332) (lf 8043618169236979400728) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 864788446912544912) (lf 981901279884951616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287234073) (lf 1103509464806129726) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326221) (lf 107756837699616) (lf 3326221) (lf 3326221))) (node (node (lf 954848893111279748) (lf 8412580074508629049372) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 175926223028256) (lf 9150566957436944203852) (lf 175926223028256) (lf 175926223028256)) (node (lf 1035953273856082082) (lf 7674584199774221926408) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 91265371258918) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293657) (lf 1035937872303685672) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259987013) (lf 1035951066711900256) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930564976683) (lf 8559955859918876213260) (lf 59930564976683) (lf 59930564976683)) (node (lf 3309935) (lf 127555697705048) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 112158642372619) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 1116987273641803820) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 134705744511008) (lf 16040714443) (lf 16040714443)) (node (lf 1040507) (lf 6494001593950499291158) (lf 1040507) (lf 1040507))) (node (node (lf 1433759) (lf 14228324376) (lf 1433759) (lf 1433759)) (node (lf 170432221659158) (lf 125357211287616) (lf 170432221659158) (lf 170432221659158)) (node (lf 1126021967331868874) (lf 134706147213400) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375389) (lf 765702101304426532) (lf 3375389) (lf 3375389))) (node (node (lf 48930482233353) (lf 9150503880653881835548) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 1117004866230616140) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 828759097586614280) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 882798990151155754) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 14630469672) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 15435907174) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307430383788) (lf 7674593209172499939340) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375485) (lf 1071964470836248644) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 15033171979) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8265060181606887161914) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 134702523793446) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 882787996242837526) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 10201579544) (lf 11879456909) (lf 11879456909)) (node (lf 12819325107) (lf 14228717640) (lf 12819325107) (lf 12819325107)) (node (lf 15101321435) (lf 666607516339306504) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 8560145024297365651492) (lf 3260711) (lf 3260711))) (node (node (lf 119857371906194) (lf 1008892086894460956) (lf 119857371906194) (lf 119857371906194)) (node (lf 11953940561512800755716) (lf 125358553677924) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805726941351) (lf 7674701293364533772296) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277145) (lf 936845484885590064) (lf 3277145) (lf 3277145))) (node (node (lf 125355869642914) (lf 16643981352) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 134702523547656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 1071957875780075532) (lf 1007735) (lf 1007735)) (node (lf 900803497418096664) (lf 1071971067906162768) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 286739) (lf 123154362794024) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 8265060173910305767468) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 1103512759985618956) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 6272631656766815633428) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 7379472332187444281368) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 12483117114) (lf 16040583343) (lf 16040583343)) (node (lf 134154714497172) (lf 1103512762401538096) (lf 134154714497172) (lf 134154714497172)) (node (lf 3383707) (lf 96761721258016) (lf 3383707) (lf 3383707))) (node (node (lf 10182728842672787832836) (lf 8043618171436002656284) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8523341871) (lf 1117002667207360584) (lf 8523341871) (lf 8523341871)) (node (lf 15101313232) (lf 101164196823048) (lf 15101313232) (lf 15101313232)) (node (lf 3473717) (lf 909828290939273254) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 94566456066088) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 126458467762266) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835916005) (lf 6051198665889813790732) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506533) (lf 114361557975110) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 12885426187) (lf 872488965) (lf 872488965)) (node (lf 95669055742114) (lf 981879283881033772) (lf 95669055742114) (lf 95669055742114)) (node (lf 6376005711) (lf 134702523662358) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264484952) (lf 936830091722801172) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647185) (lf 864774699795087384) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 14228652096) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549291054346862616) (lf 1103512763743715396) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3260687) (lf 5906153504) (lf 3260687) (lf 3260687))) (node (node (lf 10671562903) (lf 7527172387765978988572) (lf 10671562903) (lf 10671562903)) (node (lf 106115691389105) (lf 123158993305676) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 6272640657369000624136) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 936839987864404006) (lf 3440961) (lf 3440961))) (node (node (lf 87046201075363972919787536) (lf 981896874993221672) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453641) (lf 1117015860944126048) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 101164465258508) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391859) (lf 7674728344649111994430) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 1736715) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 1116987274044571692) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 1103478676735262756) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056411) (lf 765694404723032086) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 9150566928849641881624) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 1035933475868033088) (lf 16644571321) (lf 16644571321)) (node (lf 6510321741) (lf 6124949611188743929864) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 7010555471708161441828) (lf 3522845) (lf 3522845))) (node (node (lf 101715094446217) (lf 116558702395420) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 14631469146) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 792708307113869320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 8781695107665167712298) (lf 3342667) (lf 3342667))) (node (node (lf 1351717) (lf 1035951066443415592) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1032298) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324271) (lf 765688907164893196) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473789) (lf 1044942872669519940) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79791760533807327459983364) (lf 15301927012) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 1026937275756085306) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 1103492970520854566) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14093884496544902529118) (lf 936831191771381782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14027202705) (lf 981870486713860124) (lf 14027202705) (lf 14027202705)) (node (lf 12953559227) (lf 9150566955237920948296) (lf 12953559227) (lf 12953559227)) (node (lf 14967070927) (lf 8559955857719852957704) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 936838888352776228) (lf 3522857) (lf 3522857))) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 126458065305702) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108013067185963174) (lf 7453367386077380771848) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490139) (lf 936845485422542896) (lf 3490139) (lf 3490139))) (node (node (lf 125355869642884) (lf 837764095804915756) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300482) (lf 1103492968507588616) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1007699) (lf 882782498684698636) (lf 1007699) (lf 1007699)) (lf 1026904286984699928)))) (node (node (node (node (lf 1106053) (lf 9060728872) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 9150503889449974857772) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 134702523645972) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 738671708655091732) (lf 2007253) (lf 2007253))) (node (node (lf 86321394720901) (lf 8412490000317058220056) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605713) (lf 1116994970625966138) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716375) (lf 16443179078) (lf 16577716375) (lf 16577716375)) (node (lf 3260681) (lf 104465953177632) (lf 3260681) (lf 3260681))) (node (node (lf 117108525703317) (lf 102265050841116) (lf 117108525703317) (lf 117108525703317)) (node (lf 105565935583406) (lf 116561923620940) (lf 105565935583406) (lf 105565935583406)) (node (lf 6913040483) (lf 1044909887320227848) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 1044936279760633894) (lf 3408183) (lf 3408183))) (node (node (lf 1826975) (lf 900825483422728232) (lf 1826975) (lf 1826975)) (node (lf 12027628456416746422278) (lf 136354072559706) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117020816129425608) (lf 828743704692031500) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359083) (lf 130854232637510) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 13422878792) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1008900881645305900) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1103509462121775126) (lf 7449731147) (lf 7449731147)) (node (lf 141303956300009) (lf 8560226080294565445652) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 81605370723245044590002182) (lf 8412616101106624823320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102266595197074) (lf 8412697187890150195264) (lf 102266595197074) (lf 102266595197074)) (node (lf 52233044189267) (lf 134705744511046) (lf 52233044189267) (lf 52233044189267)) (node (lf 3227925) (lf 6494001601647080685604) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 109961632350236) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197695665) (lf 125358016593996) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134568224772871192612) (lf 7231871349203642138632) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3195205) (lf 8781695105466144456742) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 119860995244072) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 1117015861346893920) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742797) (lf 828752500785184780) (lf 7315742797) (lf 7315742797)) (node (lf 3408249) (lf 1044939574134489150) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1105927) (lf 1026940570868416602) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 8412580091001303466042) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 134701180829732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 893021) (lf 792716003695263766) (lf 893021) (lf 893021))) (node (node (lf 5435957261) (lf 1026904285038542872) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 12885934144) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 630578719320277000) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 8781442902787499622436) (lf 3277089) (lf 3277089))) (node (node (lf 101165338640520) (lf 8265123215508996046876) (lf 101165338640520) (lf 101165338640520)) (node (lf 15235375299) (lf 123159530258528) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 882806691161735176) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 101166881636400) (lf 3178833) (lf 3178833))) (node (node (lf 55528357437477) (lf 125351439925288) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249731208) (lf 1103458883646619656) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13503584176538181550126) (lf 792710504929165324) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3383707) (lf 1044949469739221062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187370117) (lf 15435874315) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243495) (lf 8265123232001670463546) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1103512761730449446) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 747687700647411744) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570207763) (lf 10469310492) (lf 5570207763) (lf 5570207763)) (node (lf 12953559197) (lf 1008916276150272072) (lf 12953559197) (lf 12953559197)) (node (lf 53332690051105) (lf 6272568599774962565128) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 8781695104366632828964) (lf 3309867) (lf 3309867))) (node (node (lf 1279072873855819788) (lf 136349911810076) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 125907840344261) (lf 16644735096) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 936823494653034504) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 882809992917844030) (lf 3277151) (lf 3277151))) (node (node (lf 88859811084653856798556166) (lf 8412580083304722071596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119860593516738) (lf 1103509461182251016) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007267) (lf 999876089399148556) (lf 2007267) (lf 2007267)) (lf 10201653272))))) (node (node (node (node (node (lf 155653) (lf 116558701756427) (lf 155653) (lf 155653)) (node (lf 126455515504774) (lf 8043681230626878980140) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928551710733) (lf 1103472078054785036) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023635) (lf 6124994653782087483412) (lf 2023635) (lf 2023635))) (node (node (lf 900803497552822404) (lf 136348502524010) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 134702523875376) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 792724797103849504) (lf 3252619) (lf 3252619))) (node (node (lf 1237139) (lf 8486276978811053899804) (lf 1237139) (lf 1237139)) (node (lf 69823350956091) (lf 1035937872572366920) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287299617) (lf 7674521149379438624776) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 7453277330577507614758) (lf 3244337) (lf 3244337))) (node (node (lf 103914386137229) (lf 981879282806915112) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377247941) (lf 123159932829786) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273269289) (lf 8560226073697495678984) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490145) (lf 1044939579503476798) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 981886979388424203) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1035944474071318572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027697860) (lf 1103509461987557396) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523800679) (lf 828759098391920660) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552835717) (lf 7379535382582227583000) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681310224) (lf 8412634137495366893632) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16510599318) (lf 134706147819630) (lf 16510599318) (lf 16510599318)) (node (lf 3244301) (lf 127555697704992) (lf 3244301) (lf 3244301))) (node (node (lf 954848893111279762) (lf 954868684588318748) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1581121) (lf 8412697194487219961932) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 7231862342004387381256) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 882796792335859750) (lf 3391803) (lf 3391803))) (node (node (lf 35736342732825) (lf 12885426216) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646665) (lf 125359358771296) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 7674512144379207122956) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539307) (lf 999913478834339920) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630814725) (lf 13691314252) (lf 4630814725) (lf 4630814725)) (node (lf 11068262641749675245580) (lf 1026915281496997932) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 16442245152) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315284664) (lf 82468069965846) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302663) (lf 8412634115505134338072) (lf 1302663) (lf 1302663)) (node (lf 4228177943) (lf 1008911878103760960) (lf 4228177943) (lf 4228177943)) (node (lf 14967070931) (lf 1103509466014089296) (lf 14967070931) (lf 14967070931)) (node (lf 3277079) (lf 8781397866791225835556) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 8412634117704157593628) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231119024) (lf 112158642618444) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307766132933) (lf 8781397851398063046664) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 855785095679164458) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 136353669906472) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 136354743648356) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 6494001588452941152268) (lf 15906676941) (lf 15906676941)) (node (lf 3539321) (lf 936856480001867844) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122439) (lf 14630469643) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 8265042167208377647162) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 1103509463061299236) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 855766398478565398) (lf 2105581) (lf 2105581))) (node (node (lf 5436088337) (lf 1116976278525526040) (lf 5436088337) (lf 5436088337)) (node (lf 105016045559979) (lf 918844283602698312) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451359) (lf 6124985639985762959368) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 101166076330020) (lf 3162407) (lf 3162407))) (node (node (lf 14698373277) (lf 8486511165991677591580) (lf 14698373277) (lf 14698373277)) (node (lf 11953832472922519257092) (lf 125358553514084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608643239) (lf 1071957875511640072) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342675) (lf 882802288686039088) (lf 3342675) (lf 3342675))) (node (node (lf 125905692565667) (lf 868392) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 1103472077786349576) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040706222) (lf 936849886958714892) (lf 16040706222) (lf 16040706222)) (node (lf 83571943735320) (lf 8781695125257353756746) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 155659) (lf 94567060045864) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 900814491930394668) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 1103492968776024076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056371) (lf 101165002129428) (lf 2056371) (lf 2056371))) (node (node (lf 614411) (lf 136348502573176) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 9150611983537613340730) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1103496269726875696) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 91265370996768) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 7379535384781250838556) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 109959619362888) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738332016672) (lf 738665108095631368) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 855785095410728998) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 94565113888808) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167502018) (lf 125358956118106) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500509225) (lf 8781695088973470040072) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391845) (lf 107764488273988) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 981890277923356683) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 116559776301100) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 1103472078725873686) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 882786895523250196) (lf 2040055) (lf 2040055))) (node (node (lf 918828891648401540) (lf 102264782405656) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105564995961004) (lf 1008922877649223744) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769369) (lf 134703328313412) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 936856480001851424) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 981896877409255500) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 738665111585325064) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1044926379994955814) (lf 3350935) (lf 3350935))) (node (node (lf 87045020344130017658339344) (lf 109958276907048) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 40136939708425) (lf 126458870415456) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 8781316788803793485836) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 130854232637528) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 126458065379430) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 94566456573996) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 1103473179177041956) (lf 16040845519) (lf 16040845519)) (node (lf 1007723) (lf 828753600967917590) (lf 1007723) (lf 1007723))) (node (node (lf 1695903) (lf 1117009266021957656) (lf 1695903) (lf 1695903)) (node (lf 170432221462550) (lf 9150611986836148224064) (lf 170432221462550) (lf 170432221462550)) (node (lf 6510321755) (lf 1103512766159634536) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 765702102512386084) (lf 3440925) (lf 3440925))) (node (node (lf 84122774184073) (lf 918820094346887196) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033730115) (lf 1008926177526284378) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229124) (lf 7231916385199915925512) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408201) (lf 882798991359115306) (lf 3408201) (lf 3408201))) (node (node (lf 12013887651) (lf 1117012562409111592) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485877828) (lf 136354877866086) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 747674509863337996) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 909834882774548548) (lf 3391869) (lf 3391869)))) (node (node (node (lf 22541666164741) (lf 1117015861950873696) (lf 22541666164741) (lf 22541666164741)) (node (lf 3288719403) (lf 112162668904506) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 138001058676774) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941693) (lf 936831191234428950) (lf 1941693) (lf 1941693))) (node (node (lf 14026940557) (lf 774704900767809564) (lf 14026940557) (lf 14026940557)) (node (lf 12819325099) (lf 1117009269243183176) (lf 12819325099) (lf 12819325099)) (node (lf 123710025195727) (lf 7674512142180183867400) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 882795691616272420) (lf 3309863) (lf 3309863))) (node (node (lf 119859250970780) (lf 1026906484061798428) (lf 119859250970780) (lf 119859250970780)) (node (lf 112713432342723) (lf 126458065141862) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365787996386) (lf 855758701897170952) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342681) (lf 96762929397808) (lf 3342681) (lf 3342681))) (node (node (lf 1026915284114751620) (lf 1032232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 1103486371437723656) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 7674701295563557027852) (lf 974947) (lf 974947)) (node (lf 918817895927611416) (lf 1044957166320730200) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 548883) (lf 1105960) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 8412634126500250615852) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323595) (lf 1103472078591655956) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224480056518695862450) (lf 6493992585651732906004) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000833945388945089052676) (lf 954857689203441688) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1116994970223198266) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 134702926594110) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 936845484885409824) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235091) (lf 8264979100320919928860) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691405487) (lf 981901280690257996) (lf 106115691405487) (lf 106115691405487)) (node (lf 17181712606) (lf 882780298318970888) (lf 17181712606) (lf 17181712606)) (node (lf 3506485) (lf 936849888703545382) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 864793387331960872) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 14630600794) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659657) (lf 6124985642184786214924) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539301) (lf 12348751942) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 105561572507659) (lf 1409359877) (lf 1409359877)) (node (lf 102266259734699) (lf 119858310889516) (lf 102266259734699) (lf 102266259734699)) (node (lf 7449747535) (lf 1103486372377247766) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 81369766608916) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 385055) (lf 7527172385566955733016) (lf 385055) (lf 385055)) (node (lf 105564995944592) (lf 1117009268706312256) (lf 105564995944592) (lf 105564995944592)) (node (lf 12691900407449987383320) (lf 134703730999366) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293455) (lf 114355115524128) (lf 3293455) (lf 3293455))) (node (node (lf 711652314142883974) (lf 8043681221830785957916) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 141300197744825) (lf 9150593979034708475980) (lf 141300197744825) (lf 141300197744825)) (node (lf 13134568226422340206660) (lf 6494001586253917896712) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522881) (lf 8560226090190170095654) (lf 3522881) (lf 3522881))) (node (node (lf 87046201075363972785569808) (lf 13690830888) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57730333745223) (lf 123153758896224) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176132714901618730) (lf 76970511826956) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539315) (lf 882809986475393086) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074183301) (lf 136353670029432) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059277) (lf 7379562422871689527354) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 134702523777060) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056379) (lf 765694405930991638) (lf 2056379) (lf 2056379))) (node (node (lf 1140957193) (lf 8412724187497681911832) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261784) (lf 12885770304) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321693) (lf 6272523563778688778248) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 792723699068698660) (lf 3178785) (lf 3178785))) (node (node (lf 84122707067016) (lf 14228357148) (lf 84122707067016) (lf 84122707067016)) (node (lf 14161584323) (lf 119860995539034) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041038983332) (lf 8560081958509419560968) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 855785096081817648) (lf 3391821) (lf 3391821))) (node (node (lf 2751766563) (lf 123152416636968) (lf 2751766563) (lf 2751766563)) (node (lf 128107132035209) (lf 136347898544234) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438291535) (lf 765688908372852748) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506557) (lf 1044946171204288582) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605864921497911300) (lf 15301640203) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 14228602938) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1103496269055787046) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14093884496544902529086) (lf 8781587010278994346006) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 936845489248239752) (lf 1008892084880736284) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12685107373) (lf 8412724213885960978504) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708908190) (lf 675614713043927048) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 999889283538681892) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 10469851164) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 1736810) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365787996326) (lf 7674728314962298044424) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3293533) (lf 999895880608448560) (lf 3293533) (lf 3293533))) (node (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 113263389532354) (lf 1103496267042521096) (lf 113263389532354) (lf 113263389532354)) (node (lf 1666398940256026706) (lf 936825693676290060) (lf 1666398940256026706) (lf 1666398940256026706)) (lf 1035911486239457304)))) (node (node (node (node (lf 1204357) (lf 1008900883591462956) (lf 1204357) (lf 1204357)) (node (lf 10920940892388331929636) (lf 918828890439909420) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323589) (lf 138001058529300) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 828753600833699860) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 8486276976612030644248) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416572945) (lf 954873085050814528) (lf 35737416572945) (lf 35737416572945)) (node (lf 16510599378) (lf 134704134553680) (lf 16510599378) (lf 16510599378)) (node (lf 3293449) (lf 107764488110112) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235077) (lf 9150422815860589019164) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565935583390) (lf 14228750412) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181475939) (lf 6125057697579801018376) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 1071957877524906022) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 116561117970472) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 14630764634) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 7010429357724455305228) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 936859785516154954) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 1117002667811340360) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 123156845821996) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 134701180551200) (lf 6375989319) (lf 6375989319)) (node (lf 141303956299961) (lf 999880487445659668) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1187975) (lf 900803495471939608) (lf 1187975) (lf 1187975)) (node (lf 2523172) (lf 119859653066816) (lf 2523172) (lf 2523172)) (node (lf 52233044189259) (lf 134703731114058) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277077) (lf 828753601907441700) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346069) (lf 900805695837372444) (lf 48929945346069) (lf 48929945346069)) (node (lf 869299194305118384) (lf 9150611993433217990732) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422339960868) (lf 747672309632122888) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3227973) (lf 7010555475006696325162) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 123159530176552) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 126459138850916) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 7010501415318493364236) (lf 7315742765) (lf 7315742765)) (node (lf 3424633) (lf 936853182003937342) (lf 3424633) (lf 3424633)))) (node (node (node (lf 73735) (lf 1026940568519524363) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 8486367067296275890234) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 1103492970386636836) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 208915397443676) (lf 855785094336987158) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 2214731785) (lf 125354526933016) (lf 2214731785) (lf 2214731785)) (node (lf 1414197357364863018) (lf 1116998269160849472) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 69825498701915) (lf 630578720528236552) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293473) (lf 855785095276511268) (lf 3293473) (lf 3293473))) (node (node (lf 101165338624136) (lf 8412697168098940895260) (lf 101165338624136) (lf 101165338624136)) (node (lf 1017928978064244931) (lf 15034122336) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731273252903) (lf 101164197134344) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 1044936280431722544) (lf 3211601) (lf 3211601))) (node (node (lf 6778331173) (lf 15301640232) (lf 6778331173) (lf 6778331173)) (node (lf 127556839309448) (lf 1103463281693196296) (lf 127556839309448) (lf 127556839309448)) (node (lf 110621361574202983892762670) (lf 792710506137124876) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3408255) (lf 1071971067906097222) (lf 3408255) (lf 3408255)))) (node (node (node (lf 110511187435657) (lf 1117019160485757030) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 1103478677137915946) (lf 6107586627) (lf 6107586627)) (node (lf 17248821441) (lf 792723697592205344) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659219) (lf 1116978477548240924) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 8486529204579442917448) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 6493929528659879837704) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 828755801064947750) (lf 3326251) (lf 3326251))) (node (node (lf 1279072873654419468) (lf 1116978477951549468) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 112713432342661) (lf 1736830) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498697) (lf 74772696842248) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 104465953243198) (lf 3318163) (lf 3318163))) (node (node (lf 127005338427555) (lf 864785693569187884) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 1103512759717183496) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 1044912086343942156) (lf 2007251) (lf 2007251)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 286725) (lf 10470088732) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 8265042159511796252716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1103473177566429196) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603))) (node (node (lf 900803498022609030) (lf 16644104312) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040468655) (lf 9150593969139103825978) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1103489672657010736) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 101166210138144) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 774704904928591900) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 126457259802696) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 675614716802023432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260721) (lf 792724799788285990) (lf 3260721) (lf 3260721))) (node (node (lf 103364630315148) (lf 1008900880973791272) (lf 103364630315148) (lf 103364630315148)) (node (lf 117111747289221) (lf 9150593986731289870426) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 8781587002582412951560) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 1071961177267748926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 12482723851) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 116559776137260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 1130531059751780372) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1040503) (lf 7674638249566820237332) (lf 1040503) (lf 1040503))) (node (node (lf 112711552966797) (lf 7527109335172172431384) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 112163071557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254830104726) (lf 134702925660222) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260685) (lf 130854232637472) (lf 3260685) (lf 3260685))) (node (node (lf 954846693886673028) (lf 8043645193033766928412) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356162593) (lf 981896876067078220) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 738665110377365512) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 909818389160575014) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777241) (lf 105561572507688) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453701) (lf 9150612004428334268512) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084363) (lf 666609716570521612) (lf 61030211084363) (lf 61030211084363)) (node (lf 3244399) (lf 1044949475108126800) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9463472261) (lf 13690830859) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 126455380754476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730831) (lf 134703730999328) (lf 16040730831) (lf 16040730831)) (node (lf 1121531563521933496) (lf 82469277925398) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1433735) (lf 981901277200597016) (lf 1433735) (lf 1433735)) (node (lf 170428463366166) (lf 8486529200181396406336) (lf 170428463366166) (lf 170428463366166)) (node (lf 14967070923) (lf 134705073340504) (lf 14967070923) (lf 14967070923)) (node (lf 3293463) (lf 828755800930730020) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233365) (lf 918820093004709916) (lf 48930482233365) (lf 48930482233365)) (node (lf 1153027620096901296) (lf 136353133035596) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130307766132901) (lf 6494019600652427411464) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260743) (lf 936849888971980842) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 14228111400) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 15301853284) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 828753600296828940) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 107758045675588) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 119855223881739) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 109963645616186) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 1044925281758674980) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 882787995034877974) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 83571340296216) (lf 5436219409) (lf 5436219409)) (node (lf 12819341499) (lf 1008922878186094664) (lf 12819341499) (lf 12819341499)) (node (lf 12913153249393756454942) (lf 828743704423596040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 1044936279626416164) (lf 3211559) (lf 3211559))) (node (node (lf 14698373267) (lf 1008892085552283676) (lf 14698373267) (lf 14698373267)) (node (lf 97926681079912863791333380) (lf 15302557796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 7231979435594699227144) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178841) (lf 7674728336952530599984) (lf 3178841) (lf 3178841))) (node (node (lf 125905692565637) (lf 136347495776296) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1103473177297993736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 101164465717260) (lf 131407076245678) (lf 131407076245678)) (node (lf 774702707851493400) (lf 999913472794493008) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 286731) (lf 112159246352424) (lf 286731) (lf 286731)) (node (lf 26940786663433) (lf 954875282731925548) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 134699570364428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 936830091722489876) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 1026922978078392378) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 134701986283568) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 1044926379994693664) (lf 3449251) (lf 3449251))) (node (node (lf 1946329107) (lf 7527109337371195686940) (lf 1946329107) (lf 1946329107)) (node (lf 8523341883) (lf 136352864600136) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490641) (lf 747672307484590088) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 882806693175001126) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 11543085096) (lf 6375612447) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 9150612001129799385178) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 5534689831825006821388) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424613) (lf 1044942878038360132) (lf 3424613) (lf 3424613)))) (node (node (node (lf 873787397950718084) (lf 1008911876090232839) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082649251) (lf 8265123224305089069100) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 1103473178237517846) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 7674728321559367811092) (lf 2023655) (lf 2023655))) (node (node (lf 918828892453707908) (lf 837753102030815256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318457409680) (lf 1035944475413495872) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426767385) (lf 134703328460868) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 107758045659168) (lf 3211535) (lf 3211535))) (node (node (lf 10256524826167014998022) (lf 9150449837458353291292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691421881) (lf 8412724216084984234060) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139264549) (lf 8560027915313891016712) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375425) (lf 8560199068592405823526) (lf 3375425) (lf 3375425))) (node (node (lf 87046200935750735069642768) (lf 13422362664) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852103) (lf 1035951068054077536) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609034) (lf 7674521151578461880332) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3482023) (lf 1071984267011932264) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 1736711) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059301) (lf 136350985551916) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071978771065200842) (lf 747687706351681572) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1007707) (lf 7674593214670058078230) (lf 1007707) (lf 1007707))) (node (node (lf 1695919) (lf 116558434123800) (lf 1695919) (lf 1695919)) (node (lf 136902151184537) (lf 1026926276613275712) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241869901) (lf 5460866824533992112136) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 8560054952304818077732) (lf 3473693) (lf 3473693))) (node (node (lf 101715094462613) (lf 1008922875233304604) (lf 101715094462613) (lf 101715094462613)) (node (lf 5570601027) (lf 1026940576035799130) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229092) (lf 792708305905909768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162443) (lf 93464394514474) (lf 3162443) (lf 3162443))) (node (node (lf 15235113123) (lf 119855223881768) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035269) (lf 15436071014) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438324327) (lf 8560036924712169029644) (lf 69826438324327) (lf 69826438324327)) (node (lf 3416479) (lf 936856480538820676) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 123153758814219) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 918836587021303866) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 1103489671985922086) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058959936815292) (lf 82469278236694) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 11879456905) (lf 918820090991149084) (lf 11879456905) (lf 11879456905)) (node (lf 12550824107) (lf 116561655349320) (lf 12550824107) (lf 12550824107)) (node (lf 15101321423) (lf 666607517547266056) (lf 15101321423) (lf 15101321423)) (node (lf 3326247) (lf 90165859631140) (lf 3326247) (lf 3326247))) (node (node (lf 119859250954386) (lf 125354795368476) (lf 119859250954386) (lf 119859250954386)) (node (lf 117111478853827) (lf 15436775526) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870068535266394278) (lf 8560145008904202862600) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 999895880608301104) (lf 3359067) (lf 3359067))) (node (node (lf 125355399856260) (lf 7084387488397454164012) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 1103489669972656136) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 882782497476739084) (lf 974931) (lf 974931)) (node (lf 116558434197528) (lf 1071984262045827160) (lf 116558434197528) (lf 116558434197528))))) (node (node (node (node (lf 548899) (lf 327691) (lf 548899) (lf 548899)) (node (lf 57727649128485) (lf 918828889097732140) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 1103473178103300116) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 828752501322055700) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017446539126980612) (lf 8043555118842196099096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 102263037968442) (lf 35737416622121) (lf 35737416622121)) (node (lf 134154714382484) (lf 138001461477438) (lf 134154714382484) (lf 134154714382484)) (node (lf 3211529) (lf 96762929217568) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 8412553052910864777244) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691405471) (lf 1008922878454530124) (lf 106115691405471) (lf 106115691405471)) (node (lf 17181712592) (lf 74771488571400) (lf 17181712592) (lf 17181712592)) (node (lf 3522869) (lf 101166210547750) (lf 3522869) (lf 3522869))) (node (node (lf 1302679) (lf 12482723880) (lf 1302679) (lf 1302679)) (node (lf 8412670172896167501956) (lf 1117012562409242714) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835915977) (lf 6272559594774731063308) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 122058139484230) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 116561655423048) (lf 2483101701) (lf 2483101701)) (node (lf 102266125508770) (lf 981879285223211052) (lf 102266125508770) (lf 102266125508770)) (node (lf 5302214727) (lf 134700241453078) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 999880487445512212) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647199) (lf 8043681219631762702360) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 116561118478400) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987383320) (lf 16442392646) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326223) (lf 122052099637280) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 8265042150715703230492) (lf 1253401) (lf 1253401)) (node (lf 141300197744817) (lf 1008918475173527628) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134568226422340206628) (lf 828753600028393480) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3547567) (lf 999890383050309670) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1117004865827602472) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 136354475212896) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 936825693675978764) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 936853181466984510) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 14228185214) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 7527136375461634375738) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 1103486373316771876) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007725) (lf 792716002487304214) (lf 1007725) (lf 1007725))) (node (node (lf 2214731789) (lf 1008889886529028120) (lf 2214731789) (lf 2214731789)) (node (lf 16644513944) (lf 105561572851776) (lf 16644513944) (lf 16644513944)) (node (lf 6241755165) (lf 6493884492663606050824) (lf 6241755165) (lf 6241755165)) (node (lf 3211553) (lf 792723700276658212) (lf 3211553) (lf 3211553))) (node (node (lf 101165338640532) (lf 1117009266290393116) (lf 101165338640532) (lf 101165338640532)) (node (lf 15235326147) (lf 1026943874570682464) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 8781442887394336833544) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 101166881488944) (lf 3457357) (lf 3457357))) (node (node (lf 6778298403) (lf 15033172008) (lf 6778298403) (lf 6778298403)) (node (lf 127557309112516) (lf 16644030584) (lf 127557309112516) (lf 127557309112516)) (node (lf 69826438291503) (lf 8560054939110678544396) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539325) (lf 1071967769371164742) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605869319544422404) (lf 1117018060974129252) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228243499) (lf 1117009268303659066) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 134701315194918) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 14093884496544902398014) (lf 999881586957287446) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 1026906483658653724) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 1008916274808094792) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 6051207670890045292552) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 1044925280483475492) (lf 3195179) (lf 3195179))) (node (node (lf 51129505521685) (lf 1116978477548781596) (lf 51129505521685) (lf 51129505521685)) (node (lf 125908377182403) (lf 136353669906538) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 882780299661443080) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162463) (lf 1044931877553242160) (lf 3162463) (lf 3162463))) (node (node (lf 6912548903) (lf 837764097147093036) (lf 6912548903) (lf 6912548903)) (node (lf 119860593524939) (lf 134699301928968) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023669) (lf 76971720097804) (lf 2023669) (lf 2023669)) (lf 83571944275992)))) (node (node (node (node (lf 1335429) (lf 11543830572) (lf 1335429) (lf 1335429)) (node (lf 10920940888539839889416) (lf 981901278542774316) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912724033677) (lf 1103489670777962516) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 7674593213570546450452) (lf 8523817079) (lf 8523817079))) (node (node (lf 112710479126669) (lf 774702705905336344) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 109964048269376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14899888278) (lf 138002669437008) (lf 14899888278) (lf 14899888278)) (node (lf 3326217) (lf 12348604448) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 837755301054070812) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144299262110) (lf 1117009269511618636) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 6272631650169745866760) (lf 7181492323) (lf 7181492323)) (node (lf 3473719) (lf 855775194571587622) (lf 3473719) (lf 3473719))) (node (node (lf 14966579351) (lf 1008911876090232872) (lf 14966579351) (lf 14966579351)) (node (lf 12027736542807803314182) (lf 1117012562812010586) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108541542600) (lf 7231790286609372577804) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441003) (lf 111063023157322) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 981896874993221643) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 134701985955872) (lf 7449731143) (lf 7449731143)) (node (lf 136905775456441) (lf 1044916484390453268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302673) (lf 109961363914776) (lf 1302673) (lf 1302673)) (node (lf 2523156) (lf 8412724209487914467392) (lf 2523156) (lf 2523156)) (node (lf 12765696389844770185298) (lf 1103509465611436106) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3162391) (lf 747687702794911780) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 954875281658183708) (lf 18143619768329) (lf 18143619768329)) (node (lf 9445602264933595545776) (lf 126457528238156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425541) (lf 7674593206973476683784) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342661) (lf 792726997603581994) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 125358553464872) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 15301689444) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693645) (lf 738667309400621068) (lf 7315693645) (lf 7315693645)) (node (lf 3449251) (lf 1044939574134636606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 119855827992666) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 105565599039546) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 1103496268921569316) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105595) (lf 936849887629803542) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 9150611964845915668504) (lf 3288473609) (lf 3288473609)) (node (lf 172631513350203) (lf 8043699260418551283784) (lf 172631513350203) (lf 172631513350203)) (node (lf 69825498701903) (lf 8559919828922833928200) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326241) (lf 882806693040783396) (lf 3326241) (lf 3326241))) (node (node (lf 12550660253) (lf 119857237147676) (lf 12550660253) (lf 12550660253)) (node (lf 1613893) (lf 1117015867118256224) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 936849886690279432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 1071957878195994672) (lf 3244369) (lf 3244369))) (node (node (lf 6778363941) (lf 1117018059967332392) (lf 6778363941) (lf 6778363941)) (node (lf 127557309112456) (lf 1130485978969063432) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040902862) (lf 8560081960708442816524) (lf 16040902862) (lf 16040902862)) (node (lf 3441023) (lf 127550328864838) (lf 3441023) (lf 3441023)))) (node (node (node (lf 684626317392527492) (lf 126452897923174) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449600047) (lf 981886981804605498) (lf 7449600047) (lf 7449600047)) (node (lf 1522266157645053970) (lf 1103489672254357546) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 141303889002688) (lf 90164651393056) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1220755) (lf 7379472334386467536924) (lf 1220755) (lf 1220755)) (node (lf 864795044787617948) (lf 1026930673317609544) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690018337) (lf 828744803935240200) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 828759099599880230) (lf 3457325) (lf 3457325))) (node (node (lf 10478164982626875768844) (lf 864785690750451752) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125908377215173) (lf 136353669955704) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498665) (lf 1044909887320539144) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342687) (lf 909831590682116158) (lf 3342687) (lf 3342687))) (node (node (lf 95668720124038) (lf 105564659515436) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921925) (lf 1103463281961631756) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 1071933684510818316) (lf 2007219) (lf 2007219)) (lf 83571944439832))))))
set_option maxRecDepth 524288 in
private def p32438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44fa8afc7410d291a2602e808d0d12450a8aec3fd08e544ce1a89132a2b71d0c3a8c7c90ea1456614080d0a2af0a1419146ad81761ab435887c70f6e1a543a2807300120e6a8aac0eb22a1454e4f189e50b9e27b28a8c069050603428a7c3bd08b1453687681b2a297113414885e4a29300cc04b514781860aca896c0df086e44b28a1c42f00ba0d448a1514580ba450e1d9839ca27344e405d51418eb6116a89fc05d07660e8289ec44b0bc944ee14685e4a2731ac487580748d6f1adc05d412f80ba04fc097513781fa04a289ac0bf01960aba899c5ad07d544c62809028a25f43ac3af512d84360ee4342c05d0d0944ae34483a0a2531ab405d512784760a82850d0a103f51ece3e787b30be9449602e820b006e01c2891c0cd01961792890d0eb0e09447e19382a4a23b140422f511b819a032c2b385e8a15b02ec85681b2a23302fc06582b28e7b1edc39e51178382099288ac0fd21e11d2e396874aa2270ccc159468d8d1a02ea888c05104a2443e0e081e88d5f1abc05d50298176117c81486aca21b43b40d6510b80ba03540498073221343ac352509580d24252112c08b0449441e84580ff030d44161828328a2070a0411c47258f9e1c92615c0eb18551bee3b1872d0d551aa637d877d0d51434614182b2989303ac12b90d098731ef439941f383e60c72615c257055d07fe14181fe97f318d45f1c65d0f761f3c3e646f18e261ebc3784bdf97f22f8c615814b17bd2f8e0a1814117c52fe661c8c49027e2fe284ac2832129440630f86348ee31f3c3b850778c4618d4164821106511c8e83b87228f7b1efc3de46b58d6a02ea87fc139057d43f6194872f8e5e1c8a80cd0190cb907ce0cb81f2a1f70c3c16f50f9888e17923ecc7db0fb2420287bc44701a143d60ce8322a1e70a4c2f250a981fe42a2878c067033a04d2858c227017642c437b46f58f8e1bd2877c0e900fd1ba63db86e8a1db1b64875c7b70d3143a602f812ea1cf0af483782dea1cb1f6c39150e3819a0c8a870c2bd21bb41fc31a46a3a1ba1a8a86fc6f721bb432c150509d8f921a8a846d09d054140362fa865d201a1ec233bd08d0ced436e84690808d271a4c3ec8710a14f17d4853878aa1a3014405450c5811601840de90d1044e1b9c376c7c90ded1b9603090d08d1b1ab43e386a08d131d2c05d868d0d6d1a0637286ed0d021a2434a87492189436635880ba8d0b02ec35686b10d021a1434a8745218b431403a50d78f6e1d1286ac6ed0efa1d22869c709054143460de81faa19f27941118996a063012c81850cd81260a7c35190cb8f921c0a864c44301a1431e0cc83228d871edc36147098d121c22862c00907391afe3e386bea187017c01b80dd027e4306038909b8176426c34a50bf851e42f603481fea177054425150b98b2a07ba85bc7c70dc942d6032807e8e831f1c3a050b381761ac43428745073542c63e486aea15f1b540d750ada1361b52855c0bb0d621a14361812ea153066484546b98f921ae2853c7db0f61429620b83f6a1471a24376479d8f9e1e72850c6ed01761a2435a41f38caa194c84f41eb83d6007c0f9509f820a05c284ec0bb0e02426e3e386aca13302fc0608322a12f01a41479095837e07fa042c0650109424e034828f037e0802810c04d20414246312908f8cea42363ec86930f971f2c32e508b8caa194c0b84fff8c3e3ffa18ec60b0c02128a18dc31d01960c6a390c61b06f21242348c6910e4141be8378722a113186c32250878392072c30a50858c2e165c3215083813e10aa840c61f0e2141a68348722a0ff1eec387c7cf0e1d1e0632e850b0f021f3283ec1c5005d1cbe349872ea0f7189c33b507983560caa83bc6930e5e0caa83ac32b059641ce39787198fb61c623c0c7cf0f0141c630d84810236124a388c64b0ced1a3e388832b0d1e1cca837c7db0e1941b615f90418cba4104388506b83ee0b223b7c7db0edd41a63ed87b8a0cf1a3c38e82caa0cb1efc3885063805200ac2955061851608c282fc28904651e0e2e28385084911e628387bd0f7e1e0a237c46f018611e282ec62706120b2282dc06501de01fa82cc1010241415e59d8b470af62cfa82ac9b1163e162458c5053a0a6360c1d88d7c8c9319e43245053a09236141da8d7aa0a3048401481eea09f0a8437287c70e01413605f80c309e9191e3168646a0970be43375049878a0ebc6bf46c58f521b12823c0c9005d411629e90438cba1e3c820c7bf0fa107160e181c50c2940fe22483faa07b18b4321503b949e0bd454c5039889a034281bc6030c1e128281ac67b0c9140ce315864688bb10bc22e47778f8e1dda818c06507aa020a817c44508ed40b603280ef010540ae03283d3010540a63e3875aa04f0a1c2f344a5894a181424f50258a1e19ba811c44508ee02fc27a501d86a64072810c06501e20f44041501f80ca03c41e88080a03b104c22183f2a037197419487cd0f9e1cc280cc7d1202f1a3c38882bca02b188c2568636a0270bf433750118c1617f4807c2fb0cdd40363ed87caa01718d429b90098f761e363e7878ca00f182c2fe90058b9219ba801c4cd097d4006232846d01a13ffe31a86751ffb1ee47fdc7db0fb13fe6085816a9fef183c30285730ada0a440ff4ff58c4618da7f9c485090e00ba7f8c5bd13c90b76328830305b9081e0e38289040d) (ReplayFast.packedGroup 6 0x19ba925cc390655492608d8492a48f1e6c3ba52458cba17ac31b5243838208ca91fc08d011648fa920cbe30c6d05ee04481a902f548fe28e85b2a18f0a2c17690c6a47b01843a490d72146436400781faa477023421d874ea47300740f451bd835a46f4049523780a602aa91ac3f707f60d4c215523380aa07ba918d09d0e8548be10d922d86a20ee4915c39d2453457c03a52278d7e1a82912c1750125488e30c81eea44300e406f821b078601d290fc039075a0e7490ed15f00e5486e90c8f6d07823d9290cc3ad076e3da290bc0470155485614384470bc5484e27992118912132a907c197020a05a2906c5c90851482e2628ff8a413030c06085e4a40f15642ec5205812646f40d7520381de40ae026902aa403065c0a78134a3ff0c9c0c6910ca3fb122427584caa3f7057409a51f981b600fc2038096a1bf08f486f51f7819e11ca8fac0bf055d47ce07982aea3e300dc03a51ef8a5618528f6c285064147ae142833323c947a62408490a3cf13dc23b51e581e60aca8f1c4330e9d410682082c0a3c3019c0ce80d0a3bf0ce433751dd80e6476e8848094a3b301548ebc0fd029e04828eac19f026943c60a890f1003a42d2857c6bf215d474e36d81aca3a3054482d42ab850e0aaa8e7c287055d47360798472a397146c29d51c984f243628e3c3370cdd471614281a122c940e60d09038a387120439051c18a0a11628dfc34b0735464e0ce8067232546f684e86d6a37707ec00b839ca37311348ce5039852640e28dbc6bb0d4946d635c8112a367101c04a51b1872246be01681eea35b0af4387873106511a1e28281ae84bb43a4362868684b7097412d866ea3570cd433751a9805a0e428d3c74f0d6e1a543a58075234b00241cd51a384de156c82781faa3431bbc3a5839ea33f1d3c85751418e9e45028cec2930bcd1af635e8686a33719e416c514f8d161c328a4c34b0739098e07e813484bf098c336825ea28b1d6c22c51338a920e4a896c2db064a0c62894c0ed083e02b288fc6c321d1437e13681bb21be089a1abc65d0e6a0caa1aac35706aa185288ec2930641442e16490fb8e321c32873c0492169436e3da87850a0d43361378209218b036401e824320f5430e3ac87b48d4703643518092a14343541ce507b81124332346c0890d19414e03090a08cef192c33b5051811a44b2344c4370d111a060318680a093062c861503d81c2453a801c43322393ffe138911e8fb7023489947d78c96436a3eac08922151f4e3258ffe8c8f185c32347d18af2414a3e7c05520a104be0c5812e8f9b10c48a247c9811245223e3c27521891efe32890e68f6f194487d47b180aa07a23d7c64b20f51eb61e3904880eb017403a407180ba01c203bc05d00ed01ce02e807280f3017403c45b58c9a16d22d9c64d0b6516c632685b08b5f19342d744c18c9e130204bc089012d089e0458226873f018c1cf439d80c60e72049c08901250fa604683e88737018c1cd43a380c60e8a1d0c063074107ee03081fa87cf02341f340958112025204cc08901310fae04683ea8ce7192c33944bf8c9e12fa3d5c64f20050b8e32882e285c3194417042df8ca20b7a33ac64b0ce908a604582288f43185c81e407f80ce01fa38ec7bf0e391e3e3df878e8f0f1f3c3d847558f9e1d523b4c7b70ed11b8e3db86e28d771edc35d474f8f8e44a239bc7c70e9d1cd639b87348e571cdc39547178e6e1c5a379c7370de51b4e39b86d28f0b1e1c3c247738f0e1dca3acc7870eb11b463c386d08f371ebc3d047978f5e1e5a3abc7af0ead1e463d787908d171f6c345472d8fb61e6a23fc72d08fd1ea639687ac8eff1cb43bf476d8e5a1db23b1c72d0ec51cfe396873e8efb1df43d547998efa1e623bdc7a90ef51dae3d4876a8db71ea436d46838f921a0a39dc7c90e751b863e486e08cbb1f5c32e47b58faa19723d8c7cd0cb91dd63e9865c8ecb1f4432e45f58f6a17d2345c7b10be913663ba84d888ff1d9423f40198d160062343c68700311a0e3418018a21b037402e910ca33303a402390b483ff01a40ff51978c564212844c62d2111192630b8648a067185c819505980aa416281ac6172069465602c902a8a9f18642a7420380d2080a100c0690401081603482048c87185c32144938c36124a265c653099504d6033813481030194040408780ca021a2a6c6190a99155630c85548aa318642a845538c32154a24bc61b092d124630d8490892b186c24a408380ca020a322c6170c890bc632a82f0a22b053c88a502d809640b2818c0f12061081e0348206a3270a4c87b51918b8a19ba8c7c14b035d44368868070a31b107c239518b8cfe19ba34cc6990f6e1c1415251898e261bfe3d786fea30f172413050ef84e2038c193829ea197011c03390ee8def432c37b51858cfa0be480243458182179a19ec3450cce0cf23a9c72d0ea5416e025905a80ff012403f518381120364121803d01254606133917f81d60aca8bec02b072945ee0cd9164a2f307748055177837e45d614890bca2e700b41ca5171850645be2b385e0a2db0534251516b837e07ba8b4c1330945407e026901e8bd30a342f4516780ca012c04146b3874a117a05dc6b3017543be0a890eea2cb03cc8b1c44501a11a36346809680ff053403f5161850e0aca35ec7a90d791d1619381ac8d6302ec35887b70e8a)) (q (ReplayFast.packedGroup 6 0x203c31c84d308f144ce1d283ad26ce38bc0348e1f226638641058810983f009c00d861b0c320e4c60f53c3a7860f2c1db8f98a7873e541dc8faaa77f0e949b35133804e006c89953a3830a02a28dbc54926d1345e0ba91b688a7345c1e393a308a53d3e09f8e0a88af187c33944539a2e0ef41e483c7277e114c22b83a52706009c00d8fdf1f8e3acc7a7839327860e427a7c0671cde01a479580250a5a1524777820b006e44940dc86950d2e1afc370812f03c60034162823b20923ee413a92911e9d4f0e9c683850c5e168268bd3bf00ca4f0c2828d16a7874efc0328d7ca7831724053842aa77f214422a8845277e4e0c1d783a707660e940328d77070a16929dfc3b1075e0ecc0328d88a77b0d441f353bb818a008c0b5934902e14ee606380c5065e0c82411c82303be21da9dbc1dd05794ed69838638a7671e340ef85c10a7946de04a91b702254ec600b800724554ebe01c8073275b0d9c39d8696a757133433b5389a71220429d4c6950e820e6a918d23101294e9e013801b0a8a0e4a9d2c5c70cdd4e8e03383b31cde04fc759521f8696487a9d0c06900ca34f475fcebf042a3c0a9cfc06900ca0ebc1e38d3ca73b019c251514fa29e0af29cdc2090416354a9ccd2ff05794e5e06280671ce63f64162855f1f7a44747f55395841e20529c9c5030f0d4e1e06480c500ce4e1a9c8c2b31ee54e3e316938c9c0b01a403380651a82394409f8e8c99cb01a4033806519ca33e40a48e0499cb01a40328143027a33929c6c06727171204251538983ee21329c3c4a3091213d27bad1e51ee94e162f28574a7074ae406480c500ce13d4316848909454dfe9bf806700ca4e066b0814119fd4dfe0328d129c0f4dfc09f81451c0d4dfe706813b1c854df6011801b024d4dee18487af26f30ca49bbc7350fc135561048d54a6eb006c01285c50b9207c2944c2fd25114dce68782111a214dc606380bd05654dbe109821b1d094db6107820b1da14dae034930e9eaf083c7ab5369803600940f75367819202f423b5365a16a007c85e53638d361d1c1d9839b001201ca9b0c26f20a54d7e34081faa6bb183c30981d0a6b70d2c1d4839aa6b306e49abc27d03f54d56248812681730e7405c81fa9d33011c07480809d1f3a641078e8ea6a70a2412682aea6a3030c1a2534f88364d361a983f2898b13140b8534ba10e42f29a4c2f70cdd1aa613686a88d6b017c0c986b4a68f122c1ad8614a68b007c090534380ae0f7c1c8534187de484a99fc0e901054cf692586388307060c095533b8a224ae4800533985fa061c07f8170a66f1dd43cd85aea66b254408888c8a667019c0328154a66301a4068532f8f761e3429a532d8caa0bcc337532b8b86102a825c67d20954ca60248084a64f1c5c16053258a3a14d2991c66d0cca0d0a990c61f0c654c2e290930a8f271d643c9531f8b860244208c7750eae104298ec2fd0b92029c132437186e20e0c017517d803a45f298dc30906554c6623d900ca62f34dc78783ad1e214c5677e8f130b5a3c72989c1f71e354c4633d87a0a61f14842b9530d86fe0f72985c5950a994a8e33d90888a134a8c284530988ce145a983c7bb260b1c3c15f5303857e1c5c3e28636a603171c30c866ea5ff1e4438952fd82220afa97dc62f09451f4e18787d29bb3090411e8dd8a5f318dc97bc7bb1da71c3c15e4dbd9b7a08fc76952f58a3a14da979c5c703dd4bc62698764a5df00cc03852ed8eea1e4429a52eb8f3616c2916c43724594ba69718634a5cf1c9438d5067a0ce1f7a972c2cb25c71a443e252e1806601cc88487c8a5bf0bec1a052dd992a19ba96dc70f25b3043415f50758c460c0c83a52d78c5a191296ac6330f761e343c385f10a6d4b4e316867b0c89424632585bd0b9e4242968c1cd039e1852967c1bf04014b3621b83510746456c1f552cb88760d442af83a2a593157c1d0424b81d6092c05652c783320bb40b452c58c4a19d2961c4190cdd4b0614082aea57f161c58352bd8b0215ec58047d98fb21ee295dd0090c694ae603384a4a56f147429d52b588020ffc6cf52b397c63fd2958c351086e0edc957d21d07354ab66d381431b1d4aae33c862d05a21912914d22907414aa6019840101291aa611f86a8a54f015409346a981261aa411252a58b5a0fa2951c7850f694a860218112a53f0a2c068529d878212ca94dc2eb063504260848170a157017c855529980b215240f752978376090411246f784da0a7c37b8224a52b09b40dd823d044d4a4e21f855907390c7e0cc82ed063d4a461769060a51f16c4180822105e10ad607580ac855b0ad406082aca51b419439944e389c61744339528b9fea3ff43885289814e061a942d285068d4a1e2269026a50b471428b528383ee3c32940c51b0a6d49fe33d866e825703fc0b4412582560074092527d8b321e8293dc4910c1e153293cc4830e4149de2418490872f145c28a8347238a0d021c6c38d00420e5a93ac0ed015949ce029841b06a60e3a938c4dd099a1422937c483092549b62dc923ea4d70c14170526986fe125a933c309059516ce3ba879b0b6549962408492a4c70e142a952618e4e497e83282bea4bb1b443da525b86be124292cc525005d495e26e84c0a4ab187c31b431f85160c7a929c7bb0c6d494608f8494a49f1494291802e82f713540bd524d85ea) (ReplayFast.packedGroup 6 0x48cc90d85c71a2a19ba3a6c0671cde3acc0c5813f01ba031c062869b0db606cc19291e51eda0c9c1908fb8879b15e4172845106be0f34982874c85cb1fc40c283a500ce01941e082e527863e240ad937d1c7a032405e847285cb06141e583c110da1fc428781f3074a0b947e48cbb0ffe19bc0338e7100d23cb49dc82c51f751ffe06480bd19e10b960c283c110da1fc428781f308a60e9406480c7017a11cc3ff8eab195a0b9490d91e510330ce480282ae85cb019c733818b027e037465680691e4602f4064847303e6083c1628fb105ca0c9419781b30cde1b6421090eb25de37ba172c0691e4609bc65680bd019211cc1fe81f3018e031402d8025063244747e582e50cde33a42e484211f8608cc6f7843b1e96204e0198cea85cb0bd41728d03103e3d2c11f8dee8fff02f41d280c908e60ff443687f1030a143c0128cf3278e107420f87ff102a0a5410793a08fff07cc337806900ce1ffc19783391ec23c0c1628e568fff01a403393711e06395c7498ddb1daa050c06e8033224a1a5c84e87c9012a08ec12081731e7e0ba417f450f818e19f43ff88131032143c8f28f6e90334dc47b583c71ed9204e33e80c707660edc409850f26e23dca409cf751fcd1ffe1d280c9017a01a4033805b004a037c3ff83b3075a0ee41db8813041e20647e88fe71cee3fb49e384731dea3adc1fe841f006e062c66e8dfa903319f406380c500ce143c73982c506423ef2409cf370a1e3cca3ffc7ff1f2a3e5c1e3850f1f251ffe33c867d05a5061643687f100ca00940c287d10ffe35f44098d7b1afe0eec6b893c71a4e145c33e937119b6353a3ffc7ff0a2e01a40328d4100ce341c06380c50cfa0b141908d6c8fff01943e8806900ce00941d783a91a7e34146c28d75278e34ac28b867d0cf24dc46a882091036206430f91010f723fec16287108fb31f64880418590da4ae4034806700ca143c0c28d5d1a6e35840ad937f076a4b5c3ff87fd0c3e44043dc87ef1ff64f14339855f0fe906161d280c9017a06142394d7389d6407269dc243211933666bf83a91af1061643687f12572114c8998cd90309337613781b904863372681c0bd00364e8a66ec68d012e0e6435286e903f533660328bf717e20ea45f74185a31a0ff4287831d074a031c05e806700ca016c01281851afa341c68c8d2d1aee062c0228cd90cde33a42e484211b020abc1198cdd086e354c79480d71c7e1a3266cc0651a5a01a46a080c71a2a336c6a94185a31a143c18e80c700ca06146938cd9204a340c6a78d1586724792681c06900ca34f466dc209102933660328d2700d234f406380bd004a172421082af0466336c6a78e3f041220320c2c3a5018e02f4034806700ca0ea41da8d3b1a0634546928d79037205040c581850cde33a42e285c9084235cc2cf82af19b2023421b85571a9a035c118c20926c1061603280671a06062c69280c7017a00943368575236e05cc17e818505f60bdc158823119b2353406b8e3f007a48128dbc02300364e3c094518d863a008c00d802526ea1ec4911902505fa47a4094513390da4ae420e83a519e60c7481280c5004644cc17b84eb02d544ce3f8886d257210741d28cf3063a40940628182863b019c18e4fdb8282062c0d94f2980d20194137826d1a653bce86e82be9c7f08fc1218d1e9c7b0e1471bd3c5271e166a716c2411a8d33ce013801b0c3618641c94cf1883a11ca675c23f0d1933a606480bd082a11ca60fc02700360e4c2e2838e90db114c434481380d23cac9cf8f28901f203c1e383c91fbd203e7ec83cb1fb51fc63f8806519d6203c71983c71c69203e03287f119d638dc1d293bf1c6a0f0471684eb10d91fc63f883b9076e38fc3f88453074a203c9b383ad076638bc40991b71c31204e0348e1f0416204a407c3a50fe20eb41db83b3101d21b606480c5017a008c0b8816b05ee46340c3480f9c7a49942758e39183e07cc2878ef31c611fc60328cf10fe24e0c316867919de190c1d783a919da44cc67447f188a60194678933300ca203c1d783b5075233b46798ce922661fc4257886ca26701945ee81f3074a13ac932850f1de74e9c9dd480f80ca33ba286c74721ae1b1486c800d21d1114e27b850d08a60e9406480bd00ca203c23b8d7a9aab0bec090480f8a1a0e9406480bd08ee203a6a1c5210a9d21f63078603094521566aa8d42901f114c9c180c9018e01a40328d3f1b0612a442a887d0abe179c6c345758b4a168c29085528a1b203c2bc8453074a44cc1db85750c721eec3e1870f0f0a143428384d51de644360e982c29de7037406480c7017a01a403384771ce63ccc779813f031600dc10581b900e2443434a8325216e4e440348f3304de4e5c0fd4575a2660edc1d6880f0aea114c1d29383019202f4034802508ee3ccc7e793c71de6082c40c53c78a9248ca899d383226612a4443513388a60e948994855895221549e2c62f271944ce06480bd2789203e22983a5019202f4407913307964f1623b8fd8a2670e9406480bd08ee3f6a407c3b70772114c1d280c9017a11dc7f4457588a60e9406480bd101e15d41dc84771c7515d622983a5019202f489945718aea180c2b8480f88a60e9406480bd101e44ce23b8e32901f114c1d283ad076e4d9c7179133101e4e0c2d2480f80d2387c2bc9383070a152470c820b1032))) (q (q (ReplayFast.packedGroup 6 0x4f7e3178576a7bb194483653db857e41fc88041cf839e07042a753d9847200b41fd537fa6fe1f7a9ebc60f0c061272985c37b26154f560cb810502d51a3e34782bea6fb192c9be53d18b2614849e853d38c5a12729e8c62b0ad94f3e2e78b06a79b173c5d653cb8b9e2dba9e4c02f05721eb62468614830b06143d653c78a3a45e62c49178a78716e455f53bf804207ba9ddc5f70cdd4ee61548268a74f45641a1527f8c2e49fa837c2e320de0af22dac51f0b9e16d29d1c37b0aa54e861be842aa73f4c1c7fa5397a4963fd29cac3892723079c2a9537f8f7a44029bec7870f7644029bac3050f7d4dbe3168614a6cf18bc2d14837830620da9b1c1a902f14d862bb859ca6bf03fc0945357838207ba99fc5b916cd16ce32685b90a3a16ca997c64b0c3e490298fcbe30c714c4e3269240a60b135c98f522f886e48ba902c0d7240947ee0cf91faa0f7036483d4fbb81c23eea77ac57b1de934160718d049d1f03849b146a981b21aa26ecd36f1d1d36f66ec8dbca593160c98952bf81ce0a928c7c0dd231d481e21f9206a34708448d1468981c21a223ffc03d0ffd1a0e030868285cb0a0c9b242b185620b9295ec43f25914ade2bd92bea367036c8d952258076489292bc4cd24ad400e07290029fff038c7ff47db886e1f6a3eac0330fa9491e0e482029ed701647b543e7885e0f9a47bc19b11ed48fe0cd8e3c99d700ec67552198b724ada90bc3090f5d48060d0911ca1e304149004f3781de43c23e4c0d50f9113160cd84c48acb159479b520b8cf24b5a8efc047267d46f616792d2a36f066c905518d86a61252899c55f1f85449604582e2902f03040618233005a0fd2123c24711051bfe226828d01a1091e892864d0b6e20843ba808901161bfc12381d9102d449632685b70b8e21d4923923ea23f0bb41a1505f8b26190a814c1bf217940162bf81db0b824a027fec28304093fb6014801d03dd1ab6356800300224aba7f4c0290caa0bc484382f7091205aa7f3c1bf04053f86008839a9fa718442b94fd181be3f0a7e6c34b073d3f2e11e90ee9f93112c2f44fc3a7624d7a703c055025133fe67f8bbf0b7e2d0267fc5bb0b722cea581ce071ac11f467038cff1c0e05046894185830a1f42407c0ef05651eb60c28d850f5a36220c2c185101d2bf658192bd15f9131608584c49f770f1c282845e9f2f011c1ea933e9eeb03a490b4f6f809203f40a681229ed709242a481c103d93d860cd812a9e9b13440bc4f4b8c2a0d54294c529005d0f9e1a683ff07cd3afe0e3905e99e7042c264817092073afc1078cf291ef112426384f491db23b40ec81dd120523b647681df11ed1786317856c8bbf177c06785e09e6f180c2fd86090c1e421c14182009e5309c407390288dc31b843734f2580a602a2791d0d707353c7e02683d301013bd6310851b265e18d275bc51b0af618d43dd878d0f66195c29a4e778abe4d5a682c1751a091b8e35286e303c539ae3398ffd0c6d08c60dc82309ccf04349324e3d898e05aa6fdc18b1bf538de06b91bc9b9302240468dc89c0b19e428b4dfb81c642aa6f7c18b1af303e48744d55832643a268bc413203a49bc1c74d15a4ca0e3a682c2430125340e0d786d90d76044a679c20b1da933c607c911e99d347f40b5418399d2060a675c17519d51a0e04581bd0d0533ae06b809499d30434932885099bb100c04a4cdb8076035c68b4c1f8c1e1252436c069103318bc2b9480d8c5e129a3ffc243012d1fc619d91de8f63088c16e474d80ce40da0c1c18309b64ae2287c0df041e09bc229c74f21561a540028070879b04dc09042e9876a0efc6b842e78cfa1452172c2e51f8e0f2c7e442e587820f0c7ef42b1875a0ee41db8fd2830b0edc1d983b91fd1060e3f8886d030a143c17281830a2e0e941d683b70f62143c0f980c7017a019c032802300360b9c3ff866f05d2056c1e68d5505610f36011801b05fa0482174c0c71a290b9e3d880c9018e02f47c691e5103211ca0c1c7f110da061417283cd076e0eb4034806703063e347358f25058a4ee47da41838fe221b40c282e5076e0f341dc806900ce060c9e18f391cf20b149dc8fbe83071fc4436818505ca0edc1e6806900ce00941738e5b1ca24f1c1078e490306340c6d882431019060e062818285cf1fc40c282e5076e114c0628069004a0b9c7838e97278e037409f818b1dae449434a869b0dea1b6c0d781b3064a0ba40c1c2f503050ba60b980691e0e340c17f8ddd05b60ba47a08275252d0b9e3f8818505ca0edc2298069004a037c3a68e8d1c0a4f1c0c58ec1006e0854038869b0db606cc19283271e3e0b9c06380c50631206e2e081df0586204e97f853c8e9b4e540c243cd874a0eb41db87b10a1e1d341e647b199e632ba3a6c3b7075a07cc1d280c9018e02f4034806700b6009433787ff1cd63c9490c8ce901be09bc75784731f9a062c1fe85c9084210dc1198df310263d321e6c3b707720eb41d981f3074a3fa46618fcf0cde151471b8c1e85cb1fc443681850a1e145c3f8886d030a143c0f983a5018a01a403382e51f2a39bc7958cb7079a3f7c1e18fc70ffe19bc1628fb9065e44742b88fe10ab621e2372c2750dc90f360c2806705ca39bc43687f11d6604fc06e8cb700d23cac7ca850f03e6114c0638025079a3f1c01c874d224a01c4777820f0f62) (ReplayFast.packedGroup 6 0x11ec24844bda21a187c2e2901b0c961eec3dc879d0f0e3fec25e8521164d12f69e68bad08ae12f42d7510d8c9644342678b32a21b19749be84910e2e15e430784970aa20434886501b8c6a15e493d4f4b899e1dd4997937d0eae0f14205402791ee009a207c02702ca28a4013840f16f927f62f282910ae5103e207802716ba16f41f088eb16a525e62e2930a92db18642e2934886b74f941849378804f2e8c1ad8a5106b6009c0b2840f146a059452783e111d625e42dd8a1886b72e8c1ad48eb899a25b21adc40f004e16f40b2864d06b627f43b287bd17ae405483888ea93fb133459689fd173d0d6e2de864d07c20d6c3ba865d0eca1e6c38b87bd0b5e25b45cd8b9312f2440429082bd07f215e40e983530aa125b632687cb0ede495a1adc4d3099a2e6c4bc8b28804f28f40b2840f0b7a0d6c326865d0e2e009c4b64affa5b21252013c5c5070a009ca0b855293fb188c2e28385004e15342a9857903a643821adc16506b60bdc32a8b851772133c59985c524fe2edc4bccb27004f183c013435b82ca0bdc5d1835a92db0afc1fc810d06b246321adc6190caa19fc33785c506b524e632685bd0f963fec32e86910e2e1cd44358b8517722b0c313830905964f94271901b057e0cac07c90ff0ba637ea483c64b0c9e2e623dac1df0c9e40623c9c1d90579103e2078b748eb313345a844198caa00bc15b8f4a881f2bfc0b2848307c21d649b18be31762514c2078be30c3610644ba8bd10f2619ec996475995fe059424183e126c62f8c5d88491120e103e4a387590c962d1420789788eb3251c5f187b50eb21b445a08a4928b625d2483c35f17c60de459b890709aa24e45e18a4d161a077c25490450bd64b5249cc4d50c965192483c90712f225b44fe8938a6c72bfc0b293631762514c1af837f168229245e989751612192c22a9304a8a749dc57f53b39682170c524494789aa134c4a3536389064be61c2849095ff2bfc24092f8a6430d4c1fc52f9a7a62f425d1c48127a52cde5df8587161127f625489fd26412bfe5d88b3723d20d7c1a983f906f22e5432784cd09022e8c9f08afe97c72efc2e08a4897472efc5248ff50b822f8a59bcb3906b70fe41ac83530921009e1c284950b8a009c292835b07f603fc0668443166e05aa59cc38523d102a602780a8964f0e142e292630a9a074c2bc940c95ef134c2668b2691af28ec5d181df25f2124c390811b15ee12bc46b4ad78236125a4fed3b30f751e4e26a87930c961d948328ad71592514c59c89fca4b7496c29d4ad789aa192c3da86d128a62c123c9cad7149a2f0c0ef945326c62c12207ca4d178602440ef946f021a12541af840f0f261d5c2f88774a8df05f49b1d46f0d9949062699240960b13549b14aff89522bfc5828a090b823bd2a35c1df28d52e1e26984cd1649261e0ef81dd130d2cd65c384cf099a2cd25c3cb8709a62caaa37d065058151b626e86729713137490b4b8183be07744c84b37a4a200bc1a9842b03021252596cb37099a134c5964b37966e133c5c44b2f88aa141a4c2cb2f099e2e02494c1df1309249e49384cd12514b6e31b849525b61eeaa35c76528d341943c782c128b214eaa33c49106be4aeaa32c76520ca514415f49938c4645e44c95463845a099aa30c35f021a4c9aa2fc1d913a14c9e9939218a8bb18bc7a5545b8122103c0be945986be043424a5457a8a60afaa2ac3091fea4e5c3dc84fb1ff61eba4b1c96309a613544a25453821a49ba491c4d309aa248a4b1cb2f09ae258aa28c10d092525364a68b3709ae25aa4a6c4d309aa2532a27c3092035513614c901a96432d542678b20a89716ec2dc8b18862f0bcc0688233062e0bc2a24ca1f099a2882a23c1df137d46b618491aca7d34fa424e52bb8b724aec99254458b821e1a4bfc1df03ba25fa821d0432649510e3be8748a883193c2e0943f83be40629a4c655269119ce2e786250ce5494e3d992528d1f06a4347543d83be502aa1dc5f70bf615b24dfc1d9137d0b9607782e4a8731e643a454378eca419459c543583ba264aa19c01f03fd50c60ec89c0a85f18a434552598aaa153c1c49258a85b07744c1542b8b12271aa14c4c90c29509e2e985d101f237eaa12c1df25ef4bdc7fa4793881e1e4c29d54138c42504aa11c1df05792ce60ef82c2929f16e44a745af8a3e173c2d74a17967217042df8a16967328fc2e18b38929f16f42dd8a14927f508c49f84d3129d508e26a84d7162d50860d48356a83f0c241ab5327a64e1e52a0ec29504c1506e22185108d1f0c2434754198b7616e459e507fa0fe18caa0bc1d30579505622183f4a82715ec31a54118b7e3bd2a07c3d7009a0f7aa06d2f72201502e326851d0b7250268218536a66f193428e85b9266d501e29094058c5e1852a01c3590216411c1fd54018b6621d29ffc41308861244242848307f5493632a924ca7b3030406193d893b316342c089d8a7fb161c49d4af587f6110c21548d591762bd425788d4917712a425688baa7f703341905251870e49429fcc2f924fd1e7e3cf878f264920f60c1883ca72f0c249cb53f78aea15529fac0cd02694fce06580cd27b14fc60158021024d4fbe18082c8a7db0dec9e053e388d20342013c02727c54fae30b86790cdd4fa6307856ca7cf16244f453e58c4e0c2433a53e381920fea9f0c62f0939)) (q (ReplayFast.packedGroup 6 0x47a4a309264a8a7241c5ce8a51099a50fa5f1cbe30b7a16e452054499606485a2d8c51d0b614fd62e78a46a7c707749b150438c9a410a9d9c4cd169d4de68388982a6d7193c3268a32a6cf077c9b1d39925e92e2e327864d17154bae3ba851d25d54b5683c92c9a51a0afa2b0c1f70ac14a3e1bc8ad6a23b11849f149db83b2276a861c35f23d1285e8388a26929f253c50b5035809e049a7a5c29126951aa60c1883a87ef11241fb440f88860fda013c40f0d52009c9884b45859e40d2013c40f0d522d140b280270cf625b45568593116e241c3c387dd1e962dd45be910d16a53d2e5a08b49165251b459f4b4d88aa2baa557d36314691aa60b28f4b081e009c55786a9155a148448388b70cba1c5c94792c895eb0dc42a64aafa5aa2d140138907106e2d3426687870fba2df426e867327964f9455746a9881e18ac9b5852105ee17143e8854f0a9a057c1ba8af50d5206fc88e856e9e9705942078f4b25aa009c55688b716fa19343c387dd0b26430a9b1c7931395430e9e593e515653d2e0b2840f12da18ec2e292d50b262d1401382f70c321f447a586130c220adc0f4855306ea2bcc86192b89e9720dc9958a2916fa19343e5872d1e962dba995c4cd16a54b560138b74a593505c2a752c58c5a417a947c6650f4149ce0df8572a48b192c3268bd4a2eb11241fa440f82ca103a887c4d31639436e29085e0a12345d42f0440f881e2d360138b52881f103c5a650478a4215427a5d0910b9e147c9474b4d969a2d140138b2d0c9e2ab47a583e311d628b43b29065057a07644e34f4b8c9e289c3b2906528620af25a6c02716392d160138b5c88f311e431b4b2d965a170c2dd8a26965b2c6c2de8a0e962f007c016838e962b193c3268b82955b2ab426984cd16292ab658b84cf1699241e3268906906f2dd43a6c5bd1451103e0138b7b0b8a2ab40b287d10e9a103c2a782f70d52425c4b68335060220da577c9d70b1a2be241bc54f03a6009c40c862315de20dc581ced30fb92bbe4e392c916e520de5ba93cb0ce91f462e2802101460e243ab440f881e1d343e88579004e20dc5bd49a983b2406241bc37b004e26a441b8b6109522bba41bc8372819233e5b084ad119d26a60b286390f761c3c5be82bd21b64cbc9398a28906f491425489a88fa3171417b85530d53443c0f482b705e1103e7a5896d155a0cdc19a82ed062a0c04207837506f6168c317874d02c22cb42a4857902be1714013817305b620dc57a81b726ba07d42b38b030fa2109c81086a9248a26a425492c4935326a40ec8a028fa320dc0c091df168a057426d84990fa223343ec88ce96070dec41b85c502e62c0c20f90210d52411c962c9c503b228aa823c6391d8f1ee438c8dbb8c460b22354ced11d8e36ec69180330d512c0e213809f0302477c5a280d1093210b45814f4b9e961d360b0815f02ca149429190470e9a2bd27a5caad062a057c0b285c50aa607a484b8025005a1d5c04f80d11e964f7c2d184610b8a1094207c8f7081d3d2e2e28f4b227a1092556c67f12d92a7654e8aaca4e716f4a185245937a076451050dba89207644dd84cd1379430e32a8615270e2bca811c29906512a762548a9c973f0cac7698730960739845818ea31ac23e8c7ad8fad1f2a017c0c580e3076609cc35647eb83061faa5a2c09f24e6107c22780d0966b2bcc178422f804a074411780d0965b18643c18419208e01a406385e50aed2c4e9b386148e9b13d43a64af582c200ba579c2b7057200ba50ec3f727ea129a469c4cd173522d63e292448eaf2bd421445af885203b423b44bd850208ca013c165004d10461c2840b86a60fd2013c02708221d5c25e8a1d165a22d42d7840b23d22e7c5ea835f06fe193c8618b12916b2d148f444bd8c96009c208875720e2136c8f4837f168a12f486d88b7116a2cd45a3910d26f22bcc81188d2a21b0f8c47548b586fe22d286dc64b15ee22dc8868b4311ca2c2c96a90238956436a5a2c38b06ee120431693830926045c01787838c32195415b85250c291d5e3c191c3204510462088b4b0ead28765a285bb0b7a28725a2ca4d0b862d125a5cbd30b7a29423abc4110b5e102c8f48385165a1d5c5d18b9e8eaf193c1bf838506be1dd43ab92c517462c4e5a58a5316260f8c22a932aa58b2e8c5ea440ba58a47a41c28b2d173a19343ba875706fe0e141af8b4907c6102c22a8b10918341c446052c5920e2e6426687650f7a47a41bf88bd1fe910468f48385082222de9d985bb0b7a2862208d1e90b5e22dc20892c526c54de622a8af0a6c72e8c5cd52c591d60f8c1c28ba3168d234e83888d2882322dc8f483850b5e2bdc1bf835f0c960bdc32e8717258a4b54208808f26174b640c352d588aa2c22962c38517462d0a45bd1e906fe0e142d7910d116b22d459488b709a64cba45bc4ad095241c445b518d8a3e173c94792c4916b133447583e3265e12b425490711169443630f864b15ee1d943de8637117b12b425490711179406e5e885bd149d2bfe57f85bb0b7a286a57fca4b0b862d0a49cc47b15fd16be5dc84bd970a47a45d884bd05ee0e1480d864b0caa2ccc49c8bb707c6133c93f867b0eea15143cd85af175a18ac3214f4b888e177c4bc8476897b406c25e835f070a0dfc80d864b16662be41f18f4a927328f459984cf1271406e2de8a3c964f) (q (ReplayFast.packedGroup 6 0x4fac2db86790c0e190c3fbc57926c6077ca16478f83b626da18bc31716f6009c17b86550eb3172c9f54317862e2dea2fac67d0a2d17be1af83d688c7077c31390192846512438b84bb0be90c5e0b082f7004e19549f5867908c646f428a851702be13bc2358421030e049c00f801b062e0c549d382f088c70ab40f58a291566270c0ef82991dad0d76315867921090c2e33c9308857311ac23180d0804f0ae4185802717490c2e15c830b004e0d745e085ef095a2d9483888da8bdf009c18582b906ba2f0451f89db25ed0d7615c802706ba17bc309875909a61e3c25687f720e2124445d837911891e3e3ac84cd0bde184c1ae82b9004e20740b28b8710b64944311878e903b20743ac478f8f1e2bca3acc5ef0c0e184c1ae82b9004e1d64838888511764994248938d023e0dbc5794759804e0ae45b345ef8572009c0b28759004e17bc5f188998c9a224e2409464910b009c15c835d110a187c5f193128bdf0ae401387f702ca0d7432682b9004e0bdc5b58b4f144613742de87870eea1f2c9be87dd0f361dbc2bc918d08ae17bc5b185cd1d7e15c2442c64d148a16f4959481d8572009c3fbc16527651e3e1b992da8eb313345c6435d804e494c15cc35d17620d743c782b9056e184c3ac87f7110a124c248810d0236047c1af8897103a226401784af06de281a442c7f706ba509451e47f786160d745db4759971222741aec78f05720adc309830b06ba1d6444984930922046c08f8885117a12b41b787f715e5221644288e5005e12ac1b78b0a91270d74525816511261334a128a329127292c0b2802717c622d438b82bd03be4dac959475986ba24a45bc8a270c9650fc0b2875886bb1e3c15c82b70c22181c30988d302ca23ac838835d095212b49c684930922043408f835f112e235c449489783be4c9a1aed07114260d7426684d3146e225c508861f164e470c502435d9326187c31b87bb0ee228d426e881f09820f841f1835d1431264e28e85b91325284e28e85b90c9a51ac2668a370c3e405a475c16511a614742dc88eb145a187c8bc898291d716e4326932b287d0d76928802f06e60d721fbc3f71439235e1b7802e91a705945c4878f0c260c2c527851d0b7219340ef946911a61d9244fc4cf16611e3e44f878f0616009c0b288eb162a2e0c5d98a3b0b821204a1f84cf1662188c46b48eb913e41c424088eb0b7219340b2878f142e28bc44c8623164e281c8e18a1324ca133c5a8c10d20d92c9e2c384af257651649814a178a12227a4ead3990a6d272631786150a53149c29448eb8f1e0c2c5db489f8f1e227c51d81df17122ed4a06858913a9227e3c78b89113b2d842dc851d0c3e45e44de47e786be2c9a3dac37309291e3e52589c9099a2d44256878f2882285c44f478f94962d4425689c9099a16e428e878f0c3e45e43da937902c219543f388950c3612049328491023e0d7c77a945d11391ed62dc87b48f1f292c5a884ad1392133432788eb0f1e228e83888a28f1f16e40ef876520ca1e3c1619219021a50d25ccd071113d2d464e484cd0c9e292c0138be3256528c630f928a939305945258a3114662e640ef940d0b122722518c16505ee2d442408907004e2f8c8388a4b02c228dc30f9017112e40543dd87b90f3a3fec8c68a310c5e057c09a84a2946f241c51b8623202d2d460b28a4b11d6187c4948b50a02f147480b4b5196a214748bc89baa02f077c2e0914f08f6077c15e87130f22496a525d3cd099a193c1858a4b0eca2e0480b543586be125a9e6c30b02ca2e6a97ac58913d923ae5c4816511d5497e1908293051e15c2475c8eb145a2de4a15943c949717042dc8a4aa4a70c2c5e2510d8df6116283cc0e708b51e7e30885e08b631e7c2d85009895a232a5c4c30b16f5274e2bd858913a52b263119252925317042dc8a2690bf18cc80492f48f572dd45148aeb03be0af4389879125ea162c4e1430b8616009c5d2830b17620c2c51e830b03be516c5ae47818146061a196d3cd17710c2e196802706162d9c33d8617004e4e3c99687ab0b950cb6185867b0c2e009c0b28907065a2b243c084cd0eb22bdc42f87aa8f031d94832878124ca043492f4781a846289a196c32d099a4cac494945a865b16e433d87810b720cb25aac1df286924a60ee8928959316dc9a448eb899a2d523d5c6170c5a470c24091e924a2190c93283730b3e045c20c43e58c5a128a185c02702ca241c185894f07ca2e1c3d58b8d17122f1a3d5cac9159e2a948868aba87cb009c185894f02ca241c3d588eb07ca41e25c4c7870fba2e2283cc30b004e253c0b2945291d7009c18587ab129e2b6c553910d15a91eae0b294608f0318b48f4864306be15e482145ef89ba133417883010cee17bc3d5450983be516a185c165120e009c5f1830b178e2b2c1f28b8c8617009c5f18165120e514ca30830b20e22acc1f2c4dd099a1e1c3ee9216865b50fc514430b82ca009c5f19453120e518426e84cd28da0c2c47181ab0a1212ac5ba91c316110c2e0b28907004e2f8ca29946128da1374266830b114228a40d591c30a1212ac505430b89ba13341fe877511d61e4404683e5061647a41af81df24310c2e3c387311196213c83c81ab06160c342848781065a12ac14d9140a8db133456a89ff03be1dd43c8921906be47a45595461946a2e540ef8b5328b7) (ReplayFast.packedGroup 6 0x812276c4ed2836132a4ead0e10bda27529dcc6790f414ece22483f2912b22542568a20a74f3fcc2485399891a128a9cac05917114e3633c8642946f189c51b53878abe156c7cc4fd184de3f429bfc9e526f316ec4da50678c4e419c3d74b43a8322f042df8b42a6db1724156536b830205aa89cc05d22714d9e8438202a6c7064c6bc5337887a4d6a993c43126b54c9614480d0a3bb10dc1a8839aa3670f0420191dc9c9313fc0c7918e911b041491f487786960ea41b2487196161cc2434c13f1c91213606f80749093498416f484386060b7a420c43f037242823f9d4110fe520f625691b29073213441c862d10d2223432580c9018a20f48e192b924ca212427a810d09a649dc1bf88770b7e41b241cc84d0c5e181443480c9018a060c420887f1072192c8e192b9108613d4269927706fe21c442bc5bf28c9210642681831076032406291c32572499427a810d24ee0d7c1bf885710824c1ca094857a82221ca426c62f264a4c9c42687fb00ce01940aa810d10ae20442c193daa64f21a4992806700ca008c00d8137095a049c5bc53258c5a221a989d3e50206417249cc70f0ca224e434553099a6e157c6ae52db86060b22964c13705ad4afe2e38c1f0aa54abe1bf92769a0b00ec6824e8f88623a3a955c273257d37be09c8deea41b029c906528b8b924e52933c5b92649498e2e292628fff03643ff525b8cf21452912c0d724493d762e38f5c94ff192c53f4a978c962a5a7f4c2b71fd10e5e33e83968a1b017c28650a18abe428473b5253877a00e4039400780e2001c0fd5251827e3a3c1d986c5025e005400292aea4970aa415380d0a473133c3b25235809202021c7c057071d48669258634a3670444981514fa5922982894c58d13c9443e57484a916b5441e5e885bb168d43ee26e87aea1eb02749dc5085809a021251fc2b11aee28fc6c440ad81d202b280bc52306ee15327cfc2fb030d3e061818b9e9ebb14940f2854e9e9f061c07f92a69e93058c0174a9d953a2b725bbcb710b9e2dda7a0cef71b12082c79c4f3d8236145426284929d9b1204a2e4ec989d6145254bc6510c9a2a5a53fc64f0ca229fa6eec48124a11eb631787ac9ba3199c0c34dbd9b7a3cf46e882431d9137566ea8f411bba090476b4dd59d9a08f41218dd49d9b370411f8ecc9cd70c1416f4e11a20e19ba6a5c22305c134667728de704863d6a677c03f23652ed687a815a9767065c0828134973300a491c4b8986a600ba5bccb371c223d3c6774b63937a07dc5ac400da1d200343a74b37964e341c0a28e46964f04e409d8d18844f16b41134b1586b20fca586cd611eb6083c78b4b0b8e4a0b7a581d38725712b261478200956b189c9334a9d86062a6a530c3050655292e1f88424947f0eac6be4a3b8262055251bc2bd21f6499a509c309142528ce01a8072945f266418189a693b7276c691936d1d7908760ec821c943b06842524a1b9eb63b9411e8f48941b014c89449db941a276a4cac309061e265250bc61f1cd5143e030850e94270c3c5304a119f02141474d4a0d842a082469b4a099ac63d741078f1a940f3fcc017811709252816053842694072a7455a48af860622ba4edceff26da352a4c9c2bb06a91ab603186ac91d7015c09348e7861e2962451cb1108aa2d22081c71d0fbd040608081030c2914262848eff0426352a411cb0327c91fde0fb905c8f57443c5ae45098422086c69b4463a6fe115a0b0c16117c6009c33e851708ce208c3d543ed8b1222420f8c427246a0fb481f416182c2009c3fb84630f1e142445181f1141212bc5cc41f18c3e07c447248a3941a12bc451450982c21fdc23180270f1e142459b83f7161a12bc83888e691cb1204a33446394521fdc5f18b7502ca2d4c472851d0c9a118c55948e5a8564d9a46dc589131d235e50184af11291fde5f187f7149e2f4428e924502ca2e6c5eb846315b119de33b88bd89b614523fbc0270fee41c4955478fa4f21e3a3fbc0270cf22f8c31686430fee2dd218bc62f0add058601382f70caa0c5c30d81610cfa19bc45e85ca9027204c15e48bd862e0584411c655004e186c17b867d117a19ba2f7c4a323aa12721fcc3df281e42d20b0c161062e009c0b2890711ae208c2f7878f0a3a188c31b87bb07f2124c23d8ac887f317bc318810d02360b54411878d0e1e236c1af836f24320fe40ef8f9f146a0f8c50c48db9f1a14cc16148d7862e058431c88d38f761c3c462ce67057d208ea1281f08f1f0de42338721090a145c3328425207e144a1fbc1df281907c62c38a0a82c3231418b861b17a20584932848120e20594086811f022e124416a88230c0e0adc1fb81f11f3e3b943c783e31735208e1af8bd10caa2e6c99388230f1e077ca2e83e3099e294c9fa933682c32f4430d865511a60584932848120e2470c086811f09220b5441e835f28ba4c9c2ef81df1f5a4fd452948d38c261244390925106e620f457948c5804e0bdc32a93eb0b9619e418b88bda3d2107428b48bb818202fc190478f8f1e286a45ac57d1799217e2c38589135d17bea128a488a77136c90b4317862e2f8c0b2802716a62df45ba8a290c3e4cbc28e81df10be18dc26785790b0e1eec58e8aeb0f1a119c2f7853a913b192c3268b78910b2d4c2678b1c90b70c24194481d8b12269218bc31716f62dd401382f70caa))))) (q (q (q (ReplayFast.packedGroup 6 0x2d601b8072800319f419284f70c36035ca2e947124ca123c28b8515176a06d409b8bdf10d2200417d866f1cae00041f680b506661fe48c190cd19ee1a9c10a82170db606c40c58d0919f20f3c2a2859f051e4d2c31582d6816b035ca2e9265176a06d4a38880117be186c33e82fb0cde145472b800107da00f428b841d10d2111419284f7068651d41d2837f079e02d42e5823b01261a9c36d81b1031a062c68040b5827e2422000c67d05f6152c000834304b207aa000c54b10d219f428b8515088a035c19284f70666425c3fc86dd0476094c00081b1016a062c87988ff0066052c83d820f1ca123fe20e808f19f633e40de8d0b234634241e7947a8003094c11d87f901ae1b5c84e8001012609b413780331a651b762a5806d883a172a000c6dd0e121b5c84e86d50ff2152c20e80d7011e022411d825301260a7c000806d28f60f3c683814119f208446844801a8ba49945da81b517be04dca38832509ee186c400823b2096171c47f87cf07d91c1e0d886db0e0d23fe06b803d01261a8435386f50db606c40c480b5031a062c07f812b05b64a5c47f814b1caa0bb473248ff9a024b1c67d4801a8ba2ed40da88011ae60fb2434d381029604fc730480191fe06d45da867d24ca145428b945d0c3633a41e784f7064a035ca2e94710cfa145c28a8bb5036a23fc01e8801048203cc4348cfd027e05049608d4899fb24249608cfa92130c940a58e791cc2086419980751cca1a6c0c689089003035c4008093238a1a9c36d81b1031a062c680814b1cc923fe43481b5176a19f428b947128ba0c9427b87f919fa35cc1f6824319ee23fc10a8217079e34226b9d265036a04dc02b8b9899fb035ca2e9265176a06d409b805728e20c9427b818b03621b5c84e918307da2e665cc812090d351749328bb5036a19f428b85150c3635cc6c088688ff31fe40a5813f1cb51fe63fc8cfc9b030e94674cbdf088a51e4a3948698cfa1454a37866d0686068407f8ce887db0fb40a5886899ef035c8c190c50d4e02d4484c6db03611fe60a08d5287db34b40a08cf6836b06d430d867d24ca38fca378514879b00a409041b59c7e1fe41f68d73064a13dca3880d7036a1b5c84e867d24ca145c28a844528ba186c330866d083a51cc1a3834303423f7c2398d81121203fc0b582ed09720f347164909883a015c86389089b03015c2a591b09213023c12f8fef072215146c089089fdf023c12f83770b953f7e33e85150cda186c28b84450cc251cc7ef83429de300cc0494d81811e37546c08ef09fbf10742228fdf08e53bc669783b71de13f7e06081a1064538fe33e92650a2a045c047861b0a2e0fb422282fb0336422ca398e112646107402b8e3f0b8e11cc1c880c1005a3f7c12f8fe385da08e27efc02d25e538fe33e92650a2a045c047861b0a2e0fb422282fb0336422ca398e11083a123c2e585450cfa0bec1a3924927720b5a6c0c3b5079638fc6a74b45899e257a3fcd47107da499445f811b12750fb66b9832509ee51c406b81b50db21da48758bb50cfa499428b945d01120e941bf83cf28d23f7c1f6811b168a25bc4bd84b78b1223ea1f6c4f7064a06d436c8769074a3f7c36a867d0a2a145c0cd87fb0ff22374800826b1a0e0fb425b4d079a0e35f46c0818b086e1d3a7efc4b31b1135ce33e85151ae6145a738c1c524652ed633e92650a2a145ca3880d728ba0c9427b8e71036a1b6436b90d721d61da484e8fdf1ae62ed27efc0fd1a53053c8ea4bb58cfa145c0f98515033e03f4033848f00ae13dc5da833d1a523d4614391649a530cf41a082f905e603cc17d819f00ce111430d849b1326454401781c51ea211cc1fe8385012a23b40198d289ea30e941bf9469096623b46964bb58cfa07cc28a819f01fa019c2478057011e186c7a882fb05f20bcc1988121093641845da8293051e264c01781c51fbe00cc038890328d2024c1db8dd49fbf38b4694cfdf1a5138b601e91831c5a024a7efcd1d1a624b2c6934f518cfa145c28a8347050a4592738c67d0a2a04dc07e91d49caf4b0ca0d4e53838e159c10047db897205aa1e6d11500ae0e9406b808f0fb60f3403781b3031651ec2a28e531cb6086c73c4e5387960edc73843cd8066035c1e6814b076e3f6c03881b31cae394c34e80b5047e1c2414f43cd8066035c1e6807103661a7405a818b0e12396c72a823f053d1f6e019911501ae023c36c86d70dba43ac3a887090fb601c40a5813f1caa396c11f826d053d1f6e1d2920928f615142a587db1ea20f2c7b882151de13d467ef821b1ed91f6e1db83b91fc63d443ed8feea8f7015c1c885cb005a48cc12f5061a5a24182890d121053d51e61798f60a8ef08540385475867251ce337841d239951b6a36869aa8e349940b980ff0cfa145491f819b19d151be9968f60a8db1dac259546b86a210dc1ce5469806601caa33c0bf019a11ca205c443081551860ba8972932700b40158992a8bb19f481085168e7f06e40fd46ab8e7e1aaaa2cc04b03de07a42e3854ca8a703c41ea847723be11bc22184288d0f039434354438a42164c2a75441838e0a2485e543f818242d2a1ec0ef21a150d60248126a85b48f41ce942b8022005c8295027850e451c81351c1875e4702a12c5bd0bb1506e1a99174a833510c2ec4507888210d4283541180be018416653cd8522) (ReplayFast.packedGroup 6 0x282268dcdd926e6346a68ec20d042634c242ac85526763aec68e885526763aec690523581e248d29c9ca7906062ada9c8c97f13414cee42a82170432083469a4d1d84223472991c0ef25e7013404152ed803e00b41c952e9890250127fac1d320810b767fa906905b94b8e1bf927a976b2ed490b52c386fe47a270ac241047e3852809c5c920253a6e26a94209cbb3a6c09f8e5c9d77084c10d82191d75335686b91dc99a333549618cd1047a335a961c23f048234827e9c6071fa549666c985331b3d46be2ab83a29a8f435c1ce4d1f8e9633e266accd51a3e090c6a3511f8b8a4962870c5c50a99307e1c28c1f24c542ee2dc93e29cab162472a4ab989aa254253dcab914f613544894ab989a2133448a4927924e13542688ab89fdf0bd47f7822d16693fbe0b3802e97070bd488f826487df1724153924b05720fbc2134af789a6135c48a489f95ee227c5c14f318b8e0e2c9c84c7b84ce03ac0554c5f8a4a07949314bd9870a4f049ff920c96ff0bbc30a410f821e0afa5bbc30510e229825b8c6630a2d2ba65fd8ae919892d8e225919c8f9344243e448e18af62382574c3b3197527562df89d494ef038406f8c8c944308ac17849c58c4643824c3c059235e0e4a279c4f30939260e4c3945f14711db60ee87be82274b8c086811302aa0574798876d1442260c2fe85f7093a136c30b861b138a18645b481dd02660b4c033812d14ee0c048338b7e94ef17f42fb849d09b6185c30d89c50bf617fc335866306862ba45bf906714ee0bc4a2093df16ee2dc40fb8c7a95d318642268287249645940f58c5f0a0a30f24c1d2e3021a044c0aa861702ba0b4c798876d1442019c09686190bf617dc33586630c3617f425486230c6a1eec3dc870f0e320b3416581f506020d0c15e8133093a2f645b1898324961114226933f27be2ba42ce83de93072f6430c861b25e6260a5b1c6630cd60d0c0fa85fb0bee186c5b18f270aee11349258a289e4f186430b859c97b3186430d944696c72f649c98c4a9443019c09686190bf617dc33586630c2e186c2fe8b5f16ae04cc24e82d30c464ba416682cb03ea2d8c18093df06861134925847f144130ee1a182d28edb13dc30c86170eda169408992e3026e3cc46258bfb197600d406e83b7185b51b4039476da5c6043408981550c2e057416986630a2a145c222819f09ee019c09b8f31074a3c9c7f784b30ed61a6c3b68c4b17f600d406e80728edb18642fd866b0cc6185c2ce876d0686454414393de8edb18642fd85f70c2e4b0c147936082274b8c2fb85fd264630ec08992ed25c63cc4282937702a2328c64e83d50d73186430b85a482274b8c09b8f31267642ec6328c5502a230b407c8def0d821b2435c876d273a477c602803b02ea044a9cec3a507aa12cc2828c5ea1774b8c79885f70bfa4e7485d8ca2a73b4eb4818939ca75b186402581ef038207ac335866923be40b4132539da5c604dc1d283d326ee054464c8c9d1936141421884b326b64e063a08766a6ef17dc2fe84a2a67717dc2fe9323a176310261dcf310cc613dc28b8c3b2646312c8188c3ca64703c497181372676459c8ef808318aa3014018815101ae05d46818c2c9877198c28b84f725c63cc430c861700824c8c99d91df0b4a04dc6518c1102a2035c0ba8d0318754cee97181371e620e941ea84b319461d9c0a886bf1bde30ea991c6190c2e312c1ea85a4a5e7077451152e38c2e4b8c0a382d718814bb630c861b16ae07744de52e38c36232a96dc5f70bfa127273cd15f23b911fe2e08e7880330d3c23f8018a14f429c29a504f8cc6413c06852c38cc640e4149933aa58306e494bc26f03f548c684e8cea80ef457c03b52198e821ce28d8c41b07293f5e1ee83df1fae46a620f9236a267036c8ee8401246144860c88d78a1fb146c97650cd81c2494a862c66320f713c428a50438b72410a830c623243129de30b861b16fe0c3c53b504f89de4cea7f7cfdf0cc6145428b84f120013f962fb85fd093a11141ef4fdf8bee17f49ce4fd781da03a41ef4fd58c32185c3fc4f318c32186c7978b670c2e186c2c48b7a9e5f186c4e14f278cc611b428b4877808621da378c1dd281915863148560843b1bc410e4f0981fe48fa261c30305ba0ca4110941c86b30d6426183fa9d873d842654e7983be2752732ce570aed398600f91a8815f013c0574e57851e4d2a72ac1dd13a939462e3854e9a5f0c3c311858320d64b8c8804b1589122c5242ace5110aa34ba728ce51041e082c76c4e519d8608547844e41864e09c48624e3f805a009400f82f7166938b60df92329b9f06d410a912088af137422b4d0381f2062c68140ad808e02b26c0c48124ca124402b91d69ae7499402b84909a930c3c1704d338caa50a2685c44d21e5342612180d9209d341e38282a095a717142aa4a5d95a60c3c52e4d01887e44ca67ec039069a100c9d68cfb81aa01d267cc18d01ca1ada67bc28d04712dde5bb8b7e99d318a40fb92da97bf0b7418190fc976b4ddc98d490992123cbc7ea855f1fc924264848f270ab23cc2484c55d0ab63f5a47fc55d0abe3902400cd9f1b2a368421f81b906960ea485047f990021fe44f54801900227742bd89e29003160c2c48bbc8ff32f142bf8bcc8dc7162c5e246dd807a090c37187fe84a7083c6e741b5806e51da0d8c21b00f1)) (q (ReplayFast.packedGroup 6 0x1782824cccf2092522e21f8da0a90b0d646d58ccf01ba36740c480cb00ba40a4a2082051b26365c2b38da11b5a10fca1e90eb204602d21accccf01965234a4594851b5a333c06e8d9d03120334065805d18062ffc84a8d93006e4f3485e944100e2155c2b58d9721d6421c6d0943d245a10f46d183591b51522e0658d991b9f333c6ce832704e203748148d931b9e08ec11e8d97038e08caa42cccf01ba367406594851b32086c7ff8705205243ac0da8d92a90b333c0cd94850196522ca46c2191fc5522e6d48441212a364c8249489a882022c6cb548784920abaa42c0cb04f2365c0e390bc80ef15641dc8077074151ce13694731b31520e2ab913ea90351046cb547fa85a0864a3ed0951b254d6e218875f21ae4d6a2c7cd9f0696163aa3dc6ef0e963f32a3cc28f240e3652895c557074a3684031912a8e7f082c39f547784be08f410a8980a8eb09b411e82a0a8e303cca388da4a8e703cc6d294711b4236440778ccf01e636940699250a8e310c46d0546f826e04fc09a8d8ea25b09b411e8dcf225a0892898c433226134560268d14a8db03c48b38d930412366c6cc91eb28bf0b146ce400d8ebe1d6c361800ca8bb019407780d0a88f05cc0b45445831a09c43a7543d811609dc86c5439a84a039466a875f273a369a729c26b04da09bc1398d971b2a394c6d65171889a112c6d48da3011a36440c790d921ae50948ee4e619b3208540738273040e0a8411e8d969a67071c0df82f504ce172412f81fd005a00a4034818702d634cc6d280f3282a484c0684d33838e00a417a81bf04ce061c0b58d910b8e172411d8d970aae0b6c0db843101ca34cc6d68279288a0e941d38e611b3d34ce0e381bf04be2ffc6c985570392072c8b8856b1b5650e46998ccf1b46086401b922ca873071c0df825f28720be40c3943d0666366aa22c22528421be2a1ec1c7039200a41788168a873071c0df943d04bd26266cb8d931b32097c11e8217131150ce1ea8086a85b038403a542981ce117aa12c3af1b4d1e9e9038d95037e1e9c86b91410aae080a8a0c3b3214310fc1d0458f8ab2367c92c83ab252650e42c75053a866020a7f1d0291b250c7e18f8d96801f03c400783a522cd003e007830d81c63642007d0311b5609f421f855f255645043d385db0e0a03c40328295285a0a940c4830d1b3a003c7f18da9214211141a8929f20a6368a955c2110412083c6d58d93199e481c8188da4a40f157c21f80e71b4e36449ce83af234750843af51418abe10fc86b86e9073a005c73b50f381ce09f4107908187663402829cd991b2e09d48298ccf01be34041d690799b3e102e209840aa0a7365c13a81bd0abe07ec37790311b561d2c95e83b51b4d40fe22290f2801f1104794800e9fc706dc0de8d9705163f8a007c55b042240fc045800f1b2e468c176828b047608d281fc26f00c2414c84681b7037a08ec9488d969e53063c6c84c0185ee061a396c0e708621cb41ce90d70ebe117c3ccc4f711ed1cb61a48591898e40fa270ce571b350a8e13980e70862018c1d8942909c24aac10882171b2a364c84b8d911b3a06341519293069200441a88f292282368c28083fd22ea36a2151d42909c24aac10b8d931b2208446ca90971b3a06340738273054608ec218806321ae43640458ebf1b2d13862708211042e36546c990971b220c9c6ce44e1a85215641d8827301ce10c40318c010542511c1ce874921ae1e643be875f0b1e164490385db284a41e422f84d3288a1f2c3ee872d24da436418684e12101511e13980e728520a842ac83b10862018c00883a10e92435c3cc877d0ebe43642c885db284a41e422f830d09c2134c3eb54298ab20ec421887052843435c1d0529b9b364a360a8921d999e408e1db8da69caf36440c7818d1b52367424c849b18062ffc8118e571b29474616d8224a047431c6cb8da1176605446678da7076e04dc03390231b5a482481c5023a0464af4004921ca04710fc2af81bd011609f4033806118062ffc850839d041e082c86b874b1b32364c34f8f3721b22ecc09b921f00e636446cf8031031e06346d48d9d020a126c24c8333038a4a6c1aa802e9e6f03746c84d1f9a3e36ac1068d9323a2366a68fcd1f1b413bde0778ea3010d347e9018d9f01de022c13e80610abe10fc1a58d911b363cdc0a88d9d010e0e941ea839d1a3e3692751c1511b35390e2af834b087e0e8a383d0ef064e06343834d7785fa02740c34d13a0464a343c94a91952235dc1d98fce95230e9c1d68d8294bb12b45ab4a5b8436085477b4a0194ba0c0c54849f7959e0c0c54749ef86120c3c52d48b3916627bc1878a0091670c2418189f6915f22bc45941439d46344c0a18e42953b284c54e48e78612239a701c1430292052c701541d85ea282244ac895145550161a59292a7c701fc691cd23194145ae30c916aa73b10c428283af08bd4dce630811318294cee02c8394a5c3035497051b1809e04a275dc0530c32186c75d517380ae04a275dc3532361376630c861b003e45ca6e2c0e1078e117c89780729a47044c60d4c2182263082690cbf702262f7237dc6fb08b5337e855850d19af00541cd4cd399a63b9c78d820b1ac5334e6698213041a348a669cebd043234da504c19905e1094e1298a0919ae08446694a098426086c6e242539bbe094c66f45098a12) (ReplayFast.packedGroup 6 0x177413d86950d0642dc39f8d9287f715ac6cb83fb1b4115ae21d82070e82155ca5d8da087f70a3c1a887410dea10ec2d683fb252a364c8d792ce87f710ec1a887411b3246bc7fe43f387724a4a097c0f31355042e09781cb1ea2042a097c0f700d236546d082c5086e36746d1812f2401042e6c88d9907f636541f98ccf021604fc6e743f387f63654085856b11ee0fca2b5c12d085a072c15c91b90ad6368421b8da3162a128a1fdc2c51b3a480407b812f07e7368c21b8da0825f3e7c91f40f78396008c01581051b1e368407b842d087e10f421b84311b5a36a46d18da5098e0fcc47b82b902170a44149945f1b2903de6c88e43025e36b41fd810b1b5220340828d8f294203dc0c59494825f042c6d48e43101a36840828d8f294203dc00e8023039604bc6cc917b1b4a36440c59251199e51740778449216a368c09b808d215504be6d0812f1b2a157c0858da91c8620340828d8f29424aaca5b923c9c8704bc6ca8da1020a363c89592cd1b5a157c1628d9d050a0a2c6cc8d97255651e43728da50dde1d2c9658e431b4640746cf52cd825e365408292cd1b1d44ae0978d95020a363c8958dad259b0a4ca2f512b821636a42638da3097204bc6ca8da1020a363c2af82c5259a36742d6828b1b2d04be6c894a5296a0a246cb808b29420a0c6cc830d020a363c02f828f1b3a064486c86c301ee0074855812f026e333c8958084901b008c0e580d3293603442228da4821750ac6ca810509b6042c014880d040550ae0828d8f058a3674a158d99297e072ca5c8d9aa97f04146c7828528bd0fee0158029011602346cb83fb1b4550ae0828d8f0326528407b830d1b2252fc6d6942b292b5254855542b8052022c6cb942b19ed52fe18681051b1e064c6d094a1297b157c955923ca85704146c782ed28bd0fee225823902ce0fea91ed23d28560e8aa5dc351074552e61998320a96f062c6c854b58052080aa59cfff1b3952c61e58da6a95f3ffc6c854ad89720feaa55cf37199d52a68f58d9aa91b52341098078a94f072c10882131b32517466754a1a94209aca52c029217952866ca827b1b3a09ac0e5832304ea365c13d82ed1b39527e27e84331b8944c60c79130a907526ca36d49f00e5511e21a827f21b14a1e0308d9701161a543a78d9b23cf36740c88e571b1d1a0e34a87410d2e0e948f583cf1b3a36846cf8da704f60d2c1248d97037a1a0c07b91e7050e36b421f855f0739479e1248d9723d6367434d86db0d2a1bd40e591e523e60c9411d8d91044a052c0c682db288e06b2124c281049143de107884ca1ab36841d28da726b6400a81fcd9f1b420d2c2188063074a526c0e58449207e36b46c890d500ca03bca2e915122b20a146ca8d971b3a157c0c68d472879435622883d8a07f112422881cb050e51741ec4ef78972139a732c0ef222515a61ea80f3039601944d58dad2406367c8188d931cca36540dc8da10ad23bdca3645698ad239da732c0f307aa414a4d5c28721ed1bae10482111b2640c46d546b1869610fc1d48557073a1d2c34f80390d1336442eec0dd029601ca2b4d0d51c851596794843f04f2022c2b285690abe23fa2b4c08b04f210fc031949b0d611596031949b0d6e1d2ca41431185060abc11d85cd0aca10c46018bff08921bac6d191430e861d24376877d135615a4a208d9704f216b434485dd04520b6c1888d9d098a39924d5c207040226066cb81b7044f09e411346eb8aae1bac47fcffd1b291bae2ab855f250e36b22c7cda701e211146d08d9100ca072c4c08dab076a034447f8d9901c6163c81f8291051a36746ca8d97031a0c9ca50855d0dca1bac36d91e70365163e6cc8dab01e236846d6902122ce364c10b858e91ff019422280f1039636ac0688da122a20a1c6ca88ff0ae252844d5498181e211146d08065039640c46c989811b3245649018d971b3e03448a8834b07520a1c6ca8dad1082347ca36d46d1b1d2606810903101e211146d080650396367c1a583a901a2366c7298d9101c60a546c9911b1b1e062c286843f1b5a0a441468d951b2e097c10489808a1b14341cd4981847a2602a51c1cb04d609cca2e8d98a94308341088d93205a3662a4fc3c71b4d52763b19002a93703946c85499874e46faa48c137010d446e0a880868397446ca4881cb290b0b146ca4249849247ca9b2d2d10471412620984729d47523403c4359a8be363a0e5c1970396363c1ac8dad1d46333ca4690491b210d6606590bd1d4636446678d8f027e0d62751c19b019642f405f801f216a04cc25241cb817e032c0e58d8f26ca521485e801f1d4642d29b2c0bf019604dca469365199d072e05f80cb217a007c0e58137216a523466741cba246368406590bd003e02fca4280832882365c04581cb040a06246d6843f04f217841d28d9107aa36940728cdea92b05046d35485a922333c05f80cb217a06fc6c982151b320acc6678d9b042a366419994851b2128760ce8a1c86b30d6488dc1991b390d666c881c71b2e09dc1808ccf037e52540458d93006e01740c480dd2182525c88d8da91b56067c1ac8d8ea92f10f46d054959b26086488d8daaa92742f46ca5491832e363aa47c55d1b4152366d3814b1b214126a208d9704f2022c06590bd037e364c0e5801f040a17340c480bf2092020c1d28da1087e337c0728da507aa))) (q (q (ReplayFast.packedGroup 6 0x15a2216c3cf209106f66d0829304b20a946d6843f06b20d441d1839d0e861bb415982ad050208ec6cb81bd044d0e8e007921c862343446ca42599b423694218800f199e0ecca4d81e306b2017412c83111b2e0acc6cd82851b3a479ca10943c8623072c9b8915884b3078c0e591511b2a368412c8dad050e03440338d8f1b360ccca2f42598862003c66783b329360d6402e80f7039609f412c820b1b26366c1998d911b3a06344c48d97250e50f486b839d001251bc0394259801e333ca4d9080849b510484a826683c7368406781e3055e003c66780f70396093433682591b26082c6ca81871ffa07fc6998168849b033c159824998062ffc12641e386b236840078ccf18062ffc0f18da50492473c8b0844b1b46450c3a5869f0b1e00dc6c98259049909262168da1001e333c1ac81e31b4a526c1d986812762033c6018bff1b5a39dc6ca82491b4611246d485651b2e4d4c159824d8fe2366a124c42d1b420d640078ccf03c636941d9949b27621a046d68e771b2a0a4c6d583e10622113a0f1c29306b210b40678dab001e333c60182a523ca110c6d682af1b460be40f18039006e367c6c983cf0a92096493f85a483c708ec8f2824d1b2a078c6c982491b2e16b43e341e3a6b21b840f1424d86a20e8c3a186ed03fe51044c041e386a208ec60193590372210437381e3074a1bb429685a5044e4fe41268d968b1f0ecca164527806e0ec673c807486b30d646ca85571b42157c2ef8dac86b3155c7fe42938526155c47f948f0527366c1498359018e444a1acc0691b2a019c1ac4293801e333c1498213043251f46ca4293852636b40078ccf0396149c6ca83b122b2365ca5586e5216e1a54751800f2962333a293c00f199e072c8a88da1212a364c79b800f199e0ee401b842d24510ec613e800f199e10b41d88da10a1b0ee47e143b1801e52aa149c1cb050e03440e5812f1b4a003c667844b1b4636848a1874b0d3e0f24a4d82931b2a51fc0078ccf006e51f2149c00f291a333a007c5270aae163c0078d1f1b31003e2c785270aae36840078dad0a1a36ac03281cb05263694223902101a2367c148828d07560d2c6ca8d970422468437242938b1e149c2ab8da1001e36b42868dab00ca072c21883b105260a44068844b1e52368c3af83511a8d163e293850d1b5603bc6cc80f11b4a36841d884310aae42cc8d194288a4f36842868dab1002365429380c1018603bc07894a71b323694859858e8a4f36842868dab100236542ae800f1b5a364403281cb0526337c6cc42939b2a003c6d6806503960a4c06884471c863692149c50d1b5608446d0855d001e36b46c8828d0526365c6ce85270dc9347e6d0800f1b5a14346d58d9100ca072c66fc12f050e446c1598da501a2368c192949b08620ec422683511b520e740c785010e8e435c36d875f0366116409b92b51317013485a4801801e4f346d645278dd21c147ff400f8a1a36ac00785591b41003e2868dab19be36948108da70a4e36540078d93041a2002007ccdf1b4a368421f850d1b5640846cf83ab06960e743a490a30a4e3654078800f1b3226246cb86e51a3e366c6c782c51b3a0a1473249898502521a293c527040e365c2868dab1ffa3f9c6cc825f1b26085c11e898a8a4f14342e6806501ee15c44c4804b037e00bc29385e093131734286857119be3694810904728822622729c27321b126262868dab19be369481092591b26368421f8d9f07560d2c1ce87430dda03c40e58d97131206ec8a882830886368c157823b044d337e6d38da10a1a36ac1d8949b087e36448d1939c8b1f09bc21883b10aba50a43af90d70dd246ea286cda10a1a3664729858f1b4a526c6c88fd11b1e369c008c431031605041d78fcb0022337a7e5c141075e3f2a286d03f0a1a36b281fc58f1b4a36440e5911b1b4250e46d1450da406367c077903f292236842c78da51b4e0eec21a949b1b223f446c7818b28720d2c286912b094940fe9018d9f0b1e36946c88da121aa50e46d4903f1b4544ae6d184492945163e7e880f107aa52442c7511b88960a1ca2e50b39b2214146d34fd19b3603dc0e5815102693f2e0c5850c9ea310c41d391489e533644218844d1b52509428094289c8736846ca826f00c6526c216920722e236b26e7cdad0896368c2268da9284a0d440468063293610b40e38d9704da3ca485949aba3f636a2406c6950dea20346ce80c1259e364c34e8709040e365c7e58d90901b03049678d9301a6072c1008207036e44b46cb47e5806e1a2239fc137026a4ab2375cda704e60c341db8fe71b2a4aac6804345806e09cc1868d0100ea365434a80690dea0d122b4cd97031a50f21a2c1cb04e64a546808d97264a3652152c3451b4e36ac6d085570dd603c466785691b321f946ca820f04de3644186814b0e7e01e47e8869d292e1c241528da9064a0c9c9008d9c868b1bac22383448fcb03048b746eb9b4e36ac6cd85691b321bac4068ccf1b220c3422381cb02961cfc03c869d0e1226ac068806702aa1f924d5c293296520361ea8087223604dc2c7c58f09491bae22381cb101a365410786eb199d203614893308e7f0edc6d045699b56111c6018bff01e60a1c90a856908e61a0e6cd856b81e647943f885c9055d15a62b38d950ad2333c2ab83a5079e369c6cf80391b3647ac6c88d9d01ba) (ReplayFast.packedGroup 6 0x3cc1998da51b2204fc0c582010e9e1a540f6800521550806045831e83db064c069800f28da333a0e5c0171b1e3674a4281cb1b3236740078ccf212a364c01b8193002e363c6c8813f01e636940c880d300ba51046cb943d21d6520a0e5c00f199e072c10a820f03da364c0df8d948397005c6c78d9d290a003c66781cb03f700dc6c981bf0326078e06090bc8397005c6c78d9d0322003c667805d0326034c0f180f703961cfc86041ed832603040078ccf041e524a0f1c0171b1e3674a449484802f003c6678d91002e052c6d341b58a0213a200bc01703c6365200bcda1036a1d040c980171b2203cc6d280d3001e333c07b83b308624af48ee83a11b5a368c2ab8fc91b2e09d4356818f1cae26aa0f1c1b50e82064c00b80f31b4a003c6678ffd0aae3684a38913e836b369c0c9800f199e005c0da8d950d2a03cc6d283c70fca51f20dac6950326005c6c880f31b4a034c0078ccf036a084c1058dab1b26366c6d383c70296494c6cf8f6b1b2e09d46d084311cae1ab20dac193002e36440798da501a6003c6678da7078e052c03c40179b4236640da8d9504de003c667820f03c61a543a090b7074607b410081fb002e0e7a0f6c00f01ea064a0f1c00f199e36640da8d95041e064c06980f7039604d409b929b00f106d607b81cb026a368409b8d990326034c060800f199e078c34a81b51fc5078e09b8d990326034c060800f199e1d046cd928d205203d48ee8d931b4608540da880d0aae3f3483c4193832636820dec039077a50b20c9c193016e07b20c9c1e31b2a064c6d28201037a09bc0078ccf041e0c348118fc28493110c21642018abe09220f6c1ed00ce096421b82011b4509660c98da5037a078c6ca826f001e333c107830d247a52f4124c55d054a36b2100c1931b4a003c66781cb2192408c0c98da5037a078c6ca826f001e333c107830d1a0236b4152828d0aba365c37286ef216e1d2c34a839f001243da0f6c1931b4a06f40f18d9504de003c667820f061a363c0f68557040236b415285790a1a10f46d482c51b3a40e443e886c840306f40f18d9504de0c3410041ed837a078c6ca826f061a07b46d68201887e52f20f6c1931b4a06f40f18d9504de003c667820f061a0a942ae83b920a2368c7e48d970dca42dc34a92ad00f1064e0de81e31b2a09bc0078ccf041e0c340e590f31c860ecc2188dad1f86155c0f68d97051a03440338d8f03261f8c10041938322064c6ce41ed83c636540078ccf037a083c1378431061a0ecc7e1855721e636b472181ed233a36720c9c193237236a2100c05d234d07b60f18d95011610c40078ccf076606f4137820f061a01748d381911b1e06f418684e083c706f4186800f199e078c135829105120a3c6d68d971b3a07b46d284351b420ecc1008d930f4e09242ab85db0bb219c42d68da90e5a368a124c00f199e06f418681e30512365c0f68da51b420ecc1008fe71b2507b60f182891b2e0a446d681bd061a003c66781ed074a08046c98249043636ac1e78da11b4e367c35886ea84930a246cb828f1b3a092412c8701295d0966045830d001e333c02e94451b210926148948b1b59080601b821500ea1a74384947483db078c1448d97052236b40de830d001e333c0f68dab043608046c990df28ea16b43828da321d6102c9108d9e840306f40f68dab001e333c10d806901ee06fc10093951b3e0f0c4d74201837a003c667821b03c60a246cb82911b5a368c2d68da1077226b20f6cda103da08042058da28403078c1448d97052236b42d681ed019e06f40078ccf049208046c983a3068909260078ccf042a364c100c1bf253107b60078ccf1b3e0eb40f681e30512365c0de82951fce51dc6c941ed83c60a446d6843f0512033c0de830d001e333c2ab81fd0402368c2168d9f00720d2c1d681ed245508066d68d97052a003c66785ad03da26b41d68d9f2532364c12f823d131907b60078ccf042a364c94c8d9f0d62369a0f1c069037a003c66781cb03da36948648da31b420a4c0f68da500d2072c0f191631b51078e0078ccf204610dc04681ed1b4a01a40de830d001e333c0f182a51b5a09cc10086852272155c01b92cf1b2508060078ccf01ee072c0ca81931b3a363c1fd81350d2a04dc03c41e3837a0c340078ccf039603442238dad0ab209cc82881e31b3507b603481bd039607b46d580d1049236841518dcf040109266d58da10aae003c66783c9037a0a8c6d6844d089636a46d1914321ae1d7c8018d9083db06f40078ccf1b4209242ab85671b5a09cc12c81ed052708547f141ed861a003c667858f0062002401c80370f9a367c6c987490a9206fc384912703d909660078ccf0d2a1d048a042499b4206f414a800f199e072c9678d93006e08542c7869d0e1239841008dcf266106f60de8d9883c7395c0c98d8e837b0d641498dab18062ffc6d081e304b20a946d681bd089e11cc2b2868307fa10fc0078ccf0502365c1248415083a368c6cf85ad075a0fa48ad839c8acb0d441a58da3085a367a227c3cf1b3e0d2c0078ccf079e367c01c8da7074a10fc1ce874b0d3e1a22188c473230a11da0dec311052636ac12c81e31b42003c66781bd1b4610b46cf83ad1b420a4c6d581e304b206f46d1842d1b3e0d2c1528dad087e0d640078ccf00ba0e7486b94a9056636746c8828101ba)) (q (ReplayFast.packedGroup 6 0x2b06244920f09452a8e85a83dc9407189c31b87bb08131c943db424fa7862b020bfce7d05ea29d417c8e7d02fe102455182f908122b6c1878489049e180c43e8ef10939093e73e82f505f20bf418d8ecd08122b6c18786671da63b643368a0324fa0dec16985530bbe093c7c38f450b522b52501ce7d05ea0be417e831b08122b6c1878ed30912280c316849d09463bc626d812d20cd3b6617c86670c5e25e482f8a0385a6280c7c14ec5826221f23f2c7e5242d102617a82fd0812136c73e823b1d8a2df2769c4eb08113b3617e82f505f208ec7668ecf97a616e45e34ecd9d6e3b1426d84089d8b485c3ee87df0fc21c3c38e8735057a0c2455a937b0656417415f8def01c60824363c26f21a61b1a75bcacb1d4716e456a4e8591ba16e44714e7d85ea0bf49328f61081139ee2448ec324c927de31690891b02128a13dc6231de509de13d82771df9236691b825e82ff27dc0bf926e911f236445881a9111d05fe24482f505fa3b0c0bf89f707fa12441bb9175081139de30384a29753074c9ba49f78b762dd24f7cd2f16dd25c64f789f682ff16fc5b386671d9225c426d817e92e30bd417e8409a41e12920bfc5bf05fa0be4937810d02fe2e944b7926f021a0be456582f50352453c545417f8b7e196c5678971175206a415f87150da21e140bf84090a1539969fe896e9cc3045408e802e8d1300e4344401181ca004272ec0e52739395e30d92e88de3162437841b181be06c2729c2fb21e9058629681609c8710dc9de4e4181e62a826efc4312931375e0779052855703cc1554dcf81aa51a267dc03319f5370e09e93629b5b12046b94dab832e427a6d4c0ed2351369e30d8ecc9b4b192ca0f422f856e08ba6d1c1c71fd136863108eb69b3f199c7644d9d81be48ba593c13d164d16c62dc85b09b371324a014d99890241c4265816a9b2f015483e4d9582a648d26bdc23f1de135d622190489a77036469d4d7183324a7a198c331238d2a46146924287570eaca024415882a2a441db83af075235d220ac4151ae20f041dd8d7a9ae33f141e38d70882b10547e34d93823e045c2944d9187aa0f4c9e04d8f851e08126bec9c10b122d924c0c9812111351e6a380269aef1c741644d478b924d226a2c52d0b3934ce314906a9a5318ac9e8930f22ee350a68fc09d01e934762e684629a2304741c084949a1f1484987914b0ad910b633e82fb250a10b2684c36f0921337e2909262999f18bc9f44c038b92493220ac4151fb12ffe2cb9032965f2b2410382f0962b3bd41af94130f7624e43dc4b03979a173c5e84afd9cba3562214c5c507e20dd42144aa1888e11da530c2091a1128c630b862d162a1852083c1070575284604590b0940b13ac8fe840b0a2527665088f82935b128c07e85ee93575104102828f05e1262618d8f8293031204932849100ae0e44015849d1a52128a47fd073059122d63118bf890d3077480c47d98c961e1c3eb932f0e6213fc19544f98fb213e427d933c88b710c422d46ab807e0d9435580949083077c7694801860a4cbc92a8a310f8a13ec40045038c96124c086914f0a0641b2406c4ad24a91c46182861f0fc61c4451887e10a06200639a8a608fcb1f743928e6a8fc713ec5bb47a78c9619743958e6a8e931e84169473f89a62cba396c43124a11c060c581ae8a570084295906326891bbe33e919a88770dec56940f7887603da375c029005a2c5c88f83928dcf19f499640b389661d9c3b487410db20e6c05b80b3035d1b9621e84ff07361b869c084b28d630c0c1878aa08d5b08548ff4699887213fc27346898782392487685dc8d0b17a48ce82f08d0749747a6468181fe05aa287c04f0155005e00b850f0b0e2762287c8b517890b0e0ee850f058519c633886811a22082c7424681842a082468746719cfa34341078e7a8be3012c04245db8b724baa2b4c5691e763bec1058d8c8ad334746a282191d8915962f8900a8a1f4bfc29c450d8916128a274c66720f50086015802102411386088895488a7110c85241ed83da377c6e1823d1bad113e233842a885b19f496f441595220ef46be416985f60bcc0b443fb8b9211ca1e4c0f3205d050e4348142848b09148c482bc87470de424b43598b8e154a1a2c2231a910c7e4ab84d516bd0c362e48026854b186c33742a38b922812149c83916050a2607f936a84b3038c729420182ea39020fdc2fb068507b60f68f4304823b620f6c243047e3b3a0e5c41724ea0084a0a419381ca478a07bc34d2549005e57e92b7161d003e0078d95002e363c07b819328e65202007cd9b002e003c07b827b1b3a09bc6cc83330217055416840f781ee368400b8d8f001e10c421f843d1b4a36b40858da881ef072c0f68d9501ee005c6c7819301a6003c66790971b2608546cc80f31b4a36449288da081ef005c6c7800f199e080400b8d8f296e072c0f68d9501ee064c069800f199e01740fd90c081ef064c07b808b1b2e071c9638d772521080609f8d9083db005c0078ccf255a07b40c980d304b2366410083250d3207b40c980d3001e333c038829300060a22100c1cb002e363c10094b705110a4e00b94b71b1d0a2612c8d99002e363c007850f199d09660f681cb1b360ccc10080171b1e064c6c8818b01a6003c667805d08a507b60e580171b1e064c069800f199e01741078d991b36) (q (ReplayFast.packedGroup 6 0x3472308c6110c0e183430985731e961e7a4fbca6708aa29b24dec59906fe190c332927a92fb186432a8783279125ae30d8101091e365a4b2c525037e153a4a6c0490105217e65186e38dc6217c58089318b1a2772371cb0f0dc627aa497c02702e124ae0b6826888bf012c0df845f03c5249e528829915b5248e17a82f092430a64527481d903a255222fcfe708be24847f3436980860da2490c04b1241117e22f81bf009607bc2909458924306fc85c481d89ae2c7222fc3d308bd150e565881d15b1117e8bb81bf1fce012c0f785430bc110d621a845e923f012c0f74723a3ca033c391491d8cf23b2248dce0722e6154a48cc05103dd22b653384af1159245e3258651153524562cc864692270cb45d849119de2252426a8b32921f112c1fa4317a06e0c5a486c0d51a0111de05f80cd08ed101628d81dd080923fe325901883c7078c04148578c5a167241cce15001d1db601a80dd028a01c2393c08b04da4362391c0f308ed1c4633285168da32c0c5eb45399c86456c8ee44e9898a3d842494425884e3c942124487890e0482202c57f0a7105fe97c860f24c505b60be82fd02fe25ec0b6817d02fe13a417a8405150e20e40868722880b1c442029265021a0bd40bf817d0da213a2202c40509d11c460be8b7b02ff0bf417a86670e2205fc53a471591fe0caa0bfc4e902fe101417e86670e2225520bfc16d05fa0bd40bf84e90cce1c445428b5910861c9c4de871d19d113a60be84e905f22b62274c66705f20bf427442e390864b9c674417f85f205f40bf82e315b11b463478a9a85c71db40b6817d02fe0b8c11d903b057e1c3438a90e50da239ac5828bba8edb05f40bf8e6716f51c8e9328b5e82ff0bf417c866702fe13a63888ab282ff05fc41c817f02da199c086926509d21e842c989bd06061db45ab44e985c605fc202c1a9080905fe333862f0c86164c171817f09a2193c17a8997151621a42dc8a92880b0c0c391884282ff05fc17c8abd02da199c17a817f05c61e842c98b85171a06a453e89cb03ba3e02171c2fd02fa25ec33382f905fa24b43d0859311f60bf417a891b06060bf43b6896e82fb24340be84e9121e12a49da858d05f226920bec85709d220e448782f905c62a7c55984e910ae05b40bf82f905fa249c8e182bf0e2a1b44386876f0ca241b417e82f90c464c0c488892b15762a947a6817d09fe101426049118b7e2a9a171c16d02fe0be417e8927121e215c27482e30b574b0c54f42e395560afc38a86d10e1a43943b7865120da24947a6862305c64c0c2d584ff0981243e0b682f915862436274883910af0bd40b68a8505ea215c0bf84e905fa05b453d890d05fa0bd448a8910921b215c17a82f914b1215e17c82f514be12040bf82f505fa05b453d84e91232244c327939f095224348e192c3121e215c48b491982fe0bd417e816d14f613a448ac1a9057e05e638a86d102f1242e1848a6891eb4084a2945ab8b562ac2466c6210b0618d2457c5951a8521265ba85bb16391b1e7728f5b04123c5a274c10d24ca1b1c274451f8a3e1582363c2f90d8e399c55946c7860608ec58586c6907b0b4c0ab46c78606188c38d87310f7641dc16482cb06560ca46f780e30d8d20e618188488a771c3428a8ffb0a7520060a08ce08fcb0cac61c91008fc72a4c2dd8a6c8fb316e49be47a781e242d2388c48113ed17ce7ae8af48a07077440944e985ea29d20b6c2f502fe0bf4274816c89f30354977449f81e250ca18fc481093d0b7e466811112ad05fe3338ec905f20bd417e8e7d02fe1224560862f05be0c7c2f9864b0f4e1f64388850312320c24a328af709f2243c2c091c31219140e28188008e230c6c18487108fb31e9c2f982f905ea0bf40bf8e7d05be0c7c32584890fb2242c26a94648fb3192c2448a0328ca12a449047a78be60be417a82fd02fe39f456082df063e18bc56187a711ea24523d3c3090c9612243d38a8328ca2bdc535849125f20d7c77a8a808f4f248c424817716ed17ce17c82f505fa05fc73e8ac105be0c7c317861d0be625ac5448ac5175e248c181894d23862bec2c08ef302ee41822f9c2f905fa1e9c2f989308f4f0be417a82fd091205fc73e82df063e1e9c2f98303123d17ce56082f905ea0bf4317848902fe39f430e82df063e1e9c500883909aa519441e85f3115e4994248810d1d86045408e835f1de62e246d085791eba25c23d3c7a71262298c26a865128c91e9e18d8711123e1944a32894d238624f42548ed88e2306a46218e9a863f0c7c4be8bbb15ba2a6c26a81a91e6d0c7e509831f150e49940868848863f284c325831f125e1354449431f8c963a6c3f287e312390b7e73e82f905ea0bf40bf896516c20b7c18f88e70e210c7e18f892f0f4e2472388c911124a1c443ec42df8c9613543e590e51a5e239c16f8a589a5f192c4738e9a92cb0bd47b58a7091eb259469788f49ed72b0417c8e7d05ea0bf40bf862f16c22d7c5ac8d2f13792d865b08f6b0ca229e27b5cab712b213540d4939306ad3d0e18192d49e6f194418183569247194449147e58fca2472491c76520ca515a490c4d51246470c4904ac185ea0bf45604f2989121282778c4d309ae25a23f1c7e30f4d3b6626a86230c6e1eec3928ed9123e210c4984ed989aa1edca2a890a9cfb0bd417e8e7c9d9b0774a2d4e7d8c5a) (ReplayFast.packedGroup 6 0x29945038e4b13b9281e70a84af15de19f42c38a650af2369c79e8a0711ba34345354da7952e38541e283bf0b0e163453285791b4e26d44c7930511f5392e290862f090236b48f4837712f938565328dbb9cce4e7a535c67d24ca3b2428b811714d5369e4ee8d038a423432577c58d14ca15e449885211a1a27946818aef136a188c9bc84a924810b762c68c4f134a0b744cb49318b0e24c2544c61b151125765099264928b25742678944964b13445924a6595d616344e148a594ca40544524da1824a003a6cbc1f31a01364e58485bd141535f6386871920b935ce24489c89ae30afc55a8139272d0d1683483449aa314a42b74d3f86ee20ea69ac6510c9a27ca697c4cf143d34ae17e93009a3b0dd48704ba197424c3a5e5cbcb0b762cfa686c38521c1340e326912900cd340633e900e99d3171c8254ce58c9619345e94ce1a0122d72627cc4f0b1a2c2453382231415313e867898e988747f427683f4936326c426b88f08aa3154430784909873171c2f949e98c9a27a22c1c9c30b062dba5e1cff1131d2eee06080cf08e916062c089af0b062c1a2c0c58d0b02278a5d7cbd30b762d22197c32f23552bde2548b5c803b00741c58baf0af2405c30c854d0c1e18243018af695af0dfc56b4159820205625d7c5790aaa153c1c5888a9743117c1ee4b8986de20ea4d0cac70b0626825bbc207259e09824e8c9d10b062e825b0c15702b604640414b5f89063b0a5accd73005d2cde4e3858916d52a8e00e917d15452cd60b68266934f269c2c48ace962b0e1c249849106e6284a1c3c4850fde284c1c38496940f183c50384929617098448c8264960b16342c389e09607512c6be44798c3e133426e847895ef28c424a4af583420342579c16513952b86439834295bf134c58c4add8c9619345e14adb8dc62b6a541c48b1391296e07f8122926b36247a08a5b03fe3dda499ca83126624d256dc90b0f761c3c540ca8116012b1609c8d029183230457d4ac185ae10b2349c2bf09b61a4c38648c1895a230255dc4dd27552a962688aa4956319f40fd47c78f8e36ea555c4eb05cd2a963e58a55a1ca1eda216c42d05cd242e31186348f3f1e7c58046b192161ac452a490b8606242a11bd2d1046d2a6e30d900e8c43146c3108b14951312044e44a878fde124a541c4d109ae2b7a499c4cf12652a069db89ae926f24dc26b84d515c124de49b84d3126529ee06091f687db0fb46864a6ba8ce05c2534c2bf14c70434944481b86be206a4c9c993072101a617e806892d74604130408181de0202202d2ff0809006e00d896a8dff006c37f497d803625f2518c01b1b2d284e00d8e608be7006c2f94a078036364a501c01b1ae110b600d842c8dd7006c3754529803614a24e4c01b1391280600d90c8825f006c097490d8036413a1f7c01b07dd233600d8fee9117006c927488780364f2243fc01b274d21e600d8b3490e7006c925486380363d22428c01b1b4d211600d8b889077006c50342b980360ae2418c01b2239207e00d8af28833006c20c48158036447a1b8c01b06e1204600d9158900f006c94f439780360e5a3fec01b20711fee00d91c48feb006c8b240d1803603423f9c01b200100be00d802e8fdf006c7f947ed80363fda3f5c5b916111e7e2e08a0a8d53300c0b042938652088414a931c830717249fc40bda37a22fa034c5c9014e099a033c64b162101962d1854e804b0dcc248402381e6454200dc1831076006c05e938f05260d749c4401b8d52006c01280bd237a008c9c7812700ce01940348ce5166d1aa605e8025237a1fea13ec27d12190c761a583648617043477940bd902a02f435442c384122f9a0a1cd3f1a5608246a840bd817a0a4a063c1111de502f60a182d7266604340638887260e188c31a85790b1202f443940c785861eec44388cd10f2031c44542c382860b5c38780250cfa4ccc00d802302520bec086831d05821e4c0ee881f10e63f7c9d241439426050c3fd406980d2339471040258fd6009416842b388620e6a063c067257221f426d879e804b009435440c58c9e48e2012c851004a1fac06280bc804b4da401240bd80ca4c32012c025018e02f415982c300d2019442a930d10210b0e01287eb018b1664169402590a2470c06380bd00d2019415980c5004a1fbc43982c306be49dc4038815108a218c26b85bf0c9e21a2161c8730fd6019c0328155021a0b4c3f6881510f2146c1614025804a1fac1698851023649a494787ed061621ca3f6c59714010c2e14a806900ca0c2c062c57901890c2e0348851102a21e44228ad7249207740fb86290a3616fc1af847b189e429a064c2fd014e172413440c590aa205202dc2fd0b8e4faa012c7ed00ce129426d887d02e604dc418831d0192031c06280bd0036009431693830566128c27b835d0cf2184c3f9927d0642179c18581ef14622054034806700ca016c33881f71c963c0c69a8f011e163c140c5843f01ba0c1c046919e8fe720c49bd887e8fdf019c0328023003604a40aa47ed85a61fae3f58a030286284c3fe87ef238647a49e292c30fda0d7c3f987f494bf063c0d7414380ce01940a14a1380ce01940ad47eb80ce01940ad81430fd5280e35480c70c8e165c41880c5064201a44458879102a0c249414a018192031c034862b270921b610a8d408f3f01a443693df0af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159632b85648d33007c3754673831e1a6232dc0e32889064e0c78192836b063c0da465981c61c1a31bc431238117ce32890188b0717142a7457b913e499c5c3898482572d7c1fa80cd025515c602b8394891f18541aa848f071d154600d8bf88a87022469d431f8ca635ca16ec01b11690ad64a388a509ae2cc211bc42d003b41c416b401b863e006c2a18521003a0ad42bc8237120e2a5c01385c702c617ca11bc2b5003608dc00e8ad70a8625e43d585210af20b722a1c8c1003510ee332866704c10ad615a831f846e00748388850856b15e411b801d056a41c42c142b591c618bc6878512846f150c11b82b5127a49944a8843b021a12b49cf42378af2006c15a8543046e18c43c79265127a0434672905720da133c15f870d1ff615444cc857117660c7a2b8c4db09d6485c5ce45518cfa0b9c76484db173a2e543398b928a87006c96182b487f3220c9368874856b214400d85830af2436c471920907f1095e12b82b4846f33fc23382368877238446e417d94521ec453a401d82fa15e421d801b003a08dc00d862311424abc32c865b0af514be4a284d7164905f600d843b003a15e40be823786f20f5a0bec631003a05f400d843b0bea15e4297854319ca188c67f8a210f0e277438d87310f7608da297c71125c510ee2c1801b10a225e440e801b10a214844bc857919ca0b764e188490cba1c5c15e879303a639445144237978e0c2483b417d82fa08dc16e92c300350b762c1843b19c205f411b8619003a006c2bc89c30fae0b74483857103b228a221dc58302fa08dc00d862325ee18dc0e987bb115e16dc44e878682fb006c0be84a6846f006c42891c319fe214411b8ce50c461d9483282bd0a5e274a11bc85111322efa0bed1c31221007611b801b0aa20dec2bc90e10a4a10ec2e2817d003a08dc00d86e10aa115c641b90188aa308dc00d85510ae24abc45048ef936623cc47749e9899a250a479c4cf11e526ce26b84d11365254e4a984d7163515c640e8551846e15c40be88b719ca006c1bf857924d215440868ff491c7436c2c0829121f115c60be8ce5116e197438b8a290f26270a11bc01b10a2470c11b862310a205f45f185710af728844fe8b3a8ae308dc311885102fa2f8c228865d20da1c5c08682bd11da2f8c24b8a2106be2cec9828a4088cb192c4f4417d803605f42bc88e282fb15c400d846508ce05f433e82f910a2120483d8ec910e60d1c6c092fb0af633fc4509464944316244f288fb136a147426b89d293fb135c4b749d3a63251922b8c01b0af215c4471c7d711834b0c2c14571803621448e18bbb0c6243e42b887f890a32d9c2c489c28ae318bc2bc85e1287615c4307860926951b864bc8582894f255426a8b5c82fb05f400d86310af2129c3fc85c725c5129e2c1817d82fa15e430892651b5a47a449e811503e621420bec63105a6006c2bc817d0fae129c23085c908ce11a44e9867f0636230464b92dc894f15e400d87d70c5e1b84253846d08ca2a8c2f7860f13fa1782253c579094e1f5e7ae852121221602370c01b026e18c41698557074a15e425384f708da11944e9831b1182238c7be87d707a23dec3708fcc8faf0f744d0917d23fa05ba253c62f0af22eec3eb90f9094e50ec2b8925f1b4642f2503c15d01fa056a4e9c5790c22129c17a857924be288406849898926342450944a793a6129a3f6c5bf1635129e25386118bfe1842253c62f0336507411687ed1766129a471c8c113111f5e4718237166e2c0c3eb49d3826627460cd84a4934f01f407a457b8c9e19345c5857b1721268e58c84cf169d268620583dc91c718c44714999934215ec2c489a2803b00740f4496794ba23224a8c9d313a12526838893d8c5e12044d69264926f2aa41818a6e926700ac24585ee92630bec50e8342925318bc8b448e39362162447142dd8ca615e42448611281e0b7497d48e3a0aa135c4a847d7918215e449487d70b9a136c66748c191c6269c18188c09253187c84788e3932a16244b848c19332162454748ada4e61fb2452c94712cd1ac64948a230b7a2d922c0c62f261d104655c8b5685bb04c44e442378c9619349f38adc8037160411b82dd0af214847288a650b8e153480b81f30c5e006c93242dd85ba0b563188ada846f104416e8631114a2b6c532861b0c5e1204725907106361ac416a8c97046e313c7a248a585ba15e4532863115b6340c4568d9300ce12048f48a0512665192208c4110af2299416e863115b6340c4528e4b14d5229616e8a650822009c8388dbb1182499408682bf0e1a1c5c3e28a55114916363119451260513b657184d7127510462bc8a6505ba18c456d8d0311c6163416e857914ca18c456d8d0311c624cc24188ad0cfa47a493784ed021a104428a82bf1d86136c38682f31ff61ebc28b8301239a0d0a471ca6505ba019c6c98892915b0b745328d930af218c456d8d03126e019c449458d927a135c57242dd94ca15e42c6858705ba385425789dd0b8e3d7480b895d11210a962e482a485bb0b745328e4b126122864508b451291228626b84d116510b765038aef0b0e299430d863105ba12bc6868da720e222b445888a111c6088c317848124ca36b48f4830305aa0c6c08b83771e8a325c968802e9a1b2a5c5f18a8b11ba47a48388bc71cca28145528b8c85bb0b74503c5870b1a) (ReplayFast.packedGroup 6 0x254c087c849021d05f6311801b0c6a1eec3878a690f3a188c00d86350f761c94020817d0032210c27b87c50e6a1ee47fd8173026e22044418a9317a6059418493e5242e216c5ca832b0882038c13984e5233d05f60be85c700321e74311801b0c6a1eec3e287350e4a0bf431889c503a6130c2ba8a9282fb0104838801916360104838801916b6010400c817d20e21fb20bec4d3008241c4087c623003622745fc401980821e7420885351672006409b801b021d00660be853508222ce400c86230f3a006c31a87bb0e1e0a6c6cf81cb26150a6e00d86230c6a1f1439a87b90e323fec4298a2916fa2d4c4e2885b27ca485c2e784e309ca417414d823082fb14d42088b3900321e74013817c8823006400d878f16ce0dce23f8a2882fb188c00d86350f761c940be40198036010409b879d003214d459c88a9021f255431186350f8a1cd43dc87191ff61eec387885316fa0c2442d87e527ca2ad42e9810f0ba237ea00cc0190f3a006c31186350f761c943c787e6803322a429a879d00361934020813708220dcc99f8805116a188c00d86350f8a1cd43dd870f026e0afc0bb801926362daa1b9c481092647a41b98a05056d104631186350f761c3c09b88c50c9a4cfc20888b49163477c69b48058c4618d43e287350f721c647fd87bb0e1e20144ac82bf0612216c3f293e5284e2ad2208c019082116a63e985a91a9122ae50291e8915314d400d88a78c46298c77941cba3fa13ac0e585128af7188c00d8d9f23fa13ac28981cb0616061a29ac01b0c9a14d4450881d0d7914d63ce857b008204dc83881730c46006c31a87c50e6a1ee47fd87bb0e4a13dc3268849114e22d4590830927ca485c42d87e50ba617440c78853109e14d2453c1650fcf210c53a479d91422aca358c10d0c46006c779457b8c9a006c2bd86b111422cb449f88b48af715ec326801b114224fc35ec849116915ee00d8041026e41c435e86230c6a1eec32686310af62ab442487868d7b1af400c8b568d7b1934a2588b500322b7a358c04120e2006c32688490f5622d2345c0331c6d15ee2e3816d0c32194c8c545758b8e18644cc453581c6467a257c6310b45113e8ef920304d10e1e2d18f5c869f15ec5fc42b7823604f4509424f98be0e1c97c41d78c9a147429a81618fce1a2a09ec2b7045a507434040c78b8a15d45694041808222845ba40418082006c47088a1018e1af40eb40c791c212bc4508aeb0036075c47080c71142188c31a87b91ff612b4471834f02c2093c2de864d17f2188c00d86350f721c643dd870f11c2234c0b2813d0b8a0dec233844f23320f6209ecb21057e04f455a424f91ae28b49f285cf0b9a20dc512416191c2188c06388a103ae006c47186b10c9a2fe4127879d11c2006c31186350f8a1cd43dc87190f761c3c469816116d622c498d479d803611fc479434f804e29c2127ca2313e205840b28d2f141d075e45080c70c46006c4fc86350f761c3c4d140c7818e010645088ca8033188c31a87bb0e1e0afc4e280410f721c64a08879d0c9a16e428e926d2576075c1a788b50f66043c2688018818f093c470801b1142031c35ec6230c6a1ee438c87bb0e1e3bcc97e813d156a2562063c623018e2492127c01b049e239445386230c6a1f1439a87b90e321eec392870f05fa05cc15e82bf2822074c1a788c90b8e130c454801b049e239445386230c6a1eec3878a690f7a05944618849018a231a1a7c0410c6a1eec3ce864d0a3a49b495d81d70f6603ec1a786bd2541229e311801b0c6a1f1439a87b90e321eec392870f0f1a1ef417e82bd057e29a40e9810d0926125c937835f24ce23742e3838b0986226445388ab133716ec06248998fde184c44c822d03ea4fbc49148e58c46006c12786350f721c643dd870f11c2228446988e1049e228432681650c46006c31a87b90e321eec38782bf14d204f44248ab5164222d2471c6230c6a1ee438c83030596050483048d3857e04f40a38ab520ea29e2458c147057d228600d878f8c4616ae4698634849f22c431188e10036093c2d58a59156e3bcc31a830f027a4b922d5c8e1095e16ac311801b11ca2b2a127cab30f1e238425684af0b560bf4311801b11c6188c55f824f278d1e3e4ce88e1095a12bc17e86230036266c4cf878f25862282471c2d50f1e2286450863511ca47a44718ace949708b443c47ed8fda2d92510cb65276e27024fec5c506ea292a4f4c5211cad274e435817b101106960d2885093671eb44e448e1936636ec00d86230c661ee438c87bb0e1e23824d9cdbb1565268e3c9899c933319fc9a44985a88209824c0c267220609a24a8ce992652061a4a3cc1f24c6251608f8117111525061078f5492234f0442282a291e7268c0b28a7291c71ee47fd87bb0f3a25241b78381158e207c8c644e189c2232a470cb7d1ae2232a460c5df1f5922962de89fe914316ec553489f875a358a04ec09d01a122663f7822d26b9221e4f4894090a324b40d589688dc30354370443581ce10d22f5c0d51af515962f58564836b10cc0da463781ca18da396c0dd0e5920562918814906f165486d45818b2a1602291c5231a391ed624287b48faf09bc53046838ca21a0a3d8c05d21811c1e32a88868dd718b44c0400d80be003203bc43f00ed1b8601f91b28d5b164c6944657806e1ab22edc64d0bb5)) (q (ReplayFast.packedGroup 6 0x1cde7a78127003e2602345cd610faa379a310cbf70faa303a1f7cfab026e054c75c8fbf1bfa36240c6868a851718049dd411982321e020f8c1d70cfa17b41b980a70b920b9c0cd828b267207c45c182a705710a2e053819b0b920fbc263931d15620a2c4cc461f8b4a33222f6c5ed061516ae01693be896f44043dc87190f761c9430f830f096e18843e382e084b7096c7a741d783ae00622c4c51b285d075e00d81d6896f14742d5863483af075c4e281dd13d911fe23f8a4c83af44043dd873703ae12dc2e4870f0f6e221430d86e70fb2515c2c448858e6e16e428e861f22f2270a3dbc8850c3e1cdc95d835f03ae440425b85b90f761c943dc937d09aa1edc50782f90cfa401c24847b78f6e29d2442c7370b72226239bd1010f761c3c9db89e487ef1cdc8a241d78a5a2f8c1fb888522021eec3c687b90c3e075c514488587ee44043dd870f276e26322c4c589099a13444b44589970a13544af44b78a5a22142c484b71369221644385ed83a6271225bc4b70bda135c2df888703a623fc44245ed896e135c2df888703a617b225bc4b7110e074c4ea490383522e9217fc16d05fd1f8e3f18980910f0c2c00c448b8c2e122a242c411110d0a6e266829a804b121401245958b2a2e8246dc0e522611bc60ec8a408617006c18545aba5761eec3dc835f12710c2e2d5830b0de239544f646f18b7e2d222d5c30b021e2f1a185c10f0b5633fc48186f10616236a481ccff174a0c2c59d46f18de2275a2d5c5ab147e240c37889c29207043c5b348db8de226d244cc61f11f64f1c4ba45ab8c3e043c2d58b6719fe39544d8937c8bdb15942f68bf8910b4bd45e3481d91b6290239fc983057912a6254873e88db11b44d347e3809e27323e9c903133a349a24ac60f128a12523dec7f30be91af6094815c825739ec937927706a604aa2bdc1011235139633e82fb09c90c2e269937c821f0c2c2bd810f0c46006c48386bc821f043c2bd8165152e006c311830b0d7b18cc9bf8bf88c67275c26989b48af7043c30c857b0b8e00648258e5305ce17d4304844506b239441e784728b873cc469f457b8af60c2c311801b0c6a1eec38782bf021a499431186350f7a170c4dc888526f90c2e08786bd0fa6295c319801b061629641bf86230c6a1ef44cd84ad095241c445f430b8c461f8c18592688fc7188c51289f08c67295c3e9810f0d7a188c00d86310c661ee438c8a2703e6296444c801b0c4618cc3dc8ffb0f7a266c3f18b29169220745364a5986b2251495f48998c320dfc1bb838b103e226452c853f162529667ae883a93372ec45c2899b1665295e35e862300360c2c93747e38c4618cc3dd872509a61f8a513c6230c661ef451380271a6a22dc51e92f114311f4e0878019147e1af63e98907110a006c35e47d394ae171c0878a5902ca297400d84c316fa22bc3e94a5d821e295c52c81650f56006c31186350f761c943f1ca9725661f8c3db8bae94b3194c2e38619209600622bdc57b021d295e00d8a290f261c5c3e2910116f928fe3188236903b0c3c87d410f914220740874a2d8b2a411a513c62320fe1e4a512d0dd0f2528867728d61042a3d6a50fc5c704d1283e5428a5517711f263e484f89413477c901825e939f3b7478682091ea926e64dc80c5139d27e60ec89c493e328f42548a0a939b238428780c1047112f625e833305e126ee33e8c428fa7238c3e98a74936f084c78349a3a3ca13241514921924227aa4cfc831085522b645689e49323466482d826491fb2eec8f2409191fa26dc0488990933b240c69e82091a9d24864908ad887c72cf45c783e3178125861ba80c684af07148f7405180a2095a4a5c1f7167e16fc5de44cf933a2584267894a933b135c2688b2a8b87263c2e189b491e323c426889ba93330ae4213497797a216e45e2468389a21a0a4abca2b163e02444ab458f806e163a4adc8391c2525661e984908bdb17b4a0449019202134450f4953a6562d724a1c9ff0b822b2a49fd24306430bc450483209187230c5274925879e145a479c30f0612295a473cfab1d4a050473148e5819e4fea245c48b26dd238e5be93cb16e919d631386751aee1f7a470cc7b04c1235e473939291a73ef46b683b31f71232626a8b22918f052c75248c38b822f12460c6d11f5d1a9e8e986a68fdb3d8c72d82c51e0d1e7623b817085d31e744f342b1947e0ac417487ec8f5b1eb4541802e916b235c51548ad8b722772454ceeb1e42082c6b7489d94fe2f544bb8a95154a2e5a436c86d1a6d1e3e3c78b0890db3c441d98f1490b7216c9cd8d2d041e3b5a42dcf0710da3b02421c0d501ba36ca382c0d721591ba675e8dc704823bf2003c0df04de0a7c38290eb0dd2001a402c0dd03651fb61588cd88fcf0f041db921b042a3bb2129c60f0c0a22b2000cd1b0002094a3f2c38508dd1ec607880868f3b26dc1f189cc8f1f4f3c58845d388aa2d1a2e8c0cf21c515d67cd8f1d0aba3eba29ac6d1118113961a3834122ae0a148fa44e38902499431689ac89872bdc575441189a6133c26b895a853713442678942849f0324034828126c905f610a87b08083119c9f640198032006c4e2804103b222844e040418032006c31180411de604349328a26808305f400c80410536093c5ba429b8032072e311801b0c6a1eec38788a1144105f60be80191142) (ReplayFast.packedGroup 6 0x513a354c0dd233d1a0e30c85530cc2185212dc1f304b607aa28ed33506da0b7a16ac8d305aa2322276cf331ee6083c6c144e58ace0a449674487888a2bd21e6c4e512b50e5e00f83cc85e7022c8e442d5878e0edc7db42b98486293a0b0cb8113be076452141118c62258408740bda5222ac2033c067161e006c5888067161e0b540338b0f22021eec3879417017a24ec0338b0f22021eec387810f27b604349448a0b0f2626ba062c22b045a1f4415c8910817b019c58780bd110e074c06289c4817b02f457540c580ce006c58740bd817a2ce458040bd82e6019c0eb8b0e80cf019c05e8b01018a058457c8111153e0bcc49d87eb1d350bce0b08af905e622fc0888a9f0356147457580bd160227ec1cb8a6703a6077c5058069045a121a088c51d162202f458086170cf6044449d86a914ce13b452a870c822319ec28e82f3117e058457c80bd1602185c0d381110eb21cdc6018af114ce1fac341475985e622fc088816115f2135405e8b0100ce282c3cf94368a3b058457c8ae309a602f458085bf00ce289c83644ed817a2a02179c2f3127641c45754397818a2e7a179caeb02c22be458891bd153e1a3c0d4810d176a49bc26e8af082c34ee42bc80bd16022c2485d89ae818b02f45808b110c2e0c241878a9f14ce19ec1798655018a058401386a90eb1058658480bd16022c441848a9f018a282c1878a6705e6189c033893b09da2be45758161022222fc167839682c314740ef82c1112e058438644ed817a2c040628a0b03be1e7c03384d5203103160628b1106122a7c4d780bd16024edc38b830f14ce1954179867b00ce1fac32e8aeb054a13b2062cb1106122a7c4d780bd16024edc832867b061e299c30b86a915c616fc0b280c515e102f63f080bd0f5f164c81940bd817a2a7c58387af1446136c588867915f21374578862d09121272511c7e125ad1ebe5888309144502f63d780bc9447289408147af947e2be43f08b1115d61ebc1848a228f5f4a8c2408a9f0926043496a41038c4e0b2408187ae949b0c2496a4a3f8fc2482a511d2a3153d27ee58881ab13f62baa3f0c7e109c62baa3f0ca23160e2c4416789af153e1fdc34887e10f1e4f92517c1d92359289e7338aea944b07dc4d74a238c56164c321862b1622199433d867928862a7c57c81d3289228dc26d84dd025a3ca4578421d8f260a6410e4a0f8b264ee24fdce67229d160e2c1810e8fdf1fbc56549f3946a0a644e549f183ce079401741078386041a4eac9d513e235fc1088d3c93e3086c1078f2c93ab3dc46a782131e05273620389bf874e1a9439e90d706963d441b385571a890d5607e8355146126e6332842a936b15e432347d783721f5c104929690ff21fc0c3497f92fe4e440ec89fa9363128c25284892099099e13382690502203a428c3d32109069642881a7034a2b0a4d3c6670cca0ab488c881104cd25be2c98e5092072b2c481896e933f26fc511499d804e08d213ecf0d1ab23df46f0827d1f0d266e2e293a2880b10149db499983be472a4cac6192321263631789ac9303126424d81c492eb0494706496982024a9a4a2c42f07fe40f222dc3a708b524e635f8741087a335c6aa491b807201cc86680dd1d1520065bc8e0310022c9c0a38cf49003380c4008ce2920b28a414c8ab291ff265451748c99ad20ebc6b540cf819e451a452c1f7120922661088d52910b0a14491487f81fe50d2420c38515a520ee60f810e907311342bb47f19e2210f478c47ef93ba0a6452047d985fa17240538e108f8f171c4c047b79eba00bc0f388148f6b0e2c9fb47818b8e14940f285528eaf071420847378ca6060a353c38514b1031e1c280c68a7f090479f44958a7e1252310c8a515a917b62ef86d11ef1174e0ee940a8a7b077c0ee898e89cb003c41c82431c45008601087b4898719943368346896f2edc2698b46890f00946ee883a82330bec08c4485976e174c5874411a5a2238214dc411090a0a6c464431da4320c7223fc0f1085511a61168e3e883b2e2443f43a38e42121c1d143ef8fde26221b9c04d07250db604c801883e307c494440a381464e8219bd10919f50cce23490828133006c2f681d7114e0262151c41d1b2d026631882a30cfa02640eb861b0bda1aa479e82d709c90a8e04c81d70a5a009c5f182a312160d7c3dd878d24ce14f4420847f03ba12dc4f942a38132125c086827a85170f642d241f181fe23aa04cc5ed06e617240eb80990c1217ec0f890c706624c720f8c0990c0617ec304860f03ae17b41b99289014e03fc2e481f105f618c429687b7067a0a9c1458069049e08b40af816507de1a2c261811910622442145c5ab146102660eb85ed06e6029c94485c905f618c42968099218e42a498e82a7049a0cdc199833105460a2c9b08ca28133075c2f683732512029c07f85c903e20bec318852d0132057c0b283ef0d160464310833d054e130c4cf883106da292c48843ef814e172494480ff07de1a2e9f888eb0ead02660eb85ed06e6029c2e4928901fe08ec1fe82fb064a05cc318852d0e6e04dc310833d054e093415193df0b3a3a946f48f85031a035c35380988547448c097913d0545188694485c905f643c43c0833b20220a2c25143ef826e4a24053823b064a05cc1f785a51b220e940f986210d161ede2e487f10f034c7406481c12465))) (q (q (ReplayFast.packedGroup 6 0x14140758eff0666246c34d869f0db61d8c1a280b7100a0c9419388bb1e190c162178f1285c33a1c0c98d3700663c5c050833303063c5428285dd0d2e1a7c84e8763060a3c3c21a833303063c5406980bf19d6025422c8e1d085e0b82182c1931a6e3c5c01983330bba1a7c3b18697213a060c78a8505014202fc2038cef128a33ac18243e79e2612e421783f707cd064e78880e91b8e3c5c05081831e2a10a47878193086b0ff420082548327060c78a84311d0e3c5c05083330c6e1d7c3ae90d70ea242748d280e91b8e3a1c6758e1d01a602fc04a819302e612e434044299d0e03a46e381831e2a101c9ad863686eb116c3af90d71bbd0956a0d8f128327034c05f8ceb012a390c18240a183063c5478c80a109fa3c5a050cf191e2202846e38e870112018c0c18f150666236c0c981831e2a10cc19982551a6e03bc77f827104da3c3477e83450ebe1d7486b909d06ea4774789437583063c541ba87ff1d7a07041768cf686eb0ff4203890f06a63c3a12ac18f03063c54219833301a6030c12a875f0ef211641fe8401080e3c4c7878ef726990956019833321d60dd20c9cf1d1d0e018c19981831e2a064c801875f0eb609543bb85d70369095619981bda1ae42820c9ce870112060c78a833311b502867888f1901423c6478983511d0e063c0758eff00c6060c78a84330666034c0c98efd1e461c9a0c9cf1301d603a40c18f150182064c0de8251248506f669b89db0b1e3af20c9c35103063c542198333275102860758eff03063c54219833301a6028434a869f0e821d8c0c98459086a0d241fe890f1e3902860758eff03063c542198333014250a20c9c33303063c54219839a81433a1c03181831e2a10cc199875f0eb6435c0508fe1032502860758eff01d234dc0c18f15018609cc1368f1d1dfa02841fa8817005a0d2412a8cf70f9a155c34240a181d63bfc1368efd04e63c740748d3703063c54050841b15223c3c4ed81bc86eb177478b435980ba1d7c3ad90eb0326000c03943458666060ca148f148667060c18fcf1506233c5c1d78f10860b3874170c3031e2507c68578dee8307034c07980ed01e2371c69b803303e2060c03984f905262c320c1c0f11a6e060c78b8293876e3c420c1c1831e3a3a1c149818f031a3c646858f0c85271a6c36d8697213a07c40788d371d0e03b46e380f31dfe034c1498e1d02ea341491281ad0bd63af411d83271dfa07049488f0c85273c5c34b909d0d2a1d040c18f1d01e234dc0768dc7006603cc77f80d3017e0a4c788806713420f3c78793371e320c0c04991830bd608ec170430382e603fc71e42e19d7a2a4477e42939e2639e4788422389fe3c620f8c0f11a6e3a1c0f3c14b1e2d068e1768efc830703cc77f827301e234dc02e80ed1b8e00cc0448e8701a631ac6368f11087e3c5c1db85dd0d2a1a5c34e87410e9e4274384818f03163c6472681831d7a460c12181a313b60a7a0c1c10501e247ec082849b09320e6c1a48a3082bf1d6c7dd4119984e309433740c98192057c5ba822302322f7c14c89c282bf129c064823b004e29d208ccab30f56046400d809902be03245b389790306443ca1892f68307129c064823b004e046453a8b7d068a44020afc9c3094e032411d802714ea2df44f7811982322dec25389530ca6186417d867b23221eaa08ccb67019208ec253802714ea2dd4064822303be41ba064c15f0192046404c8b7a8233032425387ab145204640af8b690036057c06484a70f5628a408c88a716d1057e51487ab01921cdc4a9410986060a4a064ca2912a6129c0b287ab094e2acc53a830516f903160d2888e80471864011804183e6404a011d28901fe0464053817307fa08ec29680c5019201a498e81e703ca27c444589112232033c1a4852306ea008c09790310aee2f649538019026e010439183a50b320b4c5e681832612210c9d787d51bc5010608c865f01924c7403480cf2232079c94480ff03ca244401180c5111627c409785770a46010402d85a28193031432f928901fe029c30c80c913e20dd4214920d268e0bbc9f9810881934a2407f8119019207c43e8888b06b20dd4017822d02bd07c60648281018a197c08c861902ca268c9b240c58cbe4a2407f86190c0a181c301928b018a20541ac863b06f627242d1415fa23205c2062c1f1251203fc05389f106ea10a490680c527e605c2062d28901fe27c4291863b014e10a40f8811902be031433f41f18c064a2c303928901fe04640538069263a07944f89119122210a48f2888502e1060e6b287d51bd5046608c82e10a9248340f281e7251203fc6cd93550b8e060c0f993f88307029c08c928901fe27c421481e703ca0b842a4920d278240c422185410c32171c0c18041066623dc0f882a710e6065c0ad81f30ad507c6944931d14060cf40a784a48307483494480ff2782110c2d18183263a07c418893d905de1eb20f8c65527e6422a0c1c2a903e60c4208cc2e10c32029c2e380690d4e4a2407f81f10232222c2a9837b06ea07cc0178d01030608b40e685a3063e05c43ce93f3084d07c694482fd01fe029c2e381f10d161e040b287c685c3148c3db80ff25110a4e944810d057e1c3438790e50e620a4c1704305860a21c4882829517520322051c5c91062028c48847e18c4e0c3c55d479f8b3a1fe47d747598c96) (ReplayFast.packedGroup 6 0xe7c1cd91dd1e2a155c05b843f1e263c74743920504760aac77f823f1f923bf2002c14700060c1c1d2800900f23c3c00280a102e602d41fe84171b8e00fc0a58d3700fe3c44726819f012a1a8449c88f71e31067e00480b5000a105c6e3815f81ae3a1a0a5cdcf01aa476a05ac009068a0012050c0050012000c05084170a1d0286004800500f23c3c18383a51b8e028469b83d51e363c4474380d7016a3af4299834b1b8e00fc221800308ea0ff41b387390e7a1d043529293073e025c78e85571f921ba205ac0a11a6e000c183800900fe0f5478d8049000a110c03c8c6b18da11d4323887d21c21fe47e982531365028607f8009000a110c18382e11c0e0e946e381471b9e1a5c84e80031d7a11d41fe92e10ffe08ec3748eff226a2042008c0fd23610016001800500fe34dc7898307074a051c788801103020282054c26b01a1028602782e1226e001678980791e1e002418383a5000a0f5478b8f111a6e00e48ee874b0d3e177474340059e2601e47878307074a3c6c78b8005009e012402a8dc71a6e3af4669853319f900167268f1300f23c3c18383a501423c448ee8743213a00140b981811d0e371c01f80d719b900160a38307074a3c448ee87470d8a01e47878e87031643a400280a907fa100c7ba8dc681530c1c1d291dd0e8e1dac3a1873b00f23c3c1a681470a720d9c25c81d70d0212d40cd822281433c4c1708d3726be01e4787814702e61b8425340798012000c03c841307ed01e618380091e220f4469b83a5028e3c4c03c8181002101e60a38da900230bac6e340099e2a3c5c1eb8f171e2a0c1c1d2814700063a1c072800900fe3c4472684310022062c135800d0daa1d6c7ed9429064a203c77f400d8e821afc1cd801521d1002678a8e8701ca01e478c800d1e1e015c78b8307074a051c69b81b50012371c0508dcf0332056c34f819f0ec60c0c789842f029500260728147000602a428783fd08363c4c046842f08b21d7c3ae90eb0ea2177405a80091d7a0fa46248251262a3bfc3fe815f1e1906d669b8f151d0e01e478c800d1e1e0c1c1d28173094e066607281470066373c34b909d012a4aa41fe825480f33c5c78a8307000601e40b981991c9a01fc69b8e87074a3924a4e86de833304b40cc40799d0e136c03c84a48333136c25240a185c2296a03ccf151e2e13f418383a5000601fc69b9003031e03940a3875f0ec20d6487586db1b9e01e405a88051b8e0a5c75e8c491dfd003678b8f15060e0e940a3800307ce3c6427e84331d0e0034726807f1a6e4334344869f02e61d8c21a903c801b063c072843309fa11b40da84e70972051c07f80a1086a05ac22c8199001a0c4c78640a182e606040508dc688db03940a3877b0efe1d8436f845908da1c021f3ce8706be0c1c00183e71c9a01fc1ec43e79e2a3c5c28280e5060e0e9427c843501fe066c91f83e702d513e60c58f151e2e051c0b986870dae427467784a78302371a236c173086b000c1fe84070a1e371a214cc2b19a50c766be82be860f0c1c18e8f0f1e2e34dc1c7c3c100cd0c1e7888f17085234dc1c783fd060e3c547438431076e18dc3af90d721d60e6c00485dc860f051c20f84131b8e0c1c789438f9e220b840a38003071e0d4c78983071b8e060491b442980ae000c04143338f1e177c78e412380ae03fc0918b61024d048e02b812325e6056a18ec00312990b867888f1706663c5418e8f1706663c541d782e11c9a129426d8e870a0a004457d831302050c761eb8f1706663c541d782e1028e22e4259814d0ed63a3c69b42e185c20e9478b83331e2a051c00184811e220c7492491e91e3e10a218ec33305c23c448e183a51e2e3c540a380030a1e371c18e8f0f07a610a669b8e8f0ed612cc1ebc5051d0d0c766ef803f080e0c72170c33305c2191c2408f1b07ae0f7c1bf814d25f61fe2170c33307be0b848f4434580060fda199c33300060d141fbc44308e90d161a283a50666000c7888f171e260fdc78c844508e90fde1a881470dca3a1a1a2c46f06673c448f48f17028e107c2098dc71e260d141998355829a407a1a2c4131e2610dc20f8dc91b8e3a1c0318f1707fa000c1a283b51e360d541db8f1f1a6d0d567438e4d0316035c00181150236056c8ca92031d7a3bfc01e87ff04861a84346865b04da3c349638efc868b0d440a386e50a723c6425c8445033613d2199cd37060f0edc175c351086e4ea46e74147828e3a1a170c0031315079e6708b7a8327036c37d8094828f04dc00181e71a6e051c726813921ce38720c1c4070d55051e0f38d3700063c5c0a3807f1c39052e20084588143101c8868cee8007060c78a819300060284175909880073a1c786814b1a6e03bc19e8f17029634dc0778eff064e09c40c680031b8e0ccc0c18f15017e14141708137028e050470e82631c990b860448705105e20ac23687e8829706340018dc701120ccc0c18f1501a601740198f170296177434a83070e9d000e19981831e2a034c07480eb1a6e3bfc7438327031a3c5c0a5800302bd052e282814b229a1772050c1831e2a02840c9c4311e21028678b81931a6e3a1c0a581831e2a14146e282e11e1e3a1c0c98d370142060c78a8c6b18da00d401b8e1d1d7a3c443968e4d093612641aa415f80ba196c0af42e19e2e064c69b82e11b8e3a1c0a581831e2a)) (q (ReplayFast.packedGroup 6 0x3c4c046818d04fe024c69b834d000a3874021814721b21abc91d86bb0e7a1bb436a836507fa100c6e380471eea02b40b9823b007e4a8477f80130496089c77e409380ba0f0406e909b001101de78b8f19000a000c0d08077088a201c77e80931e1e02cc69b815d00ba0f0406e800921d61ff478e82f30316393408291d481673c6400180b30ffa3c72059c0931e3206840018077088a201c3fd80111e263bf42d68f0f00063bfc05983d520623af494a86fd0ea6457407b40b39dfa09e40088f130b5a3c3c78d8f1107561564a0c409380ee025478b829301ba001470e80351e3206840018077088a201c77e8f170bba1a5c84e80b31b8e05d404985eb04763bfc14291f281671a5437a81a1000611144038efd0602004450687fd090e1fec11d931504d63bfc11492950f7d01de78b80051c3a051c78a850500ee34dc01a8dc4814306ec11340779e2e3c540088f13000a387478880771e1e0ffc059812280ef3c5c78a80031e321ff478e83111e220044789835101423c6c1e9807682470ffc43b40a181424a4a03bc01500ed028686b875f1cb901de8ef8dc6802b001470e8175002901c61d3843100573554364874b237d00460088f1900e205cc91f802b0b2101c60388dc700223c6474384c708924d3c78780771e2a3c5c05083fd0b220eec0028e1d00860d241b28f1101671cf43af8636814301c46e38f1700ee3c540088f191d0e14142638449269e3c3c1dd814727660d240598f10802301dc78a8f17028e13f40088e87031e03940d786df0ec6028478781992005028607284fd028e063c0d786df0ec60eec801401180e2371c1f080771e2a004478b84fd0866001470e814702e63dd41fe841b1e1e010c1dd80a108b21d7c39e876902460daa050c0771e2a039474340119a6e0384008407780e2371c1f0841700ee3c6405081731eea34dc00880dd1d0d02860388dc700ee3c6420b84431e2e3a1c1fa84ff028e0d241a98f0f1e220ea40594077898e114a038c0051c3a023c01d8e8701ae05d40388f1900ee39343cc8ac480ef131c0af888c80e30f8403880051c3a3c5c0a380d7031e05d427f8015035e028436c8f0f21ae4cdc78840719a6e0354008cf171e26001470e8d37006a051c008949f1e29004678b8d370006110c0088475000a387401a814707fa105c2098dc71e1e0f040a581751d0d004678b8d370022119c209838f1e1d004627b8f17000a387469b8035028e004403886950d361afc3bb876b1b86393403b929d1e1d01de27b8d37203a12e426d80051c3a00d40a3800304923c6c78887f100ee139c78e819523263c32008cd370006064c124850919a6014478880111b8d064e27b8f17000a387401a81471e1e0f046164183800a387401a814708863c4c9588f1081b708ec75e82431dfe023c374828100060aba00acf151e22005478b80db06a6064c74340db9e2e005478a80051c3a00ec0a380031e26100406d8d3703060e949794183800a387401d8f151e2644cc78840db878e052a00acf151e1e00541dd8f16802b3c547878147000a387467786a50d76036c95080150305064e21880051c3a00ec1d7819308023c4c1fe80db028e141472e87610db606bc0c791751e3106661d28353000606640cf8d751e29067e22883a5000a34544364199874a000c20992f310d9057e6008daa816f001470e80f902ea00ec0a380b59bde46d436040a186a601341e88d16807f038c3a2401189ee3a1c044843d00c6001470e81470006063c06b8175233e06bc13586d914021b0c0cb8d791c990036866912f128900160028f10801300e42ee4005800a00348f44005801200fc6e3800500223932002c12d007e371c00284a509d613c4144403f8012001401f84a509d613c4340403f807e00140508f1508ce003478b8f0f075200240a38f6f016e34dc78980d5086e487c2ab8332807f02d47898437000600242878dc7001a3c3c201803f06963c5c1d4800509ee051c8df87430e8e1cec3b583670247075c25a40b5801202d478487f0816f3c5c0068f0f075200240a38f6f1a6e373c34a8741266e223478c40b580123c5c0068f0f0752001427b8147237e1d1c3b584b5110e03fc70340a19e2e003478783a90012001427b8431086a036c9ad8458801b003478a8f111e2e408469b83b7001a3c548108d37001236a46e381471b9e1a6c3b58f17000a13dc0a384b2801b3c4478b8009028e000c21883af016a1d7c3ad90eb01423c4c05b8dc71b9e34dc03f8e4d1d0e062c00640b78836143a05acf111e2e397474340a19e2e0ebc66a40098012129a04ad0211a6d01e61fe841b060a1162004c00502e613dc0048f0f00f234dc74380a11e2a025406a81471b9e066434d8f190db6297a050ce8700f234dc0028f1701aa05cc27b814700063c441db8dcf0d2e1a6c84e86db035e39240c68f191e1a111450187fb1dfa17ac77f4095878e3c5a03cce8700f23c54002815f00063c5c0b984f7028e3c441d78431012a01fc726409583161c0400686d480f30024787800307a20d5480f811b024500260af8f17001239340b980031d0e3c441d4807907fa101c2018f151e2601fc69b86891e32131c2074079807e051c001814b00fe34da004c005085a05cc03c874700123c4203cc173000a13dc0a386db0e023a1a004c34b075200fc27b8147264e) (q (ReplayFast.packedGroup 6 0x1e107800684470e9445a41bb8b2a28b20dad265138506be15f827b0e1a3fec38c921727ca15e426d85cd0c4e0c2482e82cb03ea04b42ad831713c5068e0d781a3036741c44e141a3834606be47d81af08ca270c9328aab021a272c268906c8347068c44841af915a07cc0598bc2834704dc0d18f9f233206b65d988008347270c33e813720f610b413182d70c5a4e2a0cfd1b716fd066e49389ec8333148c3db40879d32021c842847e832b498c087400d8b3200320c9d441212e09820c1c0551731057e48089f911e1055e7c18f7d076e35620a5c9411ab1051e2b28adc825f1864a03412396aa27840ec8a44820b058477340ff8cde17fc17840f7804a2d62010cb150041029617a826908760294116802e81cb0b7c6d0402b81da00aa06dc0ad10fd035e74c887e816f13247fc40b38c3233a2058c01b257502ae22889fc8153013c07f8181024102566b2820f1ebd024e9848d6480f305dc3b2407780f201dc04989dd13f22902049c07900ee14f44e24079803601de156892103d605841698ed080d7385c712821519cd014619180271ff1011e02380511b1a085477d40518436085c69840479ef2355c10c8eda808705440a9883c802b05b450f4013802600645e6401380064e1c2ba400d8f42191c316867b002600349cc40138c5a26f432387a10cca004c00a8043094a21f4251854d18720dec0568dd1236d010e32387a10cca004c0a88043009642d405f8134808715542a78383111500560248153024d004e3d0865f0cca18b44de8647277200549eb84a50a9e004c0a792a680274ee431687a10cca197c009801587ba0e0c1bd83df0c32111423a89b106e2222c24c81c50a9d004e1ef83dd06f60e0c3d093d727a6129461c848924ea37449ea40119a8222646c4400d82620b42002c9f1004d000e74381470006004c0c780051e2a005407285011b8e0034787804307fa48dc0b981af00221b62021c0430023001478a8f1100220ebc78b401180223c4c1a890d7000a0acc78a4043800a004c78a850101ca0044789875f08b900360218005002a371c0098f150a0200447898147001a22c2021cf11074a001400a8dc700263c5428080e5031e0044789814700060d440218f0f1e2e0acc3a390d70db61d7c03c86868087004478983510026001478a850101ca10e41ff84590ebe435c159402b88420fec93a40059e2e01dc78780111e2600140098047011a10e40c7802b012634dc028804309724f546d5849700d60efc78d82f71f2e061a035c0131e2e13fc573920b085a0064576404780223c4c03b8f0f00260d340a383a50dca3c42021cf1700861d9c00980771e1e13fc0a380470965010e0088f1300261ddc339402b8056393400984db0022065c05992111b5500ae03b8f0f000a38740098def008634dc05b8dc723be001470e80f900223c4c21c8147074a00ac78840438d8a1a6c05880051c3a01dc7878043028e01ac98b807280ef004c0c780051c3a051c03b80a91c9a37bc36186c50db21a6c04a826b016206b419290211a6e02ac3b64095802602a472680051c3a03e404a83a500223c4c21c818f011a051c8558dfb01ba3bfc9918d36815301dc8108d37032e02a478b40b3800609ac06884471e3a09fc13c81a31e1902a606e805d00223c4c0098439031e02340a3800309fe060c05486a881570a5c8f28efe812b3c5c03b8013031e001470e84ff012a00d42ee90ed231d01de0028e1d02e605d46d48dc6802700447898013086e3c42028c0051c3a004478981471c9a055c07c8e990166371a009c013063e3c5c00982931a6e01448108f0e80a33c5c009804787523c42009c0131e3a01dc786818d1e2e3c640088f13011a001470e8003008e34dc01a80dd0156048a023c0131e3a01dc7868f190006014407b8047015709dc0cd86fe80a33c6407280e31e2a3bfc0cd812e808f3c640098f1d089a01dc786818d1e2e0044789808d000a38740a3800321b21abc3a7873d213a1b5406b8dc7008e01440b980ab07fa066c06882871dfe0c9c0d9850501063c541e88f1110ee3c3a028c18d00223c4c04686af213a1d3c36a80d71b8e436439e8147233e00fc34384f71dfe3c547208f9707a23c6c0288f0e81af06340028e1d028e05d400a9225007e06b411d8eff064a0aaa009c0771e1a063478b80111e2602340028e1d04fe004c78781051b8e00ec06b801501b60254091c05d0295036e78b80db052634da06dc1051b8e00540028e1d01ae01dc786827f031a3c5c0088f13011a3c4403183b50d5e3c6c84e903101b64892082c0131e1e3c640018c6b18da04141d283111e2a11145068da9083e048a082c0771e1a09fc0c68f1700223c4c04680051c3a041469b805d006a03740a5d09b0bb904160098f0f00ee3c3413f8f171e32000c6358c6d1e22018c0828f15088a28346d4841f07a2048e17e83fb204a11c2082c18d00223c4c0468147000603942828cf9233e1d8c03cc17300f248da009c01301ef018c78840b38806336a009c0111e26023478b80771e1a063413f80931a6e001470e80130166371c06b840324621aba059c3a523bd004e0088f13011a3c5c03b8f0d031a09fc0498d370026039406b80e31e2a371c77f8f971e36014439c874107563c42028c0111e260d340028e1d00860da41b2853307fa014475e40138022) (ReplayFast.packedGroup 6 0x45450e836f06fe1204688907103e6470c0b68a13103e08b409e8a8911c219940098d81029a42240588315098601fc154859d242628049a140b1917647b446c407f90e6130a009c87d1b1e0742000c36f090234440f9861b000218bc97d81c5026200ba000d265022a00041b7837f03e6120430d88571461000693280010c8e28741b7837f0902344483891c302da424c0f781c1016201f47ba807f094a45d48dc8147050a09942618012828f0c8c0689213056d02c600083df1342056c1bf84811a2207bc08a8a1d03e6186c4c08d98800341c4240926523b239dc1b7837f03e6186c24082570c5a187484b81d3143a41c48e1816d0476054c8ec83df1fae129422281fd23721fec0db81c105a6099419283350b6e1fe40008ec9025611d416d80d30466051c0588bf884671b442f68d8d1e763d4c10786f680031fe448384f5000223bc5fc89ea83fb12044c441eda132455c91b880704bd05a63f1801f082103962cf864681b70ac403340ad88d2009a028c05900960f62027c977220e008c80d4049809e04ec056804905ca096c22f802b288246648c3805101b625e40b4898b10a2030405f81870f7a147414480e5079a20720b4c25b23320b9419e84c3217e10ac00f87a681b7466484287b113720d1a028c49706f24212027c04901b6013c024926f05ca117ca20919904be04ec12d801f03fa42d404280bf0f7a0cf4028849281b70b9422f94412332097c015825b061604ec056804902d2007c0fe90b5010a02fc26180db0f7a22bc07241698056117c172825b2882466412f830b02d202b485f833f0cfa079a072c51d01ca38947148e17048622520bfcc1b183a19ba0b4ca1b145504ee1018205003e50fa056c0ad003e00a485a80bf02d102b6172825b217e0cf2027c497009a2a1a024c2e504b60cf402482fb05650126172825b067a130c0c9826b08be0aac172825b08be0d1c33e81f5067a0c04157826b0132013c1478049286a259c01482331435012622f813b009210740e391c3090202b44ac801b03d904ee74c82b4809f0494027813b02fe0ad646a8d1885670e5c85f426b80562f5c172825b067a0c0408681f504d50abe086802b055e294c135c62704d50abe15580990cfa291451c889b1d8e2032155c17f035904ee09d888684b700ac16b4249939a47e210fc1bf1231011e2b48ffd008d07eea208ffd04c106b609281a7a33221fa015c02b023504ee09280490745049e0ee81d9142902f610392471b1e248a015c02b25a60b3c31681270bde02f424493d513a1049e5d99398817b17bc04dc4891ff101be1e3806680830edc033402b805619ec31686430b26465c17d92d3059e185c02082e70bea13bc278806f0dd611cc12d80f301da07ec708813b0b9501be17384f125a60bec16789510bea019c33d862d0c86185c15187d923d207ac465806f035a098c5b381dd07d9010633d862d0c86164c8cb857905f64b4c16786170082049c8f4835f013602f446e409b8c2e049c033806f013612ac5d28ecd1761049e03388cb00de069c04dc95103e6026c80981eb1482076469640bd9d0a140a020c67b232e18b4321859325a60b3c3758b5d1196465c31686430b261bac03384ab16ce2c745a68040805700ac96982cf09c62dba04dc95103e6404c0f5853d1a59010631686430b26465c1fe83630dd611bc1c68fce805700ac31684a325a60b3c5d9402b80820aac10f8557055e4b4c33d862d0c86167c17d860b132a122424686130c1e0b3c271861700564ca44b4848f024e40d400f8171004e092405e8dd519a21f9c033402b8cf6155c157862d0c86167c17d860b132a1224246892f05ce13bc17d85f527d63e7c239809b00550abe33d913512610aae2ab867b0c5a190c2cf81f31a55087e96982cf09c628a2020d2d3059e0104988859909c628a43c987130f2240145b3413ba18e097a020d2d3059e19ec30b93110af216642718b67008207744658b1d0c5207dc2df92810f161e5438c86f30e2e0b3410f813b058106b696982cf0bea127c0d6427d9fda4a9a0abc15704f90a5e2be806685271ff41a140b1819249dc1af848324de194c30d927906de0dfc09582b5110e059c4b18a310c3a02c2144c2d70a3a38aa143c85502350a06727855f1cd909fe24089ac84f35124184937b0412040a13bc32d175509ae88582be809f3dd4027812507463a62095c4830e4204aa0bfc17f021d069e2558b5c8347276c08d417983a6043441d411b835e046c47d81a313ae05e40d38891237a06ce4f586b1036905e60da810d057e06d4086811b11f6068c4eb84d502f106be4f681a313ae06d4086811b11f61a3c4d2411b823627949bc89ed0c96068c3198b510369046e0da810d0346275c08d89970366224415f870d0e2e43943e2901513d63d0c4d282fb138606bc18789ec835f068c4eb81b5021a22447a189a513ca19ec6a5898f03e60a9208dc1b5021a068c4eb811b134a27b415f83090e1a3fec87d8af2823727b44e181a3061a195417b927f13d606d44eb811b112220343dd870f25b206d20d1c26b034626944f589ed035e04340da426b93da068c4d28627061219e44e192650a2a0434349403f831a00fa12ac5c1133100261e0800884a714844b7425192ee22720bec03702f9092e24489ba84930ce425e422987a6113a113c3d31411))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0427f8ea88023045c00840bb831a09c401f86db017509162de8a92816707cc05942418c3215ea00ec01d04b905f600e817c846f00748cf4233803a0962118c01d288d088600e8cf883fb007489c41fb803a08c20f6c01d1bf5079600e86b4839b007435b40bb803a02ea0e1c01d0e9d06be00e908c83573e2c2a48ee2830b27dc542417b9f1e227c7cc416f9fce07ea0b4c87310724f820b3c48909e5056e40c8ec50a51051e4f98abc827b057c5fc413b847e090c765412ba7fe0fd208fc11f0482090c63e411f98a208fc6294117822e083c10d8f38822f26dc7bb4101875e019a055c3a900cd02a61d38066811b048448f40259336043a00ec01d004a0c9400c408b906e45dc2c04025803a0094311863500360072012c833004a007404c8874804b1eec387801d057a0afc0e9810d021e307c429401d822e20cc012801d104100960128117035d02263979104804b0224045829903b2091200ec01d10b22224012801d10de19e40f980a8803b009443588890cf204ac00e808d011602ac3d287a30e561dcc08f810102761344a00413b803a222430b8117011a022c416885d24d616cc41284d7180620fa080c5c7111219e405587a50e56185c08b924d0201047e046886109a222f426040ab87f2220c444808d011616d4507887a804b04ac26a8117003a2224046802510ce20d40bd86cb0ede130442c84db1745009604680ab02f61b2c3b7925710ca007600e80251112045c41a813b10de19e408f413b82f61b3483282bf021a49bc42c411f823e009441482f5003a222430b81f327d6300c12384d71095007600e80251015047e09d926f021a047a09dc02510b104ae00e8808804b009444141018116209c9358832804b04040129125104d0406012808d01161ca43cd926d0b6a21ec41388751112022c2e3944303a641ba012c0ab004a220c17a8101108e2224095801d03e60234045880909ae16cc9808874825719e443541018c9600740808847101216ec92e817a8157045c4194025822e20cc24481670276136c44481f305ea17249f580ab0192009409540ab803a0234045880910d6220c4e9812b03521b4c2d9878910ea02ac285413b911207cc17a85c927d6059c26583f10257222400e808d01162024435888313a6135436785b30f3621d42da89f10255007600e88888257094c43d401d803a214a08fd2612249045e01588888203135426988028163157c3eb408185aa019a00ed07109c50056838848117660f949328181022e047c00084810c360054317852903e6395c00e82bb03864b441278b350b8e264c8f4401d823e18bc8388933103d00568f49265023e41c45d980010c3607cc00a801d0b36019c040816d094a06141e480f3088a0fec812401da0e22ecc000887d070e170a00ad265003a06048388bb3000205b4058887d002a07942e140b18bbe2ecc2cd801711ce02c419e8019118102c686382650986006447440a982da0a9400093010dd501fe0fb8bac80270b5c7d34001800224f4009807f015202648f4837f00021b442ef82d70f3d02a693285df00fe004c8f4838106fe00041d2823b016205cc05482a70552081416b859d0ff242d47d58faf1ac6454c2148de9118e1f52054c0b1002647a41bf80a902022f12054c07f002647a41c0836f000205b443180a902420b5c2614101a3d20dfc3118add003604048e18cff06be18d43dd878d069d048688b8268816347a4009837f238600040588bc48203470c8f4837f19fe2b7403f801307020dbc00081f30c364994125867d0a2a41ec277812b024214ac297810110e604ec30e8551179904ee29783972642177c0b6813d0b3a0f7c09d89092466221c1f1413d8c524c8433e85df19fe2b741e78343159224242a883e2825701fc009823680ff01fc009800105b247a48e184f7074a006429a86d10bbe12c43b38741140a4c847d091dd1f3502c63e7888680ff006403f801323d20dfc1af924523862d0c5e684b70ff243f203fc013000247a41bf838106de470c240807f16862b3459e88df174e06ac2698f37151a514496a906d0602193c4668b8e80ff2e9446e84ad0b19004e2718001a3d205b4000807f00260b9c33e84f109de2b82009d1c320e21204058813d06fe221c03f802b168604ac53f84cf06be004c6c081468027470c83884811a2202c409e837f0002221c03f802b168604ac1f78029099e07cc0ad8221039a2a2400982510da2176a0adc16d11c219941a04147a5f62f343fc90fd002504f603f802b20e2470c058888700020dbc1bf835f090234440b68879103e23349ea8221045a4bec5978bcd178a177c36887f90b3a16c479d81f713cd01fe000836f090234440b6813d149641c409591c3028e0a6c990813d14fe02c4000837f06be120468881f302da186c03f92d111c216dc449407f910e18b4317807e828f04f4058800120e2056c0b4862f028d05a6932814f241641c48e180b1110e12040a681f302da186c0b490870cca249466989ea82b741c4058800109024bec2518147a38604ac990888706fe0d7c316807f80fe2f3209ec36f12b902c6000836f06fe1204688816d01624d5c43c40b1a0e202c409884e9094902c6838812b02dd01fe54e82d31efe0ba420283e280272e9c5c78bc90fc22a32000d0712386287400080130ba207b2009c00124ca) (ReplayFast.packedGroup 6 0x9b411e80750d3a1c2414f832500ed06e61d28069192231941ee8cbb042a037c01b80750d2a1d04a35840b197d015e0b58167074a001c034866b0cc619a40dc8c9118ca0f7465d821501be00dc08983b1023232fc02b826a8373155c793417f8bee17f4222849c82d7002430b861917f616742fe8d2125f644545f54167800e186430b85a517f631941118cc8807b01a464492c118e100260048557000e00f41d2816717ca319462d83cf008a31640bf807380d2314c06f861700e604dc16b8c5482cf00f41d280090aae01a40b38be917f62fb45f883cf00c62fbc1a581b9041205ac5f341b982ce00f45fd83cf17de00245f8806917d20e942ab81b917ce51ec96041b997e20f3c5f7834b00c62fb41d2855702d7159c5fe843f073a435c0348be9051208cc5f04167807a0e9403486190cd6198c30b803702ce3224653821501be01d434e8709068605ac6224167807a06e41e78167195506e601b8009007a03641d2855700d20f740dc8c87042a037c03a86950e8242dc9608c6f0ace428465941b9806e0e942ab8069069606e4145820b18d2159c649843f073a1d2c34f8200851700dc1d2855700d20a2c34a8741216e0e7405c843f18d2159c649428b874a01a4100c5dd187d06e61a58037074a155c10a80df00ea1a543a0839e81b30e942ab806919922fdc6478cb7079e00dc10a80df195e01d41a586950e8242dc1ce843f1996159c63b80b9837202e201ec0070c32185c03382010c3e019c00380690c32186c1118be917da2fc4138806307522fbc1c68413083e0ff45f98bdb086e00f406c82430d1a0a260c68be08447019c03486190cd6185c30d866907820edc6568c89071a107c10a83fd04d2302c12187c9026e088a100cbe518b60edc63041fd822604620e5c215066e1ffa06ac06901be0354604400980d23c9c6488bfb000e319410a80df195607f465880450c3219ac331861718960d0c004869d0e1205ae877823b00ed002603a8009039501160b58bef008a2f920fec6190c2e07f41e7859a83fb001c6328cab1976059e5fd803700d2324410a82710c3219ac331861b0cd2312c0c68167086e32fc75d8353082630442b882010231059e5fd80691922037c14481fc800f059c0034289876e3322109c069042608445f442858af20f720ffc55d179906062ab87f8800f07fc0c0800707b90a0603486190cd619a4096c1bf288200e658581ea800f186430b85fd0b3a001c09692fa800f185c30c80390b3a155c0f5823b1fda01a42fd85f70cd6198c30d8669050a09f471692331c0e0a0409b8577185e04840e0931d186230a4223800701da11d428a83270ffa30d2142c6170c3200e42ce855703d608ec034866b0cc619a41428c1905a60b5c19281370686001c0c98c16850b185c01c82d70c2e186401c859d0aae04dc30c81eb047601a433586630c2e19a416983250686064c0898c77000e323a0c0c18117ed0a0630c861b029e09f20c0c6191fda07ac034866b0c3619a40898bdd2466381c0c0812083ff1ae4033827b17f607fc0e5427b8c32185c371426b8c32186c1a98413072900e601c8c9902cf016403486190cd6186c33481eb0b56488c1ca841f024100e603486190c2e32145f5803904d6328c2d2859d074a155c64d8ca102ce000c87b817f8d2a1d047e6416780d2321406f866b0cc619a42728167194a05fc21f8149243d09ae0348c850436046a0ffc3cb078232c20e5ccaf078633220b5c039006e31620b3c05522d5051661b8c77058a32a207fc5730ff101a60b3861900d207ac07f81cb0c2e186c0a2816984d631520b3c61900d207ac07f86170c360b5c62a814582c202644cf406981fe072c33586170c360aa4034813f05ae06b4691413f8bfa4bec0a893e280d305ac07f82a7039618642fb866b0c2e19a42fe827b019a01a497d816927c23f940b381ff049a1fd41458dd9014e4f52034c27b019a01a430b82d711d22fac620866b0cc619a40a2813f02fe098c619427b80d203fc15482a7039619ac33186170bfa21cc49482d711d22fac1a08c4123c204fc619416b81fe0a9c30c86170b4a1b8c03381cb0bf617dc0b5406981fe0a9c0e586190bf617dc30b801b00d2019c2d2816b8ae6178487c8dd715d101a607f81cb0cd6198c30b85fd00d224a416b8a1d068101a607f82a901320a9c30c86170c36243403482d712ce3282034c0ff04f60c2c4399341039617f497d816902625104034816a84f7072c0e99095138a17ec2bc881882d303fc0e585fb0bee17f4494816884d717f497d814f26e503fe07f826b0cd219ac0e585fb0bfa0a148bf824d27be48049f040ff819e072c30b82d3192a17ec33585f90cc619a400c8a9d01fe510489d93de84d7446430b82d30c3207ac62a897f23da048c1848c948397186430b859d0c32185c3fc81cb0c2e177c3688ccc84bf2efc2e78bc68397006c2ef8ccd039618641b68bbc839718640e585cf06da2f1a0e5c619039509760b08c14848f1e1c32e87dd048d07b62e0944c81f7197438b87870fba1c6c312851b201a4f9415f8309156a0d5c3ac80fb0bae175409c81ec82f327140bc827a84b7032416e4245848a27d212cc2811ce909460fb811a820b07ac082424f940e1af2125c07d05ad091e9f2921708820c2439a87170d220ca419582bd20ba038c0c781fa822f)) (q (ReplayFast.packedGroup 6 0x2a8201bcdef244e33aa019cb71000e18642fd85f70c2e00c41ea8ca301fe00c414890c50fe500c630c86170b4a185c30c885e80130eec03340078c2e06cc01880330aae002400380690c3219ac30b8669006e07ac1328039007a2fd45f3821317f61694022835f07b101161d286190b56186c5f78ebb26762fc45fb8bf307fa51ac86b875f0c6e2f8201ec66900d219ac30c81eb1616007c13285ab1fda185c30d8a770436083c63a8c790b4a00f409b827d182e052463b403d874a155c01e8c6f219a1a543a08f5118e100f630c861b1d764cec6388c73014e450c094874b008a305a01cc0310cd201a43358619001200dc0f58b0b003e09942d58fed0066155c00386170c3632345f48c69190a29dc1098c910b4a0e9401e8c8719123aec99d8c8f1916029c01c914302521d2c60c80458d3e28ca01ec55700d2185c64484312592487a01cc0690c32186c09b814904fa3062018c00700d2186401c81eb0382444411d922300b201540188c8d17d230246438c19080e0ef49708149191d00c679780390382488c02c80310c3207ac11d91110012001c30b803d0436083c63a8c0718de31e48fc8407137e31c201ec0070072444479781c124460164018861903d608ec004861717ea2f9c5ed8bef042647e42038bfb137e2fc201cc617001206cc01bc03700722f941078c4c80730854161403780d22fa4629820b18d100ce00480690c32185c2ce87f917f6324463c820f0365002603486190cd6185c33480090b3a1fe41038bfb192200cc01b8c6504c208544c7403780d218643358669037e00e2019c619047607ac0348c9118ca08f464140098c3200240f5803317ca00d608d853d0de100ce00480350c3207ac30b811b042a31540b482d68013002400380690c3219ac30b866900662fec2d2804507b100ce01a8033023608541408c5a806700d40048557000e01a4335866900a6159c6628ae900ce0f6c019826918ca3aec01b8223007a32fa029c0070c3217ec2fb86170ada16941ec80690cd619a4022c033130900f68af9142806b002400380690cd619a46488c8d191200d44c28069000e155c0048be9192232242b38c93191a00f4604803518a6186430b807702c20c2c1fe804500a6321c75d8c8b22863afc3a18c7d0dda0282029c0e11ea2435c3af845a808b001c0348c8d17d232241d9806707b2323c75d8c8b06a20764145403d80d2324464680e1006a314c01b83b30c3219ac30b8669011e09a403b816106160ff401e9441023d00f604b81bd0d4900d603486190c2e00cc8b5821f03d6321c0188c0904760922004c0690c3219ac334812d00d200245f4861718a608640d9403380b245aa004c00904363cba004c0690c3219ac334811b042e04b45f2400780ae001c1428008800f001c019803d006a32f201ec069191e318433586691d76104c1348c0f110e059a01ac03317ee01a4647800718c200dc65b80091b3a155c022403380d201cc029803301a2037461f4033800e00cc004857900ae3f5c30c861b017245f40298073007a03641d28035006e088c0b5869b0db630840b980ed0c3623ac09b8c450cae39246538487197100d606f817301da017406c83a50c36316c21b816b006a30544758137187a06c405d869b18ae1b6c2438e4918c500ce05c805300e6001c00480d501a201d462d8c05006605aa03ac66900d219ac134861b0c2e00dc0b58c0b048601d20b5c6190c2e06046ce40d1800e002403486190c2e32246298219006e060491640b980a601cc003800900ae00f406c83a500d20ff4230841f01aa02e46448c530432149a05cc0d5043602e462d8c0500660ec205cc03704461a5c84e87ff181636742ab85590bc6304a029c07300ae0e94003806900a60ff4209841f18ba322c0e58c0c80a701cc003800900ae00f406c83a50af201a430c861b017203b47eb8ebb00a605cc65a8c5d19160e5401b822306921a5434d87410db60fcc660844708ea034427b8189231e311a05cc61b00e6001c0048057074a01a433586170cd209a405c888702d6255c604416b800e221c33480690cd609a430c861702d60584602416b8012086c00388870c2e02420b3c617057102e606a806902e602e462e8c8b181a085c8f89109230502e630c866b0c360d4c2b8818680e7001c004803d01b201cc5f98ebb082602e206cc5790bf617dc148856d1fa901ce039800900d22fa40038be5042e015c0bf85790cc603640768fd7141a11d40688173047613dc5f085150cb206845f640d980e6001c05ccbe500d22fa45ed82430cd219ac134861b0c2e01d64438a2a80e7015c5f8835102fe001c5f2806917d200f41d2800907fa107c5ed87ff0d4a435c949946b17fa155c14885e280af09ec00440459faa002201ec0090af218642fd85f70c2e03fa004c167000e186430b80091992318406c859c801305ac0b3800700ae06e41e7804500120e9403a86950e8242dc10083a500d200f46448c69190e0d2c10580b8807b0e9410a92c1007a3f346374009800e059c004816b00ae06e41e7804500e6071c85f407580d2177461f8223187901ce1d280750d2a01cc1d285dd00d230fc111c215109901d6034866b0cd209841e783a50e82080403a8c7f1f9a3202100c3a518b63f3462c40758e820e94034807519123f346434075874a186430b821501be) (q (ReplayFast.packedGroup 6 0x3862d58fed01c201f415d417f9d9636fc11f8ed482f711540334021805a008200cc0191789041600c810482f300644744177803212da0b5c0191799024600c809082d300645c04167803212120b2c0191185058e00c891682c30064368415f80322a720acc0192489052600c8afe828f006456c4145803225ea09fc019176d04f600c8bd6825b006454c412580322dea08fc019220d013e00c804e817700645e8408d8032293a045c163006501c612f8bbc80ab038c1398070804b038c05d401ba3be40b404640199142015408f802500360062012c5210116009200dc1d30036271208fc01b12161f043cb811b11c62dd428f8b6e8233132c019411391e624da088cb7303ee271a044c0891cd5043e48e8032820f229414c892c81ff10541ec8066800f001c3ab40fb800e067a070c00704ad03760038d0081b3001c6a340d7800e272206ac0070e0d03460038e708173001c80940b3800e4d9a050c007083102660039348812f001c843408f800e4d2a043c00725a101f600381c480ef001c3374075800e1852039c17b00cd01760b2803280330154087805d0032065424a884080330154087805d0046006c03380190192009c57b86390f762a5c98f8b4b0812091200cc0070032043c2e28d010c161804304860d0d060a8c2fa405d80aa043c02e8cdf095e210202ec11b000e019c02a801b021e17145ba864d0032188c02e8af701661b9c3a68ed30279017600380550036019c0888631021e17149fb838900e62dd432686230c6a1f0c3c287b91ff61eec3b887250e1e350c00c8b7d109e1e4c51480b305f208a40f98b5d04b6017401985a914ea2334198832f0326276a039c055003618c42d186230b06146403986350f821e5c4e08b6d11c61582039c05500e6015408786310b46006417c85c50166019c57b801b27ee1a6410185830c12046c03a8269264624d203ac2f923be2154669833b260101ce003801b0c4618d43dd864d0032043c2e2874d0f0e03240af86e71da501c6220823680d3038c0d7405580aa006202ec4cd09ba43ec22b847924e212a4189850704421d4c92b84bf0b4e11f41f44055813222845b34043800e18540e2881f0576041c0ac4033806600ac021403380662af2022c64b008900ce019805520e22d4a02acb5311a2017402a8b9c80bb2d4c5ce8043170a19e429d88c480af0c245cf40559cce2932029cd13023501261f5840c80872e6c00c8b9b01322e6c5ce801b22021eec3878b8d155e00cc5cd8023021e074c5ce801b281900ce0298b9b008619e40248033173a0c24313895f0cee015429d82bf00ae05dc38a4057857e0af40868209036901565ce80430cf2012445e937a806701540198147157a2e7451a8a2f02350156029804300aa19e45cd4055800e01542db924c80ab00cc55e805500a62e6a02ac055171a16e45ca4055a58a29f408d82e31725014e0198018809300cc55e404581f6091a021cb85173a257c0198abd0d1e04349328b528073001c6014033805600cc5cd81d7171900ce0158b9b003605e45a940318f521df40e681e500c20b1a00bc18f035d001e9bb8017000e198c01883d50066054428b80448067001c2fd8033006217dc30b861900d219a42ce857708be19ac8cc8269009201da018c0390066001c30c866b0cc6185c30d8669006206b4a1d87f903f900c601980070c3217ec2fb861702a2328c2b687f8802f186430b86b90dc600c400380171b2a00e433586630cd207f200bc03300ce00e430c86170d7250ec00b8cbb075e331201cc03300d2001c30c85fb0bee19ac30b86690072167408d857708be3184a2081d903ba098452040398c2e332430c87f9006601a46478cc9000e17ec2fb856f08be318410b811a8067001c334866b0066010c30c81eb0096488c2fe80690242432c2fb84a1000e00cc334866b008618640f5804b244607044c8815300ae00e2021c053022601540218053007200cc00380690c3219ac30b866918c233241ea83d3198632dc657816104d20984074919921960a3409b8c3701f201c466387fd028a159c5bb4055808601a430c866b0c2e19a42bc805d18c201544c2816080bb044c029405598ee33242fd85f70c2e32dc2b981fe80a7001c335861b00aa06b433480690cd6014c13480430c32185c12e405380aa46640034039800e00cc02980430066001c03486190cd6185c30d86690be23a6406b826905be00e412e4057800e01f4019815100d219ac3318617052620f2021c04325b600cc00380690cd6198c30b824b0ffa30ea021c04325b6136c2e6861900ce044c02b8a171609015e0218113000e01a430c8617191e33242d091df275a155c2b38c0f18c21f5c63b40438066001c30c866b0cc6185c334804300ce015c0a9805d0b4a046202ec6190c36161c5b34057800e19a42f88087110d010e96d84db0c3600cc2e680070cd6198c33480430072308c02a801b0232118c1ea8517119d0156019800700a705449bb4043a5b600cc00380690cd6198c30b8d0b0686010c003866b0c36069a01cc0070c36054c0924033806600e40228053000e01f465186190c2e04fc3fc40539942185c30d81e6808b001c65083d5193a186c620803d8a0a2d7201cc033000e00e464d8c9d00ce00f41d38c98807b001c30c861b0cd201341c6839306a6477c213403981e2) (ReplayFast.packedGroup 6 0x1f5c033854281fb15244c340fb803240ac060804d03c608142c992ec81cb38e471780ab1c65037671981951c710036006801881af192c3e58719061234cc123408d811a2552063d3b9003102c6702801880a30144771811b03ba006405880bb0b32165c06380711f51031e00c802b023602c405d859700a23b8c8138f5904124f3400140bb8c8e0062028c01901622ffc00c80b1018e3e9c2cc8fed03d608ec06b8fa51f26014425293d3087a07bc0cb817f036e07040df81711e8e000c16d80bb04ea089437c90d7036a06c41a8855f1f3a2d8c7d440d7803202c4905862d0b3223dc7ce81eb047602c464f8f9300a210dc1a881ef036a06dc0e081bf00fa1d0c7a38003098a1bb413a91d0818f26d400c40b1803200ac058862b0f5e19143328667018e477c00d8267003200ac05887af018e18ac32286650cce006c8ef82ad039603460008a288037006c0f540c79f46357c0208f9281633e8c7c980411abe477c7d181950082357c0558f8b1bca4bcc0158fa71f16480c7ac93510b3e3ea40d58549048602c40018207044e066c9fa8a48818b064c5e740bb805a02be40f822d1245023604680c909a2023a046c08d01222d9a050c1010fa5024608d8b7d00562acc184809110460d6c10486748123173447193d1003102360468b5d023600649dc85790ba62dd2047c10f003102365be802b156606a42968da5267e2dd2027c02b09c2013a039d20b0031017626e805c805700ac00c40658b5e11ba027c0c512e9011e313830900ae083438a4035806a011c6b4838f1f71011e05581ad1ad900d67da8d6700823ec2017c9db02ad00866b08f8d035a3e5200cc001024900560fb867480272c2c0df843a800f189c38a40018042001c00086e30042006400a8012803300840038165218600640b48812802747a41af813f000e02ec00c4007a4ca2ce48f4802f004200d400380010a92152c0468047002607140d086ef03e6071a009c01326520b5c6af81811f45011e010800108a2059c2fa82d90636057c0dc819f1f0500be003802f006a060a017c021006a05e400380010902005482c8bb326520b5c0f9812f02d6168c0de8073037200ba01ac007022a47a41bb89f10042001c8388b3903a604340ac81cc800f000401080c70042001c09f810d023e0564836402f88de059c01a40078042013c0178007128e043406e40359cbe3e8c0a08ea0800f41c40108ac1004200040039071005e05e418d82d902be4ca457e402f802a009c010808d23d2151400090711c9605ac16b81bd0371001e5d9811d01fa222c0038bb323d20ddc099811d029a2ce432a80fd00020084240881f12fa04bc24d8d9907ea04ac22581610a26059c7ee8d8700823faa003c007005e18bc907907104fd001e003866d000200843da402f8042001c33680fd0002222c032400781fa0004010848123d20e141c58377005e001c5d99071029a00d405781f3025e05ac2d181bd02c2177c7008047012100d600080211eba168c0f989e8800f12048f48385071603f41bb802f0c1a181c0cb826320e200d42e38006806b00848f48385032e098c8388149027e04340964001811e18bc000837f037500069328481011e263408a811d03e600042bc861101ad00060008021006a00640478949004200049328481131a045408e813f0c5e470c0a491e906be0dbc05081632089023e0108001238605240b592c3003216743fc851b0042006401a81eb020a14dc63390710f2204fc3ba4021a4ca18b413f808f022a04742409249028e18b407293e125f6475c96b86650cbe03448f4852902da18b4240920f01f6028401088e081cb0474240924902a6051c31684a323ae0392047c08f023503de6ea8cd1008204ea047c4810c5a023c0a7920a811f00ac0a3810d0902492409180f7011e0514316814e828b051c0f5802b0c8e3b442bc87ef103647a2091c97f1306048c34788ec81ef00ac156408f8c5a12048b6814703d604540a9862d090207cc0a281770366023c04b80f714f506ce3168481029e276a0a2c14703d6051442d86710a0a28f20a2c1f3023a120492481530c5a02cc04b8a13028a475c7708101144105de240862d029e3b8a0a9c62d02ee12040a99089029f053c2514153a3d2197c00081470c5a07ac01582ad0902054c5ff864701660f4c0d141538cbe00040a3862d02ee07ac01582ad090219040a7815325f602cc14341778c5a09fa0a3c4e323d20ddc24092490c5a25743c1920f09d2128209ecaa70b762b5206ec1770259023632a808d01ba0762046c147011a04f41848d130365041616b8104811b075c04641d9804e075e00a8124825b4f7409641cd829204fc82041cb9bca3d641218ee2838f2a6c16c41c586fe1f920dec1930235068680f81b9037a35840d08f94837b407c0dc8181032a35720dcc64902f206e480f8d63118e3eaa0dccfa71f5604047cc41b5874a0e6a0d8c3a50741019e1cc8066835f0d8403341ad875a019a0d3c3b300cd06861dc8066833f0f140334195876a019a0c9c58500cd061e2c5806683030f2c0334171897205c2019c4c9006505fe244803282fb194c019412b888604aa0a2c62f0a19007602f801c81f7195407d40df81be05f209dc17f0276374c11e8dda827704ec29f413f827e00cc2688144827f0494455813f09aa051205dd0430175)))) (q (q (ReplayFast.packedGroup 6 0x3a407780d3005a3acc74b8e471b72018c054843104e2064475781c306e62c5c2a486a107fa1ffc74140258052000400f802f00ca0c0407880b1015a04a401a803d01de03a403680a901e2067c03780fb004901b66fb8e351eda05d41938132804b00947058db11cde01b472d402580be0b147838e211b9a0094795403f820239141628e88803b00bc07480f1003a372c1628dae803b00bc078800f003e021409b803b02ea063401780ef01e206dc03b83fd162e023c89080f9003a1b0c0d786d9007e3d9a047ce731cda02ac7344077806e3964193813e80df3f3c7188fc71ed23abc6f9806d80c600962188175004901ae0358fb91f7a02a47da406b80d63edc0558fb280cb00bc00f808500ca054401a814d01e202c44d8406b801204047d8406582be00d4000802f01d203bc078802d0cca199c0a78153024203240288065037e0dcc4dc894f030a194432e87170e7e05ec08d813b1432044c0f68b3a80cb00bc078803502a60144000814f019203bc33380e90cca048405f80c10256167c102806501fa046c0bb89ce80cb007c014888b029e19942a989b903a6061445b85f2806b02ec017801f010a0544033814f029226c2017c001006a01b42cf806f006a00bc016806d018200a400f888b00d603fc3c0807700ca154c09e846f0a2a05144be8499040a0594100807d8396046a032c02f006a01ac07f80770a8e02640328029017e1f6c0474065818601ac07f80350a8e01940a280c3005a52b4017803380661e0a03bc781018602fc332814f028e01943c18027016d01ae00f8029006a01bc017802d162e15242a2807708d601f40a980a5004e04a4127811b09c201aa03ec0c100da01bc01a854903fa00a400f802f162e01dc23580d9025200d42a4888b00de00b440f80c300da03040ae8155029a1e0c102849903a22d742f4811b0ce2216c3e9804109fe238c6c54077806a1524037806d018208140504075849e013a037c035005e03cc07580ff00024bb42a48545022a0bd4a31404380de04046ae403581b600d40008b16806b019c0148035003e00bc7ae80c1102a00b440f8667038100d60a180da805f00bc0f980db017e00a400081450d3201f40b8817e805f01d401780ff0a8a00d400f8029017e07cc000814513622c5c09a8043036a055a021c023013e045407a402f80ea00d403680c30182179c00f80291116081401680bf025607cc07980ed000205144d8813500ee054c0b8817f008605dc017407780ea00d423785c503e6025c0da8076812f00a405f8145006a000423780ed01e6030409581f3017205c40bf899d00fa05dc6de8a28806b00040a78517017e0304095846b162e05dc01a40758b3e01b603681c90052007c29480c3018217949ef406d812e06042e4809d023e07ac04b81810b92030403a8235013a059c0b2811f0052007c29481d100da03d421180fe80db0304076806d01ee05e401a4075812e06043308029003e14a40a080bf005a207c03a81db08d6071a0edc0bf0e22071e186809a8303059404b809d023e00b400f8181015e172a0c0c09d023e00b400f8391012e199407f846f0a2a131404e811f005a007c1c88165006a12440bb416d83d6068a04bc09d023e050c07f80f301da025c0b68120812f03fc07680f3012e027408f80c102ca00d410381c7030205e40ed80f703d61f4c42d80410156349207bd441205203da103c1650c2600a400f8529018602fc060920927be51040d28e3f0cce02dc8db851500c9080610087ed01560e3c6a742019a9a3d940208f68812f00b400f80290a5205040b281f300ea207c03e8087012e027408f800125da03fc01a80f301da071c49587d310b605e40208cd082af093c0a98076813b05040ab86650cbe199c04e8097010e01f406081e5022a0a1a04ec09d017e026a04ec1410052055c0a786670cca02fc0bf8171013a03cc0768121004d027605f802902e205040ab814f0cce19940a080c3017e0304014801f0bca009c6a8809d049a347a0ffc8a317710286050811a83fb081408781a28287000497640a18286028442d41e7808236120a1c4ed0fa601040a1413d8b8a167a015c02b02790796015896a820f00ac08341138056044a00cca0f0031078e8cb8018821700ac08541d984a600620ebc02b134d07360158902819f00ac06741cb805624120e3c02b11fd07160159118838300ac49f41bf8f5e00620ddc02b0e4506e60158620836b00ac17f41b380563a8a0d8c02b11f906b60158942835700ac47241a580560c820d0c48b0031067e01581a480b7016c00c419b922a00620cbc02b1d6d064e3568018830700ac3a44181805625c20bcc02b116505de01588d682d7510c00c4169a71a00620b3c02b26d9059601588ba82c70d7400c4161a4b600620afd2d700310566819801882af190c00c41538c8200620a7c6790031053631f8018829318f400c41478c7600620a2c62d003105063158018827f00ac559413b80562a9a099c02b125904be015831a825b00ac565412b80560c62092c02b15a9048e0158ad0823f164c00c411d8b2e006208ac02b0559043e01582d0821b166400c41058c8a0062072c02b13fd03760158ac280cf1e8400c400f8002014406e8e3b1c7238cc0208ced01ca21440a88e091c1e062c8ef800f2406389c03180fb1c3e09bc07e8e190412) (ReplayFast.packedGroup 6 0x46b42208719031e09cc071905d0062084485d85d8800b094400e80050baa175c325801b06124174009831d000e1c6c38e857f0e1e1ccc15e83290a6201e4005401d800a192ca1185c103be1c4c38687910e32162412a928108f60d7c2ad905d092204fa002c0050037173c09240058612014c2e785d50bae155c08d81f7001e04dc092830904f21fdc003871b0e3a063c38787250e660af419481d303aa037c10b8071053a0a5413c8309000e063c06885c7003602f417a826104d20bb469c80051e41006e4408a931422352200bc137001d004e28d83090c4a001c1648103031e1c6c38f871d0e1e1e5c39993b70ac60ca4031806880070544001400b8a36004c0f080e30036077c18486270c96005c030800b00c6504433a871b0e3e173c3aa87b30f2e0a8435185630e061c2c38485310a660a5c3a88763008a13ec25d84d90d66012200bc0e3002e004a00dc18f0882137c9f287dd0fbe1c3c38e82bf156a04e40f840138612512490b810320ce2ed40ef87dd03f2062c071870f057e43fc6788d068023015ca248a37104646b40c7805f00a9003e08780028013199c332944100260a0c84a81e4800b04348ef400382be19943338003000a5104004816f037e004c0679155049900260008a29000204fc00181f5017615e410e811a800b02fc0658003017601cc0008205217a06fc08e801f25da11dc00e40038012071408d8003001e28740a5800f00120334065811b000a00d42f381c5007a00e41848122801f002406680cb0236001401a85e70336000c03081c5031202ec0398001019200f41ea83d300a2287403f80111296276400d83fd0a0a003a00dce911d3a3a7c75380e71bbe435c11840058012071405f815f0cca01cc23b802f00a2010c8ef92f3000a459c495400980020024046400f9eb63e347ca80e706e900260008073001e046c00180bb0012066c01a80c9007a00444a58d9117c50046008811a801f00240cd80730002032401e811b001e0046325886901ae04b2007c0090022046c4ed8003001e057c3328667033600d432f8073028a000401080250036013a012cfed014e4c7409081ef01460164115920d19e60382010c19b1295006e0cd8fed0002381c0ae400f8012066c008816c8013003c004802500410026007801102be199c32f8665017605148ef800512560484132801b22ce012c2a080c10472035417781a0800b057c33280bb00e623d4000800903d6012c00281e880130004039815f0cca02ec47a8051004e01cc0af8665017623d402891df137200a40df811b0d8e049c0048ede805301cc0af8665017623d402891df1372177c01b8028801f057c3328073000202ec0a2803323be23d49799085009a003c4d88131108a109c048838c806702ec000801101fa068a008c15f00e600ec0dd80510022033c019403b8076046c0cd8035177a00d414a803d024607748d6403d80022df201dc11b03ee000a01cc003012a024c2af8f56806f2d045a485cf167d00d608e8158806703bc81691df03ad00be58691670d8d00b618480dc80533eb40048f90804f05ec5ae4025804a35741c78f88804b02ac0208d5a8023010c6b081a71f2900160138115004a003c00f8083000a046c00889d5020206540f34027800a3d72012c00f003e020c07f8b170b8a2594002c11f001e00a401292ed162e1714013800512da019c2a4802d0072144491f8424805b001400f802525da2c5c2e28027001e00b401780af022a00a44b680831116153c01a820501961f6c03a8425029a00ca01ac00f003e020c050402f8052007c013802525da2c5c002896d0252003c041888b0356363c03a81830a92042c0ce822e800b00b400f8027103e003c01292ed162e1714333814f005e26ac0d5802d003e00a44458145143a1e0c1178005013500be007801f010600b4333814f10f202b40e7815300e9009e007801f010604bc0bb8080804b003c00f801d810603fa007c035000200bc07780f1036e00b4012801d001e3ad47588e9501563ab41b98b170a9203ec29683fd1d0201b4745400f803a00bc078800100ca00f4012800f02ea00ec00f8035010a04dc06080bf01d207cc01f80ef0186009c04780f90169009e0ba805102a600b400f881f00520dcc58b854901f6222c08f83fd12da074401b85e3045a09647278e59020e23e200ec02f01e200940748db700ca000401e8029017e00b400f881f1bf203040f9803f006a37d40558df106e6152407d888b03a200748638dec804b030405f802f01d203c40f98065000200f401f80b1004e009201fc02d003e207c0148135028a054408286671ba2026c04381a4807b00a401780f1003e02c409481650159009e01e803e804b009401780f1004e05940354027804a00fc014802f01e20194016801f103e02c401a800101d203bc06980c301820dcc2a4888b023e03ec0e885e3045a009c094809700ee37dc0378eee812f431c7b14077886201dc6ff8dc11b9a36c42af818b03f501de0378ef91d82386c2af946080df090c514403f806a000401780e901de06dc016803f1d663a5c6dc80a91d5e0dcc58b854901f614b41fe8e831d1a01b610486dc807f06dc016800902023aac7498db506e62c5c2a4852d07fa39fc07d86dd04123a22012c02f006a0004012806d0012040475580fb007d01b601a8001005e)) (q (ReplayFast.packedGroup 4 0x46c00c800b008e09e426d8d13003e035c2db854f0c0605a4010835b042e208a010c003000a09dc5238bcb0352008c4b9401f8002058406440198016007c01280010006192c08d812d001a048c00c81d901920082006c00d03790096000801f0016000c325852d02364edc0c3857f20ca048c0b180c9032e1d9200fc3090005006e6a1866500cd003e007815b00f60f74a07885506fa06c2005c0c7002605cc00d801f004a000c184811b04f2136c02e812f00150096000811b0192000c325812d036621a200fc00102360324001864b003e00840ec8f5d0246177c10181f7000a3cea010c1b91352039200fc001002605cc00d811b0192000c18480d704f216dc26d84dd02d6153c2aa817d0116183c301852500ba02cc08c812f108a0134454401b8236000c00b802d01ba004468981dd147a2e940ec891300fe19d2009c0010119000e6728001018e0324001811b178e077476790188007031c00d811b003a004c00681f3028a006c00e8f5d001e080c00f802303323b14001401f800207fc23781111e69000e000801b1ca2074c2e3800f0192090415e87170cba000c00081991091000e51d9167000626c200ec5c70325006e000811b018e03245288b4b1351004e00680c48017045c7df400783ba208c1848005276e077413c870d00ae) (q (ReplayFast.packedGroup 3 0x140fb931280070004004800b0236000c003813e8013000400481d3000604fc03e91ac80170004005801316ce00340b4860100b5003600e8001019200240e980030c960af438687170e321974015811b0006035c3fb8bca80170004046800903a6000c00b8173004604b4084944900220174545400980020034296800b0006192c08d8187002a078c0b180c9001e002400c80e5035a26a200cc11b000e000a00ac11b0afe000c0038122801b003400d800d028205a408d80190016000c0968ba5008e09e427f81cd00ba04bc5458ee9042e0222006c11b0032000c0068bbd000a0052006c00b003e0034091401f8006) (ReplayFast.packedGroup 1 0xe000c08f80050001001e01e80090236001c005400180022dba005c12d0236000c2bc90bb024900260008b66800b000409f803d0236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32438 : (runProg 6 (evenMask 217) (s32438,get4 s32438 0) p32438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h42 h56 h64 h77 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4054,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R Z5246 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z6031,Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z7036,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z189,(R (R (R Z4709 u56 56) u117 117) u120 120),Z189,Z189⟩,⟨(R u71 Z1158 71),Z5566,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6466 u99 99),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,(R Z7406 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R Z4927 u42 42),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R (R Z5695 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2463,Z6755,Z2463,Z2463⟩,⟨Z3545,Z7579,Z3545,Z3545⟩⟩,⟨⟨(R u77 Z683 77),(R Z5061 u84 84),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1753,Z5817,Z1753,Z1753⟩,⟨Z2674,(R Z6870 u108 108),Z2674,Z2674⟩,⟨Z3759,(R Z7736 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4243 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5270 u42 42),Z1023,Z1023⟩,⟨Z1966,(R Z6142 u99 99),Z1966,Z1966⟩,⟨(R u57 Z3020 57),(R Z7103 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,(R (R Z4781 u56 56) u120 120),Z289,Z289⟩,⟨(R Z1205 u56 56),(R Z5597 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z6554 u28 28) u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3372,(R (R Z7448 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z487 u90 90),Z4979,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5716 u42 42) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z7603,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R Z5121 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u43 43),Z5838,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2716 u84 84),(R Z6894 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3806,(R Z7758 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4530,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R (R Z5300 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3115,Z7172,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z321 71),(R Z4848 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5634 u117 117),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z2319 u13 13),Z6670,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3424,(R Z7497 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z553,Z5004,Z553,Z553⟩,⟨(R Z1655 u80 80),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2590,(R Z6814 u108 108),Z2590,Z2590⟩,⟨Z3642,(R Z7639 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5153 u42 42) u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5858 u117 117),Z1833,Z1833⟩,⟨(R u62 Z2790 62),(R Z6955 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3862,Z7794,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4635 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,Z5519,Z1124,Z1124⟩,⟨Z2057,(R Z6386 u108 108),Z2057,Z2057⟩,⟨(R u126 Z3197 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4895 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1471 u13 13) u30 30),Z5656,(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨Z2411,Z6731,Z2411,Z2411⟩,⟨Z3489,(R (R Z7524 u28 28) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u77 Z631 77),Z5034,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1713,(R (R Z5773 u42 42) u127 127),Z1713,Z1713⟩,⟨Z2635,(R (R Z6844 u28 28) u108 108),Z2635,Z2635⟩,⟨Z3692,(R Z7698 u99 99),Z3692,Z3692⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5182 u84 84) u127 127),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1871,(R Z5970 u80 80),Z1871,Z1871⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6992 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3886,(R (R Z7829 u99 99) u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4111 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R Z5254 u117 117),Z971,Z971⟩,⟨Z1940,Z6058,Z1940,Z1940⟩,⟨(R u121 Z2958 121),Z7048,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5571 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6506 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3326,(R (R Z7416 u80 80) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4934 u56 56) u120 120),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u27 Z1560 27),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2477 u64 64),Z6762,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,Z7586,Z3550,Z3550⟩⟩,⟨⟨Z705,(R Z5067 u84 84),Z705,Z705⟩,⟨Z1757,(R Z5822 u127 127),Z1757,Z1757⟩,⟨Z2681,(R Z6879 u108 108),Z2681,Z2681⟩,⟨Z3764,(R (R Z7741 u28 28) u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4419 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R (R (R Z5274 u42 42) u56 56) u120 120),Z1047,Z1047⟩,⟨(R Z1975 u110 110),(R Z6174 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R (R Z7133 u28 28) u108 108),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4816 u42 42),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1222,(R Z5607 u127 127),Z1222,Z1222⟩,⟨Z2259,(R Z6586 u108 108),Z2259,Z2259⟩,⟨Z3378,(R Z7459 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z491 u90 90),Z4984,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5729 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6800,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R Z7613 u99 99),Z3594,Z3594⟩⟩,⟨⟨Z774,(R (R Z5128 u42 42) u84 84),Z774,Z774⟩,⟨Z1820,(R Z5842 u127 127),Z1820,Z1820⟩,⟨Z2723,Z6898,Z2723,Z2723⟩,⟨Z3823,(R Z7762 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R (R Z6336 u80 80) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3123 u108 108),(R Z7211 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4862 u42 42),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5639 u117 117),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨(R u77 Z2339 77),(R Z6694 u108 108),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3430,Z7503,Z3430,Z3430⟩⟩,⟨⟨Z561,(R (R Z5009 u56 56) u120 120),Z561,Z561⟩,⟨Z1659,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1659,Z1659⟩,⟨Z2602,(R Z6825 u108 108),Z2602,Z2602⟩,⟨Z3649,(R (R Z7648 u28 28) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5168 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z5862 u127 127),Z1837,Z1837⟩,⟨(R u126 Z2818 126),Z6965,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3868,(R Z7801 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4662 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R Z5531 u127 127),Z1128,Z1128⟩,⟨Z2069,Z6406,Z2069,Z2069⟩,⟨(R u126 Z3204 126),Z7267,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4901 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u77 Z1481 77),(R (R Z5668 u42 42) u117 117),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R Z2426 u43 43),Z6740,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3501,(R Z7535 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z5039 u56 56) u120 120),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R Z1736 u42 42),(R Z5777 u42 42),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2648,(R Z6849 u99 99),Z2648,Z2648⟩,⟨Z3727,(R Z7708 u108 108),Z3727,Z3727⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,Z5986,Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6999 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3997,(R Z7844 u108 108),Z3997,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4150 u42 42) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z977,Z5260,Z977,Z977⟩,⟨Z1950,Z6094,Z1950,Z1950⟩,⟨(R u121 Z2962 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z267,(R (R (R Z4765 u56 56) u84 84) u120 120),Z267,Z267⟩,⟨(R u71 Z1174 71),(R Z5580 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6526,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3339,(R (R Z7434 u28 28) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u26 Z452 26),(R Z4969 u42 42),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1569,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1569,Z1569⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6782 u80 80),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3566,(R (R Z7590 u28 28) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R Z5071 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R Z5828 u117 117),Z1761,Z1761⟩,⟨(R Z2691 u56 56),(R Z6886 u80 80),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3780,(R Z7747 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4458 u56 56) u120 120),Z35,Z35⟩,⟨(R Z1070 u69 69),Z5287,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1984 7),Z6190,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z7148 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4835 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1232 u120 120),(R (R Z5613 u42 42) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2263 u42 42) u43 43),Z6622,(R (R Z2263 u42 42) u43 43),(R (R Z2263 u42 42) u43 43)⟩,⟨Z3385,(R (R Z7469 u80 80) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u107 Z523 107),(R Z4990 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1634,(R Z5734 u117 117),Z1634,Z1634⟩,⟨Z2573,Z6805,Z2573,Z2573⟩,⟨Z3615,Z7622,Z3615,Z3615⟩⟩,⟨⟨Z782,(R (R Z5138 u42 42) u84 84),Z782,Z782⟩,⟨Z1824,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1824,Z1824⟩,⟨Z2741,(R Z6913 u108 108),Z2741,Z2741⟩,⟨Z3833,(R Z7769 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4578 u42 42) u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1108,Z1108⟩,⟨Z2030,Z6354,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7223 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4880 u56 56) u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5644 u56 56) u120 120),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2358 62),Z6717,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,(R Z7512 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z580,(R Z5015 u42 42),Z580,Z580⟩,⟨(R u1 Z1672 1),(R (R Z5764 u42 42) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,Z6834,Z2610,Z2610⟩,⟨Z3663,(R Z7683 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z859,(R Z5172 u84 84),Z859,Z859⟩,⟨Z1857,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1857,Z1857⟩,⟨Z2839,Z6973,Z2839,Z2839⟩,⟨Z3876,(R Z7812 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z162,Z4674,Z162,Z162⟩,⟨(R u7 Z1137 7),(R Z5544 u42 42),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,(R Z6422 u99 99),Z2078,Z2078⟩,⟨Z3231,(R Z7276 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4911 u42 42) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1495,(R (R Z5684 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u107 Z2434 107),Z6745,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3512,(R Z7550 u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5046 u127 127),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1741,(R Z5781 u42 42),Z1741,Z1741⟩,⟨(R Z2662 u99 99),(R Z6856 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3735,(R Z7716 u99 99),Z3735,Z3735⟩⟩,⟨⟨(R Z915 u90 90),(R Z5225 u42 42),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1902,(R Z6002 u99 99),Z1902,Z1902⟩,⟨(R u57 Z2942 57),Z7011,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4182 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(R (R Z5265 u56 56) u120 120),Z986,Z986⟩,⟨Z1956,Z6126,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7090,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z271,Z4777,Z271,Z271⟩,⟨Z1193,(R (R Z5584 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u107 Z2228 107),(R Z6538 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3353,(R Z7442 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z477,Z4974,Z477,Z477⟩,⟨(R Z1600 u91 91),(R Z5711 u42 42),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2507,(R (R Z6789 u80 80) u108 108),Z2507,Z2507⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5114 u84 84) u127 127),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1771,(R (R Z5834 u117 117) u127 127),Z1771,Z1771⟩,⟨Z2706,Z6890,Z2706,Z2706⟩,⟨Z3799,(R (R Z7752 u28 28) u99 99),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4494,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5292,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1992 7),(R Z6220 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7163 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4842,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z5625,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z6642 u99 99),Z2295,Z2295⟩,⟨Z3413,(R (R Z7484 u80 80) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z547,(R Z4998 u117 117),Z547,Z547⟩,⟨Z1643,(R Z5739 u117 117),Z1643,Z1643⟩,⟨(R Z2584 u58 58),Z6809,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3632,(R Z7628 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5147 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1828,Z1828⟩,⟨(R u62 Z2777 62),(R (R Z6942 u80 80) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3858,(R (R Z7778 u99 99) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4587 u42 42) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R Z5511 u42 42),Z1115,Z1115⟩,⟨Z2052,Z6370,Z2052,Z2052⟩,⟨(R u62 Z3182 62),Z7243,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4886 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5650 u56 56) u120 120),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2370 u42 42),Z6723,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3471,Z7520,Z3471,Z3471⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5020 u42 42) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1703 65),(R Z5769 u42 42),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6839 u28 28),Z2619,Z2619⟩,⟨Z3677,(R Z7692 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u26 Z875 26),(R Z5178 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5947,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2848 u56 56),Z6983,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3880,(R (R Z7823 u99 99) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4698 u56 56) u120 120),Z166,Z166⟩,⟨(R u7 Z1145 7),(R (R Z5550 u42 42) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u120 120),Z6442,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7288 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4916 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R (R Z5690 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2455,Z6751,Z2455,Z2455⟩,⟨Z3521,(R Z7563 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R (R Z675 u13 13) u30 30),(R (R Z5053 u117 117) u127 127),(R (R Z675 u13 13) u30 30),(R (R Z675 u13 13) u30 30)⟩,⟨Z1749,(R (R (R Z5785 u42 42) u117 117) u127 127),Z1749,Z1749⟩,⟨Z2666,Z6861,Z2666,Z2666⟩,⟨Z3753,Z7732,Z3753,Z3753⟩⟩,⟨⟨(R u27 Z935 27),(R Z5237 u42 42),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6016 u108 108),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),(R Z7027 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4037 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4079,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5248 u42 42),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1931,Z6032,Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z7038 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),Z5567,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6486,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R (R Z7407 u80 80) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4931,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1554 27),Z5696,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2467,Z6756,Z2467,Z2467⟩,⟨Z3546,(R Z7581 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u77 Z684 77),(R (R Z5063 u42 42) u84 84),(R u77 Z684 77),(R u77 Z684 77)⟩,⟨Z1754,(R Z5819 u117 117),Z1754,Z1754⟩,⟨Z2675,(R Z6874 u108 108),Z2675,Z2675⟩,⟨Z3760,(R (R Z7737 u28 28) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5271 u42 42),Z1032,Z1032⟩,⟨Z1969,(R Z6154 u108 108),Z1969,Z1969⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7107,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z291,(R Z4783 u127 127),Z291,Z291⟩,⟨(R Z1206 u56 56),(R Z5598 u42 42),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6562 u28 28),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3373,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z488,Z4980,Z488,Z488⟩,⟨(R (R Z1605 u91 91) u127 127),Z5725,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6796 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7605 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z761,(R Z5122 u84 84),Z761,Z761⟩,⟨(R Z1791 u43 43),(R Z5839 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6895,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3808,(R (R Z7759 u28 28) u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4534,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z6315 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3118 u108 108),(R (R Z7192 u28 28) u80 80),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4849 u42 42),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5635 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,(R Z6674 u108 108),Z2332,Z2332⟩,⟨Z3425,Z7499,Z3425,Z3425⟩⟩,⟨⟨Z555,Z5005,Z555,Z555⟩,⟨(R Z1656 u80 80),(R Z5748 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2596,Z6816,Z2596,Z2596⟩,⟨Z3644,Z7641,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5154 u42 42) u56 56) u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R (R Z5859 u117 117) u127 127),Z1834,Z1834⟩,⟨(R u62 Z2792 62),Z6957,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3863,(R Z7797 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4638 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,(R Z5520 u127 127),Z1125,Z1125⟩,⟨Z2058,Z6390,Z2058,Z2058⟩,⟨(R u126 Z3200 126),(R Z7255 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1472 u13 13) u25 25) u30 30),(R (R Z5660 u56 56) u120 120),(R (R (R Z1472 u13 13) u25 25) u30 30),(R (R (R Z1472 u13 13) u25 25) u30 30)⟩,⟨Z2415,(R Z6733 u80 80),Z2415,Z2415⟩,⟨Z3491,(R Z7526 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u77 Z632 77),Z5036,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1724,(R Z5774 u42 42),Z1724,Z1724⟩,⟨Z2637,(R Z6846 u28 28),Z2637,Z2637⟩,⟨Z3696,(R Z7701 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z887,(R (R (R Z5184 u56 56) u84 84) u120 120),Z887,Z887⟩,⟨Z1879,(R Z5972 u80 80),Z1879,Z1879⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6993 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z3903 u84 84),(R Z7838 u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4119 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z973,(R (R Z5255 u56 56) u120 120),Z973,Z973⟩,⟨Z1945,(R Z6074 u99 99),Z1945,Z1945⟩,⟨(R u121 Z2959 121),(R Z7049 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5574 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6510,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3327,(R Z7418 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4966,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1562,(R Z5703 u117 117),Z1562,Z1562⟩,⟨(R Z2478 u64 64),Z6763,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3551,Z7587,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z710 7),(R Z5068 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R Z5824 u117 117),Z1758,Z1758⟩,⟨Z2682,Z6882,Z2682,Z2682⟩,⟨Z3775,(R Z7743 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4421,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R Z5275 u42 42),Z1051,Z1051⟩,⟨(R Z1976 u110 110),(R Z6176 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3046 121),(R Z7135 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4818,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1229 u84 84),(R Z5609 u42 42),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2260,Z6594,Z2260,Z2260⟩,⟨Z3380,(R (R Z7461 u80 80) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R Z492 u90 90),Z4985,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5730,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6801,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,(R (R Z7614 u99 99) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z777,(R Z5133 u84 84),Z777,Z777⟩,⟨Z1821,(R Z5843 u117 117),Z1821,Z1821⟩,⟨Z2729,Z6899,Z2729,Z2729⟩,⟨Z3824,(R (R Z7764 u28 28) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4551 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5308 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z6342 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7216,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4865 u42 42) u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z5640 u56 56) u120 120),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R Z2342 u110 110),(R Z6698 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3451,(R Z7505 u99 99),Z3451,Z3451⟩⟩,⟨⟨Z564,Z5010,Z564,Z564⟩,⟨(R u1 Z1663 1),(R Z5752 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z6829 u28 28),Z2605,Z2605⟩,⟨Z3651,(R Z7660 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1838,Z1838⟩,⟨(R (R Z2821 u117 117) u120 120),Z6966,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3873,(R Z7802 u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4663 u56 56) u120 120),Z141,Z141⟩,⟨Z1129,Z5535,Z1129,Z1129⟩,⟨Z2071,(R Z6410 u28 28),Z2071,Z2071⟩,⟨(R u126 Z3206 126),(R Z7268 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u77 Z1485 77),(R (R (R Z5669 u42 42) u56 56) u120 120),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u107 Z2428 107),(R Z6741 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3503,Z7537,Z3503,Z3503⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5041 u127 127),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R Z1738 u42 42),(R (R Z5778 u42 42) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2657,Z6851,Z2657,Z2657⟩,⟨Z3729,(R Z7713 u99 99),Z3729,Z3729⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,(R Z5990 u28 28),Z1897,Z1897⟩,⟨(R u57 Z2938 57),(R Z7000 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4002,(R Z7845 u108 108),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4162 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z5261,Z980,Z980⟩,⟨Z1951,Z6098,Z1951,Z1951⟩,⟨(R u121 Z2963 121),Z7083,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,Z4772,Z268,Z268⟩,⟨(R u71 Z1175 71),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6530,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3341,(R (R Z7437 u80 80) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z462 u42 42),Z4971,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u27 Z1571 27),(R Z5707 u127 127),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z6783 u28 28) u80 80),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3568,(R Z7591 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5072 u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R (R Z5829 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2694,Z6887,Z2694,Z2694⟩,⟨Z3782,(R (R Z7749 u28 28) u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4459 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5288 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1986 7),(R Z6194 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7153 u99 99),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4837 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5614 u42 42) u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2264 u42 42) u43 43),Z6626,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3386,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u107 Z526 107),Z4991,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1637,(R (R Z5735 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2576,Z6806,Z2576,Z2576⟩,⟨Z3616,(R Z7623 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z783,(R Z5140 u84 84),Z783,Z783⟩,⟨Z1825,(R Z5848 u117 117),Z1825,Z1825⟩,⟨Z2744,(R (R Z6936 u28 28) u80 80),Z2744,Z2744⟩,⟨Z3835,Z7771,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4579 u42 42) u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1109,(R Z5312 u127 127),Z1109,Z1109⟩,⟨Z2035,Z6358,Z2035,Z2035⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7231 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,Z4881,Z334,Z334⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5646 u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2362 62),Z6718,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3458,Z7513,Z3458,Z3458⟩⟩,⟨⟨Z586,(R (R Z5017 u42 42) u117 117),Z586,Z586⟩,⟨(R u65 Z1692 65),(R (R (R Z5765 u42 42) u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6835 u108 108),Z2611,Z2611⟩,⟨Z3670,Z7687,Z3670,Z3670⟩⟩,⟨⟨Z864,(R Z5173 u84 84),Z864,Z864⟩,⟨Z1860,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1860,Z1860⟩,⟨Z2840,(R Z6975 u99 99),Z2840,Z2840⟩,⟨Z3877,(R Z7813 u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4682 u56 56) u120 120),Z163,Z163⟩,⟨(R u7 Z1139 7),(R Z5545 u42 42),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),Z6426,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3232 u64 64),(R Z7283 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4913 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1530 126),Z5685,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2438 107),Z6746,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3515,(R Z7557 u108 108),Z3515,Z3515⟩⟩,⟨⟨Z652,(R (R Z5048 u56 56) u120 120),Z652,Z652⟩,⟨Z1743,(R (R Z5782 u42 42) u127 127),Z1743,Z1743⟩,⟨(R Z2663 u99 99),Z6857,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3739,(R Z7723 u108 108),Z3739,Z3739⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5231 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1919 u69 69),Z6006,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2943 57),(R Z7012 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4186 u84 84) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5266,Z989,Z989⟩,⟨Z1957,(R Z6130 u28 28),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7091 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z284,Z4778,Z284,Z284⟩,⟨Z1196,(R Z5586 u127 127),Z1196,Z1196⟩,⟨(R u107 Z2234 107),(R (R Z6542 u28 28) u99 99),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3355,(R (R Z7444 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z479,(R (R Z4976 u56 56) u120 120),Z479,Z479⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5713 u42 42) u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6791 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7595 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5115 u84 84),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z1787 u43 43),(R (R Z5835 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2713 u120 120),(R Z6891 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3801,(R (R Z7753 u28 28) u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4502 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5294 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6226,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3102,Z7165,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z317 7),Z4843,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5626,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2296,(R Z6646 u99 99),Z2296,Z2296⟩,⟨Z3415,Z7490,Z3415,Z3415⟩⟩,⟨⟨Z548,(R (R Z4999 u56 56) u120 120),Z548,Z548⟩,⟨Z1650,(R (R Z5740 u56 56) u120 120),Z1650,Z1650⟩,⟨(R Z2585 u58 58),Z6810,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3633,Z7632,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5149 u42 42) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R Z5852 u127 127),Z1829,Z1829⟩,⟨(R u62 Z2780 62),(R Z6949 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3859,(R Z7780 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z88,Z4626,Z88,Z88⟩,⟨Z1119,Z5515,Z1119,Z1119⟩,⟨(R Z2053 u56 56),(R Z6374 u99 99),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3191 62),(R Z7244 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4890 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1447,Z1447⟩,⟨Z2401,(R Z6724 u99 99),Z2401,Z2401⟩,⟨Z3472,Z7521,Z3472,Z3472⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5029,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1704 65),(R (R Z5770 u42 42) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z6840 u28 28),Z2620,Z2620⟩,⟨Z3689,(R (R Z7693 u28 28) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z877,(R (R Z5179 u84 84) u117 117),Z877,Z877⟩,⟨(R Z1867 u99 99),Z5954,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2850 u56 56),(R Z6985 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3881,(R Z7825 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4699 u56 56) u120 120),Z182,Z182⟩,⟨(R u7 Z1146 7),Z5559,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨(R u126 Z3303 126),(R Z7398 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1542 126),(R Z5692 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2458,Z6752,Z2458,Z2458⟩,⟨Z3524,Z7566,Z3524,Z3524⟩⟩,⟨⟨(R (R Z676 u13 13) u30 30),(R (R Z5054 u56 56) u120 120),(R (R Z676 u13 13) u30 30),(R (R Z676 u13 13) u30 30)⟩,⟨Z1750,(R (R (R Z5786 u42 42) u56 56) u120 120),Z1750,Z1750⟩,⟨Z2668,(R Z6864 u99 99),Z2668,Z2668⟩,⟨Z3754,(R Z7733 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z940,Z5241,Z940,Z940⟩,⟨(R (R Z1923 u69 69) u117 117),Z6022,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),(R Z7031 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4038 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4083 u42 42),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z5250,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1934,Z6046,Z1934,Z1934⟩,⟨(R u121 Z2956 121),Z7040,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4714 u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5569 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z6494 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,(R Z7412 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4932,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1557,(R Z5698 u117 117),Z1557,Z1557⟩,⟨Z2472,Z6759,Z2472,Z2472⟩,⟨Z3547,Z7582,Z3547,Z3547⟩⟩,⟨⟨Z695,(R Z5065 u84 84),Z695,Z695⟩,⟨Z1755,(R (R Z5820 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2676,Z6876,Z2676,Z2676⟩,⟨Z3762,(R Z7739 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4391,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z5272 u42 42),Z1044,Z1044⟩,⟨(R Z1971 u110 110),Z6162,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3029 57),(R Z7118 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z292,Z4814,Z292,Z292⟩,⟨(R Z1207 u56 56),Z5602,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z6566 u28 28),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3375,(R (R Z7451 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z489 u90 90),(R Z4981 u42 42),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1606,Z5726,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6798,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7608 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z770,(R (R (R Z5124 u56 56) u84 84) u120 120),Z770,Z770⟩,⟨Z1818,(R (R Z5840 u56 56) u120 120),Z1818,Z1818⟩,⟨(R (R Z2718 u84 84) u120 120),Z6896,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3809,(R Z7760 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4542 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1097 u30 30),(R Z5302 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2012 71),(R (R Z6322 u80 80) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3120 u108 108),(R (R Z7195 u80 80) u99 99),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z327 71),Z4853,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u27 Z1358 27),(R Z5637 u127 127),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u77 Z2334 77),Z6682,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3427,Z7500,Z3427,Z3427⟩⟩,⟨⟨Z557,Z5006,Z557,Z557⟩,⟨(R Z1657 u80 80),(R (R Z5749 u117 117) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2598,Z6817,Z2598,Z2598⟩,⟨Z3645,(R Z7643 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5155 u42 42) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R (R Z5860 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u126 Z2815 126),Z6960,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3864,(R Z7798 u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4639 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,Z5525,Z1126,Z1126⟩,⟨Z2061,Z6394,Z2061,Z2061⟩,⟨(R u126 Z3201 126),(R Z7261 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4899 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1475,(R Z5662 u127 127),Z1475,Z1475⟩,⟨Z2417,Z6735,Z2417,Z2417⟩,⟨Z3498,(R (R Z7527 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u77 Z635 77),Z5037,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R Z1734 u42 42),(R (R Z5775 u42 42) u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2643,(R Z6847 u28 28),Z2643,Z2643⟩,⟨Z3706,(R Z7705 u99 99),Z3706,Z3706⟩⟩,⟨⟨Z897,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z897,Z897⟩,⟨Z1885,Z5974,Z1885,Z1885⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6996 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z3978 u84 84),Z7842,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4122 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z974,(R Z5257 u127 127),Z974,Z974⟩,⟨Z1947,Z6078,Z1947,Z1947⟩,⟨(R u121 Z2960 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5575,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6514,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3328,(R (R Z7419 u80 80) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z440,Z4967,Z440,Z440⟩,⟨Z1563,(R (R Z5704 u117 117) u127 127),Z1563,Z1563⟩,⟨(R Z2479 u64 64),(R Z6779 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3563,(R Z7588 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5069 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1759,(R (R Z5825 u56 56) u120 120),Z1759,Z1759⟩,⟨Z2686,Z6883,Z2686,Z2686⟩,⟨Z3776,(R (R Z7744 u28 28) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,(R (R Z5276 u42 42) u127 127),Z1054,Z1054⟩,⟨Z1977,Z6178,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7145 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4823 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5610 u42 42),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2261,(R Z6602 u99 99),Z2261,Z2261⟩,⟨Z3382,(R Z7463 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z493,(R (R Z4988 u56 56) u120 120),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5731 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6802 u108 108),Z2560,Z2560⟩,⟨Z3613,(R Z7616 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z779,(R (R Z5134 u84 84) u117 117),Z779,Z779⟩,⟨Z1822,(R (R Z5844 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2735,Z6900,Z2735,Z2735⟩,⟨Z3825,(R (R Z7765 u28 28) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4570 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,(R (R Z5309 u117 117) u127 127),Z1106,Z1106⟩,⟨(R u71 Z2023 71),Z6350,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4866 u42 42),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z5641,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u62 Z2351 62),Z6710,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R Z7508 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z574,(R Z5011 u127 127),Z574,Z574⟩,⟨(R u1 Z1666 1),(R Z5761 u42 42),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2607,Z6831,Z2607,Z2607⟩,⟨Z3653,(R Z7663 u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z854 65),(R Z5170 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1839,(R (R Z5866 u56 56) u120 120),Z1839,Z1839⟩,⟨Z2825,(R Z6967 u108 108),Z2825,Z2825⟩,⟨Z3874,(R Z7804 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z155,Z4666,Z155,Z155⟩,⟨(R u7 Z1132 7),(R (R Z5539 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R Z6412 u28 28),Z2074,Z2074⟩,⟨(R u126 Z3208 126),(R Z7273 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4904 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u77 Z1487 77),(R Z5670 u42 42),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2429,Z6743,Z2429,Z2429⟩,⟨Z3505,(R Z7539 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z5043 u117 117),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1739,(R (R Z5779 u42 42) u117 117),Z1739,Z1739⟩,⟨(R Z2660 u99 99),(R Z6852 u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3732,(R (R Z7714 u99 99) u108 108),Z3732,Z3732⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1898,Z5994,Z1898,Z1898⟩,⟨(R u57 Z2939 57),Z7004,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4006,(R Z7849 u108 108),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z5262,Z982,Z982⟩,⟨Z1953,Z6114,Z1953,Z1953⟩,⟨(R u121 Z2964 121),Z7084,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z269,(R Z4774 u42 42),Z269,Z269⟩,⟨Z1182,(R Z5582 u117 117),Z1182,Z1182⟩,⟨(R Z2187 u110 110),(R Z6534 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3351,(R Z7439 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z470,Z4972,Z470,Z470⟩,⟨Z1581,(R Z5709 u42 42),Z1581,Z1581⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6785 u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3569,(R Z7592 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),(R Z5102 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1763,Z1763⟩,⟨Z2695,Z6888,Z2695,Z2695⟩,⟨Z3783,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4467 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5289 u56 56) u120 120),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1987 7),Z6198,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7154 u99 99) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4838,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5615 u42 42),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2267 u43 43),(R Z6630 u99 99),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3388,(R (R Z7479 u80 80) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z540 u91 91),Z4994,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1639,Z5736,Z1639,Z1639⟩,⟨(R Z2581 u58 58),Z6807,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3619,Z7625,Z3619,Z3619⟩⟩,⟨⟨Z784,(R (R (R Z5145 u56 56) u84 84) u120 120),Z784,Z784⟩,⟨Z1826,(R (R Z5849 u117 117) u127 127),Z1826,Z1826⟩,⟨Z2745,(R (R Z6939 u80 80) u99 99),Z2745,Z2745⟩,⟨Z3841,(R Z7772 u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4582 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,Z5509,Z1110,Z1110⟩,⟨Z2041,(R Z6362 u28 28),Z2041,Z2041⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7234 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4883,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u62 Z2364 62),Z6719,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,(R Z7515 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R (R Z5018 u42 42) u56 56) u120 120),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1694 65),(R (R Z5767 u42 42) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2612,Z6837,Z2612,Z2612⟩,⟨Z3672,(R Z7688 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z5174 u84 84) u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1863,(R (R Z5871 u117 117) u127 127),Z1863,Z1863⟩,⟨Z2842,(R Z6978 u108 108),Z2842,Z2842⟩,⟨Z3878,(R Z7821 u99 99),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4683 u56 56) u120 120),Z164,Z164⟩,⟨(R u7 Z1141 7),(R (R (R Z5548 u42 42) u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),Z6430,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3233 u64 64),Z7286,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4914 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1535 126),Z5687,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2451 u127 127),(R Z6749 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3517,(R Z7561 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z663,(R (R (R Z5051 u56 56) u117 117) u120 120),Z663,Z663⟩,⟨Z1744,(R (R (R (R Z5783 u42 42) u56 56) u117 117) u120 120),Z1744,Z1744⟩,⟨(R Z2664 u99 99),Z6858,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3747,(R Z7727 u108 108),Z3747,Z3747⟩⟩,⟨⟨Z917,(R (R Z5232 u56 56) u120 120),Z917,Z917⟩,⟨(R (R Z1920 u69 69) u117 117),Z6010,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z7017 u99 99),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4226,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z992 u28 28),(R Z5267 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1962,(R Z6132 u28 28),Z1962,Z1962⟩,⟨Z3018,(R Z7097 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z287,Z4779,Z287,Z287⟩,⟨Z1199,(R Z5588 u42 42),Z1199,Z1199⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6550 u28 28),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3357,(R (R Z7445 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z481,Z4977,Z481,Z481⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5714 u42 42) u56 56) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),Z6793,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7596 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5117 u42 42) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1788,Z1788⟩,⟨(R (R Z2714 u84 84) u120 120),Z6892,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,(R Z7754 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R (R Z5295 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z6294 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3104,(R Z7167 u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z319 71),(R Z4845 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5629 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2297,(R Z6658 u108 108),Z2297,Z2297⟩,⟨Z3417,(R Z7491 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z550,(R Z5001 u127 127),Z550,Z550⟩,⟨(R Z1653 u80 80),Z5741,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2586 u58 58),(R Z6811 u99 99),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3635,Z7634,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5150 u42 42) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R (R Z5854 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z6950,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3860,(R Z7787 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4627,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5516,Z1121,Z1121⟩,⟨(R Z2054 u56 56),Z6378,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7248 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4891 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z5652 u127 127),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2404,(R Z6727 u108 108),Z2404,Z2404⟩,⟨Z3473,(R Z7522 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5030,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1706 u99 99),(R (R (R Z5771 u42 42) u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2623,(R (R Z6841 u28 28) u99 99),Z2623,Z2623⟩,⟨Z3690,(R Z7695 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5958,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2851,(R Z6988 u108 108),Z2851,Z2851⟩,⟨Z3882,(R Z7826 u99 99),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z185,Z4702,Z185,Z185⟩,⟨(R u7 Z1148 7),(R (R Z5563 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z6450,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3306 126),(R Z7400 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4919 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),Z5693,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z6753,Z2459,Z2459⟩,⟨Z3525,(R Z7568 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R Z5056 u127 127),(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨Z1751,(R (R (R (R Z5787 u42 42) u56 56) u120 120) u127 127),Z1751,Z1751⟩,⟨Z2669,(R (R Z6865 u99 99) u108 108),Z2669,Z2669⟩,⟨Z3756,(R (R Z7734 u28 28) u99 99),Z3756,Z3756⟩⟩,⟨⟨Z956,(R Z5243 u117 117),Z956,Z956⟩,⟨Z1924,Z6026,Z1924,Z1924⟩,⟨(R u121 Z2952 121),(R Z7032 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4110 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u91 91),Z5251,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4722 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1165 71),Z5570,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6502,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R (R Z7413 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R Z4933 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1558 27),(R (R Z5699 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2475 u64 64),(R Z6760 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3548,(R Z7584 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5066 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1756,Z5821,Z1756,Z1756⟩,⟨Z2680,Z6877,Z2680,Z2680⟩,⟨Z3763,(R Z7740 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4411 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R (R Z5273 u42 42) u117 117),Z1046,Z1046⟩,⟨(R Z1974 u110 110),Z6164,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7123,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z293,Z4815,Z293,Z293⟩,⟨Z1210,(R (R Z5605 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6574 u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3376,(R (R Z7452 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R Z490 u90 90),Z4983,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1614,(R Z5728 u117 117),Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z6799 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R Z7612 u99 99),Z3593,Z3593⟩⟩,⟨⟨Z771,(R (R Z5126 u84 84) u127 127),Z771,Z771⟩,⟨Z1819,Z5841,Z1819,Z1819⟩,⟨Z2722,(R Z6897 u108 108),Z2722,Z2722⟩,⟨Z3821,(R Z7761 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4543 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),(R (R Z5304 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2013 71),(R Z6326 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3121 u108 108),(R (R Z7198 u80 80) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4860 u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z5638,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R u77 Z2336 77),(R Z6690 u108 108),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3428,(R Z7502 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z559,(R Z5008 u117 117),Z559,Z559⟩,⟨(R Z1658 u80 80),(R (R Z5750 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2599,Z6818,Z2599,Z2599⟩,⟨Z3647,(R Z7647 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5156 u42 42) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1836,Z1836⟩,⟨(R u126 Z2816 126),(R Z6961 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3866,(R (R Z7799 u99 99) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4647 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R (R Z5529 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2067,Z6395,Z2067,Z2067⟩,⟨(R u126 Z3203 126),(R Z7265 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4900 u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u77 Z1476 77),(R Z5665 u42 42),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2423 u43 43),(R Z6738 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R Z7529 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u77 Z644 77),(R Z5038 u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1735,(R (R (R Z5776 u42 42) u56 56) u120 120),Z1735,Z1735⟩,⟨Z2646,Z6848,Z2646,Z2646⟩,⟨Z3725,Z7707,Z3725,Z3725⟩⟩,⟨⟨Z909,(R (R Z5188 u84 84) u117 117),Z909,Z909⟩,⟨Z1893,Z5978,Z1893,Z1893⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6997 u28 28) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3982,(R Z7843 u108 108),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4146 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z976,(R Z5258 u42 42),Z976,Z976⟩,⟨Z1949,(R Z6086 u108 108),Z1949,Z1949⟩,⟨(R u121 Z2961 121),(R Z7077 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R (R Z4748 u56 56) u120 120),Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z5576 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R Z6518 u108 108),Z2171,Z2171⟩,⟨Z3333,(R Z7421 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u26 Z446 26),Z4968,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u27 Z1566 27),(R (R Z5705 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2488,(R Z6780 u80 80),Z2488,Z2488⟩,⟨Z3564,(R Z7589 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1760,Z5826,Z1760,Z1760⟩,⟨(R Z2689 u56 56),Z6884,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3778,(R Z7746 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4441,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1060,Z5285,Z1060,Z1060⟩,⟨(R u7 Z1981 7),Z6182,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7147,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4825 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5612 u42 42),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2262,(R Z6614 u108 108),Z2262,Z2262⟩,⟨Z3384,(R (R Z7464 u80 80) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z515 u43 43),Z4989,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1633,Z5732,Z1633,Z1633⟩,⟨Z2564,Z6804,Z2564,Z2564⟩,⟨Z3614,Z7621,Z3614,Z3614⟩⟩,⟨⟨Z780,(R (R (R Z5135 u56 56) u84 84) u120 120),Z780,Z780⟩,⟨Z1823,(R Z5846 u127 127),Z1823,Z1823⟩,⟨Z2740,Z6912,Z2740,Z2740⟩,⟨Z3830,(R Z7768 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4577 u42 42) u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R (R Z5310 u56 56) u120 120),Z1107,Z1107⟩,⟨(R Z2024 u99 99),Z6351,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7222,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4867 u42 42) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1439,(R Z5642 u127 127),Z1439,Z1439⟩,⟨(R u62 Z2356 62),Z6713,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3455,Z7510,Z3455,Z3455⟩⟩,⟨⟨Z575,(R Z5014 u42 42),Z575,Z575⟩,⟨(R u1 Z1668 1),(R Z5762 u42 42),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2608,(R Z6832 u99 99),Z2608,Z2608⟩,⟨Z3661,(R (R Z7669 u99 99) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5171 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1856,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1856,Z1856⟩,⟨Z2836,Z6969,Z2836,Z2836⟩,⟨Z3875,(R Z7808 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z161,(R Z4671 u127 127),Z161,Z161⟩,⟨(R u7 Z1135 7),(R Z5541 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),Z6418,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7274 u99 99) u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4910 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u77 Z1490 77),(R (R Z5671 u42 42) u127 127),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u107 Z2432 107),(R Z6744 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3506,(R (R Z7548 u99 99) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z5044 u56 56) u120 120),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1740,(R (R (R Z5780 u42 42) u56 56) u120 120),Z1740,Z1740⟩,⟨Z2661,Z6854,Z2661,Z2661⟩,⟨Z3733,(R Z7715 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5222,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,Z5998,Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R Z7009 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4010 u42 42),(R Z7851 u108 108),(R Z4010 u42 42),(R Z4010 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z983,(R Z5264 u117 117),Z983,Z983⟩,⟨Z1954,Z6118,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7085 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z270,Z4776,Z270,Z270⟩,⟨Z1187,(R (R Z5583 u117 117) u127 127),Z1187,Z1187⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6536 u28 28),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3352,(R (R Z7440 u80 80) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z473,Z4973,Z473,Z473⟩,⟨Z1582,(R Z5710 u42 42),Z1582,Z1582⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R Z6786 u80 80) u99 99),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3570,(R (R Z7593 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1764,(R Z5833 u117 117),Z1764,Z1764⟩,⟨Z2700,Z6889,Z2700,Z2700⟩,⟨Z3789,(R (R Z7751 u28 28) u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4474 u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5291 u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1990 7),(R Z6218 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7155 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4841,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),(R (R Z5616 u42 42) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u42 42),(R (R Z6638 u99 99) u108 108),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3390,(R (R Z7483 u80 80) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z546,Z4995,Z546,Z546⟩,⟨Z1641,(R Z5737 u127 127),Z1641,Z1641⟩,⟨(R Z2582 u58 58),(R Z6808 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3620,(R Z7627 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z811,(R Z5146 u84 84),Z811,Z811⟩,⟨Z1827,(R (R Z5850 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2772,(R Z6941 u80 80),Z2772,Z2772⟩,⟨Z3854,(R Z7777 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4586 u42 42) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5510,Z1114,Z1114⟩,⟨Z2048,Z6366,Z2048,Z2048⟩,⟨(R u62 Z3181 62),(R Z7241 u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4885 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5649 u117 117) u127 127),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2368 62),Z6720,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3470,(R Z7518 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5019 u42 42),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1695 65),(R Z5768 u42 42),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6838,Z2613,Z2613⟩,⟨Z3675,(R (R Z7690 u28 28) u99 99),Z3675,Z3675⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2843,Z6980,Z2843,Z2843⟩,⟨Z3879,(R Z7822 u99 99),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z165,Z4686,Z165,Z165⟩,⟨(R u7 Z1143 7),(R Z5549 u42 42),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),(R Z6434 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3234 u64 64),(R Z7287 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z387,(R Z4915 u84 84),Z387,Z387⟩,⟨(R u126 Z1536 126),(R Z5689 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z6750,Z2454,Z2454⟩,⟨Z3519,(R Z7562 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z665,(R Z5052 u117 117),Z665,Z665⟩,⟨Z1746,(R (R Z5784 u42 42) u117 117),Z1746,Z1746⟩,⟨(R Z2665 u99 99),(R Z6859 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3750,(R Z7728 u108 108),Z3750,Z3750⟩⟩,⟨⟨(R u27 Z926 27),(R Z5234 u127 127),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6014 u108 108),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2949 121),(R (R Z7018 u99 99) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4242 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z994 u28 28),(R Z5269 u42 42),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1963,Z6138,Z1963,Z1963⟩,⟨(R u57 Z3019 57),Z7102,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z288,(R Z4780 u117 117),Z288,Z288⟩,⟨Z1203,(R (R Z5595 u56 56) u120 120),Z1203,Z1203⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z6552 u28 28),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3359,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z484,(R Z4978 u127 127),Z484,Z484⟩,⟨(R Z1603 u127 127),(R Z5715 u42 42),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2518 57),Z6794,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3577,(R Z7601 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z749 71),(R Z5120 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1789 u43 43),(R Z5837 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6893,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3805,(R (R Z7755 u28 28) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4523,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z6306 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3106,(R Z7168 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4846 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5632,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2318 u13 13),Z6666,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3422,(R Z7494 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z5002 u42 42),Z551,Z551⟩,⟨Z1654,(R (R Z5744 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2589,Z6813,Z2589,Z2589⟩,⟨Z3641,(R Z7636 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5151 u42 42) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1832,Z1832⟩,⟨(R u62 Z2789 62),(R Z6952 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3861,(R Z7792 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4634 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R (R Z5518 u56 56) u120 120),Z1123,Z1123⟩,⟨(R Z2055 u56 56),Z6382,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3195 126),(R Z7252 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4892,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1470 u13 13) u25 25) u30 30),Z5655,(R (R (R Z1470 u13 13) u25 25) u30 30),(R (R (R Z1470 u13 13) u25 25) u30 30)⟩,⟨Z2409,Z6729,Z2409,Z2409⟩,⟨Z3475,(R Z7523 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u77 Z628 77),(R (R Z5033 u56 56) u120 120),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1712,(R Z5772 u42 42),Z1712,Z1712⟩,⟨Z2632,(R Z6843 u28 28),Z2632,Z2632⟩,⟨Z3691,(R Z7696 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u26 Z882 26),(R Z5181 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5964,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6990,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3883,(R (R Z7828 u99 99) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4706 u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5565 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2105 u42 42) u43 43),Z6462,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7404 u80 80) u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4925,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1547 u90 90),(R Z5694 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2461,(R Z6754 u28 28),Z2461,Z2461⟩,⟨Z3531,(R Z7578 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z678 u30 30),(R Z5060 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1752,(R (R Z5788 u42 42) u127 127),Z1752,Z1752⟩,⟨Z2670,(R Z6867 u99 99),Z2670,Z2670⟩,⟨Z3757,(R Z7735 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5244 u56 56) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1925,Z6030,Z1925,Z1925⟩,⟨(R u121 Z2953 121),(R Z7033 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4046 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32438 ok32438)
