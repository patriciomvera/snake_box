import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s30210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138746) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 16643981352) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085556937) (lf 1103475376321282056) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956185273) (lf 8781623031379431981064) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1155085) (lf 94566456066072) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 112158642372666) (lf 16040452267) (lf 16040452267)) (node (lf 136354006204616) (lf 1130517865746268182) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195157) (lf 1044916484390289428) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 16643981336) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705567) (lf 123158724870216) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 134701986119728) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 936839987327434790) (lf 3260741) (lf 3260741))) (node (node (lf 1302679) (lf 126454307012636) (lf 1302679) (lf 1302679)) (node (lf 15638143177) (lf 125351037190230) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 7010429355525432049672) (lf 7315693645) (lf 7315693645)) (lf 3506553))) (node (node (node (lf 1597579) (lf 6040502279) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 7822338316140471222316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 1103509461182251016) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 8559955859918876213260) (lf 2105595) (lf 2105595))) (node (node (lf 253969) (lf 954873077803057176) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 7114276922) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869853) (lf 1130534358689366042) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 936831191234412566) (lf 3490077) (lf 3490077))) (node (node (lf 116558232961156) (lf 900805692213379100) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197744825) (lf 1008918473160179788) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208400242012188368994) (lf 118759604838488) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3424599) (lf 1044936280431722544) (lf 3424599) (lf 3424599))) (node (node (lf 123155906789520) (lf 116553870164008) (lf 123155906789520) (lf 123155906789520)) (node (lf 99740291233317385855918090) (lf 8456585302) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 6125057697579801018376) (lf 131407076245678) (lf 131407076245678)) (lf 1138695))) (node (node (node (lf 10000343173) (lf 9329164378) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 94565114265644) (lf 95119232770189) (lf 95119232770189)) (node (lf 65427317907479) (lf 1130507969470382092) (lf 65427317907479) (lf 65427317907479)) (node (lf 14093884496544902398014) (lf 828759097855049740) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695903) (lf 116554004594712) (lf 1695903) (lf 1695903)) (node (lf 12416606375) (lf 112163071557696) (lf 12416606375) (lf 12416606375)) (node (lf 105785658228184424664121374) (lf 1103475378334548006) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391789) (lf 6494019616045590200356) (lf 3391789) (lf 3391789))) (node (node (lf 50029725442067) (lf 900805693421453340) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 125358016593996) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 138003608223812) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 127555697705028) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 1008918473160097832) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 16643981402) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 6494019600652427411464) (lf 2007267) (lf 2007267)) (lf 85771235573788))) (node (node (node (lf 79791760605864921497911300) (lf 1008892084880637976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 954868679756480570) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865737) (lf 1130507970007253012) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 6494001592850987663380) (lf 3227913) (lf 3227913))) (node (node (lf 14026940553) (lf 125351037190168) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 7822338331533634011208) (lf 16644571321) (lf 16644571321)) (node (lf 15101321425) (lf 1103512761730449446) (lf 15101321425) (lf 15101321425)) (node (lf 3473723) (lf 8191327236412815376420) (lf 3473723) (lf 3473723))) (node (node (lf 10537361557) (lf 9150539909450900865052) (lf 10537361557) (lf 10537361557)) (node (lf 15436677314) (lf 116556688965716) (lf 15436677314) (lf 15436677314)) (node (lf 136355080093896) (lf 1103509466953613406) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539307) (lf 999913472794427460) (lf 3539307) (lf 3539307))) (node (node (lf 94569074278532) (lf 8456421416) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 136354877866086) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 1071957875511640072) (lf 2007253) (lf 2007253)) (lf 94563771711499)))) (node (node (node (node (lf 155659) (lf 12886040640) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 918828887084318764) (lf 26940786647049) (lf 26940786647049)) (node (lf 1008921229322190992) (lf 134702523547656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360888) (lf 5682263784414951669772) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81000834017446539126980612) (lf 123151745237016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 116555346772026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133398212635) (lf 1130493676758532122) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 6272631657866327261206) (lf 3293463) (lf 3293463))) (node (node (lf 1677893651) (lf 954848888546983964) (lf 1677893651) (lf 1677893651)) (node (lf 12953575599) (lf 13422641224) (lf 12953575599) (lf 12953575599)) (node (lf 13134550210374361710628) (lf 1130517867491098672) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293515) (lf 828759099868315690) (lf 3293515) (lf 3293515))) (node (node (lf 12819095707) (lf 10470015004) (lf 12819095707) (lf 12819095707)) (node (lf 119311039013001) (lf 8456454230) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676909) (lf 8781316786604770230280) (lf 15906676909) (lf 15906676909)) (lf 3375485))) (node (node (node (lf 873787397950750852) (lf 704523) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 95668988559498) (lf 918828890439909420) (lf 95668988559498) (lf 95668988559498)) (node (lf 48933972254741) (lf 1103463281961631756) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 6493929530858903093260) (lf 2105581) (lf 2105581))) (node (node (lf 385055) (lf 13422362648) (lf 385055) (lf 385055)) (node (lf 105564995960976) (lf 15301640250) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241820749) (lf 1103478676735262756) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 828753601236353050) (lf 3211559) (lf 3211559))) (node (node (lf 47830836387863) (lf 85767947239452) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559217) (lf 1008918473160212556) (lf 12953559217) (lf 12953559217)) (node (lf 131407277777063) (lf 138004280049768) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 7969930285327948841008) (lf 3359067) (lf 3359067))) (node (node (lf 123158188490896) (lf 136347495383080) (lf 123158188490896) (lf 123158188490896)) (node (lf 113263389532298) (lf 1026943867054456922) (lf 113263389532298) (lf 113263389532298)) (node (lf 1007735) (lf 7010501413119470108680) (lf 1007735) (lf 1007735)) (lf 112159514787864))) (node (node (node (lf 11074183301) (lf 15301959780) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 9150593961442522431532) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106603593) (lf 1103509461450686476) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248821441) (lf 101164465553420) (lf 17248821441) (lf 17248821441))) (node (node (lf 1140957193) (lf 116555346771992) (lf 1140957193) (lf 1140957193)) (node (lf 12416508055) (lf 954868682575216704) (lf 12416508055) (lf 12416508055)) (node (lf 15034212510) (lf 134702523793446) (lf 15034212510) (lf 15034212510)) (node (lf 3211569) (lf 792723698934480932) (lf 3211569) (lf 3211569))) (node (node (lf 85232590831888008332066826) (lf 918820091930968092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1117004865827848268) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 1130522267282505802) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 1071967774337515594) (lf 3457381) (lf 3457381))) (node (node (lf 8338730055520019054755) (lf 1117004865827602472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129756131049612) (lf 9150612004428334268512) (lf 129756131049612) (lf 129756131049612)) (node (lf 2023651) (lf 828759097586614280) (lf 2023651) (lf 2023651)) (lf 85770362912779))) (node (node (node (lf 109960827576452) (lf 94560953106456) (lf 109960827576452) (lf 109960827576452)) (node (lf 3154468903) (lf 12885426234) (lf 3154468903) (lf 3154468903)) (node (lf 53332287234073) (lf 1103509461987557396) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 7969759133148945661972) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 8456454168) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 954873077937373256) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564909264) (lf 138001058709546) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244351) (lf 828755801064947750) (lf 3244351) (lf 3244351))) (node (node (lf 12684861589) (lf 1116978477548617756) (lf 12684861589) (lf 12684861589)) (node (lf 48933703852101) (lf 8412724220483030745172) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564976683) (lf 5460866824533992112136) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342703) (lf 1044957166320730180) (lf 3342703) (lf 3342703))) (node (node (lf 125355869642884) (lf 8456454184) (lf 125355869642884) (lf 125355869642884)) (node (lf 1827023) (lf 1032298) (lf 1827023) (lf 1827023)) (node (lf 8523800679) (lf 972852292208853000) (lf 8523800679) (lf 8523800679)) (lf 11543085067)))) (node (node (node (node (lf 548899) (lf 1008918476045942860) (lf 548899) (lf 548899)) (node (lf 10920940892388331913224) (lf 11543199788) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 134699301765128) (lf 5839167571) (lf 5839167571)) (node (lf 2056315) (lf 6493920523659648335884) (lf 2056315) (lf 2056315))) (node (node (lf 112710479093893) (lf 900825483422728216) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055115281) (lf 6040502330) (lf 26941055115281) (lf 26941055115281)) (node (lf 104576584825608357357961290) (lf 138001058578458) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162395) (lf 828753600967917590) (lf 3162395) (lf 3162395))) (node (node (lf 5704458261) (lf 10469310492) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028272) (lf 954875276960628812) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041039229092) (lf 1103509463866605616) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 999900283755282474) (lf 3244369) (lf 3244369))) (node (node (lf 14966841503) (lf 94564040146984) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 123153758814294) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 6493929528659879837704) (lf 61030076833871) (lf 61030076833871)) (lf 3473789))) (node (node (node (lf 2483101701) (lf 125351037190155) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 116559775957036) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429617172) (lf 1130493675819008012) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1941693) (lf 7453223273088327909388) (lf 1941693) (lf 1941693))) (node (node (lf 1187979) (lf 112155958018072) (lf 1187979) (lf 1187979)) (node (lf 417811) (lf 8456585274) (lf 417811) (lf 417811)) (node (lf 53332690034775) (lf 138001058660388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 999900282681540634) (lf 3326247) (lf 3326247))) (node (node (lf 10671546515) (lf 10469457948) (lf 10671546515) (lf 10671546515)) (node (lf 9445602264933595545776) (lf 13690945612) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911075) (lf 1130517868430622782) (lf 16040911075) (lf 16040911075)) (node (lf 3539291) (lf 936853188446388286) (lf 3539291) (lf 3539291))) (node (node (lf 2886000675) (lf 12885426216) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140427) (lf 1117015860944044122) (lf 51132727140427) (lf 51132727140427)) (node (lf 1007699) (lf 8191093033839028895752) (lf 1007699) (lf 1007699)) (lf 9328869400))) (node (node (node (lf 319495) (lf 16643981323) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 126455380754476) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 1103473178103300116) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 8560199054298754662412) (lf 3227907) (lf 3227907))) (node (node (lf 5435957257) (lf 6040502296) (lf 5435957257) (lf 5435957257)) (node (lf 12819161239) (lf 12885639232) (lf 12819161239) (lf 12819161239)) (node (lf 1843297) (lf 1130514568285077542) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 8560081973902582349860) (lf 3391797) (lf 3391797))) (node (node (lf 86871888846986) (lf 112160655638556) (lf 86871888846986) (lf 86871888846986)) (node (lf 97926681079912863791333380) (lf 1117004866230616140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 1130525566220091472) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408231) (lf 999917876880851032) (lf 3408231) (lf 3408231))) (node (node (lf 3020234789) (lf 1026937269984591912) (lf 3020234789) (lf 3020234789)) (node (lf 6376005711) (lf 136354475212896) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 8560081958509419560968) (lf 2056403) (lf 2056403)) (lf 112159514787880))) (node (node (node (lf 106507) (lf 900814488306286616) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 954875276826345530) (lf 7449468967) (lf 7449468967)) (node (lf 103972048137830297449857048) (lf 1130493676490096662) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293453) (lf 909828289731313684) (lf 3293453) (lf 3293453))) (node (node (lf 3422773267) (lf 1117015860944044056) (lf 3422773267) (lf 3422773267)) (node (lf 12953559213) (lf 954873080621727816) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 1130517867088445482) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 855785095410728998) (lf 3375425) (lf 3375425))) (node (node (lf 1302559) (lf 1116978477548650524) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 1008922873220038740) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830516477995) (lf 630578719186059272) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424627) (lf 8781695125257353756746) (lf 3424627) (lf 3424627))) (node (node (lf 10847144907794660253702) (lf 15301640232) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53331750395977) (lf 1130484879457419272) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 7674755336560062316552) (lf 2040055) (lf 2040055)) (lf 109955995090955)))) (node (node (node (node (lf 1335429) (lf 1117004867103031372) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 105564659515436) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107586579) (lf 1130517864806744072) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 7453151215494289850380) (lf 1007675) (lf 1007675))) (node (node (lf 7526974222789667537028) (lf 1008911876090232856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 136347495612474) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825607806998102042) (lf 1130522264061280282) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293467) (lf 999900282413105174) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670533) (lf 7822194192156302082076) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691421873) (lf 954875278302806092) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 16443179076) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 101166881472560) (lf 3424597) (lf 3424597))) (node (node (lf 15100780689) (lf 94565113888808) (lf 15100780689) (lf 15100780689)) (node (lf 58829979639883) (lf 15435874390) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538449985582) (lf 693629113969360904) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 737291) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 1035922479141011500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 134154714497172) (lf 1103478675124649996) (lf 134154714497172) (lf 134154714497172)) (node (lf 69826975096895) (lf 7453232280287582666764) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1302667) (lf 112157300195352) (lf 1302667) (lf 1302667)) (node (lf 20669939732) (lf 900825484362317888) (lf 20669939732) (lf 20669939732)) (node (lf 69825364451415) (lf 1103500666968145956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 6494001601647080685604) (lf 3195179) (lf 3195179))) (node (node (lf 48929945346057) (lf 864776897476165660) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644392003) (lf 1008918473831350348) (lf 6644392003) (lf 6644392003)) (node (lf 16577781927) (lf 1130531062570352702) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 111063023042628) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 13422362664) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 15435874394) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987)) (lf 196619))) (node (node (node (lf 40134926016521) (lf 85765799510040) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486540) (lf 94566456573996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882073) (lf 792714906532446228) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 6125057704176870785044) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 704536) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675349635222) (lf 12885770304) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1585320401457348696) (lf 1130522264866586662) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522869) (lf 1044936279626416164) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 954848888949997596) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503843529) (lf 1035944469373567060) (lf 15503843529) (lf 15503843529)) (node (lf 136904835915977) (lf 1130525566756962392) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342697) (lf 7969930293024530235454) (lf 3342697) (lf 3342697))) (node (node (lf 6778298373) (lf 123151745466408) (lf 6778298373) (lf 6778298373)) (node (lf 7449862223) (lf 15301689444) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 936849886690279432) (lf 1728691) (lf 1728691)) (lf 1138728))) (node (node (node (lf 1155211) (lf 1008900880973791256) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1035940071326974010) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930377) (lf 134702523662358) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 7969849205141493235732) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 15435874328) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 109959619199048) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007363) (lf 1130531061228175402) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 972878685722574886) (lf 3522881) (lf 3522881))) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745161) (lf 14227947604) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 6124985639985762959368) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 15503581351) (lf 126452293746728) (lf 15503581351) (lf 15503581351)) (node (lf 12396644407632368042000) (lf 1103472077786349576) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716307161192) (lf 8191291192222633558024) (lf 206716307161192) (lf 206716307161192)) (lf 6040272907))))) (node (node (node (node (node (lf 155653) (lf 136348770959418) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 1032232) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724066449) (lf 1130496974085505032) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956054201) (lf 8560289124092278980616) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 42334217805837) (lf 116553870163992) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 116554004594746) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007624) (lf 1130525562327777302) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 1032216) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893935505438) (lf 9150593976835685220424) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 59930162274341) (lf 138000521003056) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162443) (lf 972868784883269670) (lf 3162443) (lf 3162443))) (node (node (lf 1564831) (lf 10469851164) (lf 1564831) (lf 1564831)) (node (lf 14564270217) (lf 7114276950) (lf 14564270217) (lf 14564270217)) (node (lf 7315693613) (lf 7969660047360073564168) (lf 7315693613) (lf 7315693613)) (lf 3539321))) (node (node (node (lf 1335443) (lf 6040502283) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 918828888023990316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132995624981) (lf 1130531058946473992) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056429) (lf 8781316788803793485836) (lf 2056429) (lf 2056429))) (node (node (lf 385041) (lf 109956934729752) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 737338) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321749) (lf 1103473179177041956) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 7674755344256643710998) (lf 3522845) (lf 3522845))) (node (node (lf 954848892909928580) (lf 918820090991296540) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575601) (lf 112157300277324) (lf 12953575601) (lf 12953575601)) (node (lf 15638257891) (lf 138003206307928) (lf 15638257891) (lf 15638257891)) (node (lf 3490135) (lf 1071957878195994672) (lf 3490135) (lf 3490135))) (node (node (lf 123158188507292) (lf 6040272936) (lf 123158188507292) (lf 123158188507292)) (node (lf 99740291233317385788735498) (lf 16643981398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 6272631650169745866760) (lf 16040706222) (lf 16040706222)) (lf 85763786211339))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 11543461932) (lf 130303739125925) (lf 130303739125925)) (node (lf 12618104422856315822162) (lf 1130514566540247052) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 14093884496544365527102) (lf 7453277316283856453644) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695919) (lf 116554273030168) (lf 1695919) (lf 1695919)) (node (lf 12416606359) (lf 918839885556187200) (lf 12416606359) (lf 12416606359)) (node (lf 105785658223678075989245982) (lf 1130496976098770982) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440941) (lf 7969759141945038684196) (lf 3440941) (lf 3440941))) (node (node (lf 50031738724379) (lf 109961632350236) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 1026932873683042380) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 134705744511044) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375461) (lf 936859785516154954) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 1026932871938015272) (lf 15235080355) (lf 15235080355)) (node (lf 129756332400842) (lf 1032282) (lf 129756332400842) (lf 129756332400842)) (node (lf 2007251) (lf 828755799051681800) (lf 2007251) (lf 2007251)) (lf 85767946993675))) (node (node (node (lf 79791760605869319544422404) (lf 85769020735512) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719399) (lf 105558888153146) (lf 3288719399) (lf 3288719399)) (node (lf 48933972287513) (lf 1130514567077117972) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 1450129) (lf 7114276888) (lf 1450129) (lf 1450129)) (node (lf 34638576115739) (lf 918844281186779208) (lf 34638576115739) (lf 34638576115739)) (node (lf 17248821471) (lf 1130534359494672422) (lf 17248821471) (lf 17248821471)) (node (lf 3506491) (lf 8781623046772594769956) (lf 3506491) (lf 3506491))) (node (node (lf 10537361549) (lf 954848891365916700) (lf 10537361549) (lf 10537361549)) (node (lf 15436726472) (lf 1008922871206723668) (lf 15436726472) (lf 15436726472)) (node (lf 136355080077512) (lf 1130534363252768862) (lf 136355080077512) (lf 136355080077512)) (node (lf 3244399) (lf 1071971067906097220) (lf 3244399) (lf 3244399))) (node (node (lf 125355869642914) (lf 123151745499176) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695947) (lf 15436071014) (lf 1695947) (lf 1695947)) (node (lf 8523817079) (lf 7969849198544423469064) (lf 8523817079) (lf 8523817079)) (lf 94564040146955)))) (node (node (node (node (lf 286731) (lf 112159514869836) (lf 286731) (lf 286731)) (node (lf 57727649128485) (lf 954857684640153644) (lf 57727649128485) (lf 57727649128485)) (node (lf 1008921229322158224) (lf 138001058430984) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445854497302812229816) (lf 6051198665889813790732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 95118293082253) (lf 7114014744) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 14227767354) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 1130494776270176282) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326231) (lf 6493992586751244533782) (lf 3326231) (lf 3326231))) (node (node (lf 1946361877) (lf 85767678656540) (lf 1946361877) (lf 1946361877)) (node (lf 12953575583) (lf 109959619362888) (lf 12953575583) (lf 12953575583)) (node (lf 13134568224772871192612) (lf 1103500667773452336) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342667) (lf 7969786166841337839658) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 94561892663336) (lf 14966579355) (lf 14966579355)) (node (lf 128107132035209) (lf 1035951066443415638) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906480301) (lf 6051207670890045292552) (lf 15906480301) (lf 15906480301)) (lf 3391869))) (node (node (node (lf 1089541) (lf 1138774) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 954857684774584364) (lf 1417261) (lf 1417261)) (node (lf 12544200349672429731908) (lf 1130484879725854732) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2105533) (lf 675616914483101708) (lf 2105533) (lf 2105533))) (node (node (lf 647199) (lf 1117002666804314136) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 125352782102586) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241820701) (lf 792723702625468452) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 7453250302382673575962) (lf 3227943) (lf 3227943))) (node (node (lf 10256524826167014998022) (lf 1008892084880883740) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526449) (lf 1026932871938129996) (lf 12953526449) (lf 12953526449)) (node (lf 16577798375) (lf 138004682702958) (lf 16577798375) (lf 16577798375)) (node (lf 3391835) (lf 8560262124484747264048) (lf 3391835) (lf 3391835))) (node (node (lf 1335331) (lf 8456192040) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 1035951066443415642) (lf 113263322349706) (lf 113263322349706)) (node (lf 974947) (lf 738665110243147784) (lf 974947) (lf 974947)) (lf 5771558923))) (node (node (node (lf 738671712145571973) (lf 15435874315) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 103915728511117) (lf 125355869110316) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426882133) (lf 1130534357749841932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 909828289194442764) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 14227767320) (lf 3288473613) (lf 3288473613)) (node (lf 16577405095) (lf 12885606464) (lf 16577405095) (lf 16577405095)) (node (lf 123160269275294) (lf 138001058676774) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244337) (lf 7674638258362913259556) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897477251082) (lf 8265060165114212745244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042054213) (lf 112158642618444) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 1130525565817438282) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506533) (lf 972891881070067792) (lf 3506533) (lf 3506533))) (node (node (lf 1351717) (lf 116554004594728) (lf 1351717) (lf 1351717)) (node (lf 129756332400780) (lf 126458870415456) (lf 129756332400780) (lf 129756332400780)) (node (lf 2023635) (lf 792708305771692040) (lf 2023635) (lf 2023635)) (lf 94560953106439))) (node (node (node (lf 109960827576452) (lf 327704) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243499) (lf 105561572507706) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769369) (lf 1130531059751780372) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 828759098391920660) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 1026943867054456856) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 8265096218100487585864) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859683) (lf 1130507971483648042) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 828759099599880230) (lf 3277119) (lf 3277119))) (node (node (lf 12684861581) (lf 85770363387932) (lf 12684861581) (lf 12684861581)) (node (lf 57729796874309) (lf 8486511196778003169364) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076801099) (lf 6051162634893771505672) (lf 61030076801099) (lf 61030076801099)) (node (lf 3482023) (lf 1071984262045827140) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 1026943867054456872) (lf 1368103) (lf 1368103)) (node (lf 1958095) (lf 16644030584) (lf 1958095) (lf 1958095)) (node (lf 8523800663) (lf 999873890375729160) (lf 8523800663) (lf 8523800663)) (lf 11543863340)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159515033676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 94566456180780) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 137997836648456) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 828743704692031500) (lf 1040507) (lf 1040507))) (node (node (lf 112711552835717) (lf 918839882200645656) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 123151745466426) (lf 35737416605713) (lf 35737416605713)) (node (lf 104576584825608357357961242) (lf 1130507970409906202) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195163) (lf 6494019608349008805910) (lf 3195163) (lf 3195163))) (node (node (lf 5704491029) (lf 1116978477548240924) (lf 5704491029) (lf 5704491029)) (node (lf 21475369022) (lf 954875277229064268) (lf 21475369022) (lf 21475369022)) (node (lf 1099005867797004452) (lf 1130531061630828592) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342673) (lf 1044936280029069354) (lf 3342673) (lf 3342673))) (node (node (lf 12953313437) (lf 1008900880973791272) (lf 12953313437) (lf 12953313437)) (node (lf 50033081294923) (lf 15301640278) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324303) (lf 7010438362724686807048) (lf 69826438324303) (lf 69826438324303)) (lf 3506557))) (node (node (node (lf 4630585349) (lf 7114276875) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 94564040491052) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 1103473177566429196) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058959936815292) (lf 7969732107153134878732) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1302673) (lf 112156226453528) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 16643981370) (lf 1466531) (lf 1466531)) (node (lf 69825498701915) (lf 1130507971080994852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408169) (lf 936833390257668122) (lf 3408169) (lf 3408169))) (node (node (lf 10604437650) (lf 85770363158556) (lf 10604437650) (lf 10604437650)) (node (lf 1597507) (lf 1117004865827717196) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 1130522266477199422) (lf 15504007335) (lf 15504007335)) (node (lf 3277151) (lf 972881985465417790) (lf 3277151) (lf 3277151))) (node (node (lf 3422904355) (lf 918844280247222312) (lf 3422904355) (lf 3422904355)) (node (lf 59928820162635) (lf 123153758814298) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007667) (lf 8560027915313891016712) (lf 1007667) (lf 1007667)) (lf 7113736199))) (node (node (node (lf 1122313) (lf 16644137080) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1035922480751755308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287348761) (lf 1130494775867523092) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 6124994653782087483412) (lf 3252619) (lf 3252619))) (node (node (lf 5436219409) (lf 123151745466392) (lf 5436219409) (lf 5436219409)) (node (lf 855785096216887446) (lf 123158187999296) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690018385) (lf 1103496269055787046) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 8781442902787499622436) (lf 3424565) (lf 3424565))) (node (node (lf 85772310036618) (lf 9150503880653881835548) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926681115941660810297348) (lf 116554273046612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757367775272) (lf 1103509466014089296) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457383) (lf 1044953873154637912) (lf 3457383) (lf 3457383))) (node (node (lf 55528357437477) (lf 14227767336) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 15033417824) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 8781442887394336833544) (lf 2056371) (lf 2056371)) (lf 126453166161960))) (node (node (node (lf 221195) (lf 918828887084204056) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 112156226453562) (lf 7449600047) (lf 7449600047)) (node (lf 123709622493385) (lf 1130494776001740822) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326221) (lf 936849887495585812) (lf 3326221) (lf 3326221))) (node (node (lf 5570256915) (lf 123153758814232) (lf 5570256915) (lf 5570256915)) (node (lf 12953559197) (lf 1008916274136924232) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 1130522265135022122) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 101166210383910) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 85770363420700) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 125358553464916) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261609034) (lf 7453115184498247565320) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539315) (lf 8560289163674697580624) (lf 3539315) (lf 3539315))) (node (node (lf 10847144907794593103878) (lf 1117018059967332392) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553310987325458780586000) (lf 1130485978969063432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 7969903241739952013320) (lf 2023655) (lf 2023655)) (lf 112159514787898)))) (node (node (node (node (lf 1597573) (lf 116554273030155) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 900814489246040108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 1103500665089097736) (lf 14295916739) (lf 14295916739)) (node (lf 1007709) (lf 7674512144379207122956) (lf 1007709) (lf 1007709))) (node (node (lf 7527046280383705464964) (lf 105560230330392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 8456421434) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321755) (lf 1130525562596212762) (lf 6510321755) (lf 6510321755)) (node (lf 3326235) (lf 1044936278686892054) (lf 3326235) (lf 3326235))) (node (node (lf 85771907383428) (lf 774704903854850076) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575613) (lf 116561923440716) (lf 12953575613) (lf 12953575613)) (node (lf 61029942616103) (lf 138002266783818) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 909828291610361904) (lf 3490133) (lf 3490133))) (node (node (lf 15101075613) (lf 11543085096) (lf 15101075613) (lf 15101075613)) (node (lf 58829979607107) (lf 126452293746774) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 7674539163777948139528) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 1138778) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 11543429164) (lf 97318390292645) (lf 97318390292645)) (node (lf 134154915848340) (lf 1130500272888872972) (lf 134154915848340) (lf 134154915848340)) (node (lf 69826438225983) (lf 7453250294686092181516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433739) (lf 13690830872) (lf 1433739) (lf 1433739)) (node (lf 169328146415636) (lf 109964048269376) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825364451407) (lf 1130525563267301412) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 828753601907441700) (lf 3244331) (lf 3244331))) (node (node (lf 48929945329673) (lf 105563585773596) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 123158993305676) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394278) (lf 1130534361105285182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408225) (lf 114361557975108) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 954875276826345512) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 868442) (lf 44535388872717) (lf 44535388872717)) (node (lf 13651140118577370775602) (lf 747672309497905160) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1138712))) (node (node (node (lf 40134926082057) (lf 864776894657298456) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709974640019669132) (lf 136350985551916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332425) (lf 1130500273425743892) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 6272631656766815633428) (lf 3383707) (lf 3383707))) (node (node (lf 14026940557) (lf 136347495612440) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287171734) (lf 105561572851776) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1585320401457348688) (lf 1130525563401519142) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 855774093717782564) (lf 3359035) (lf 3359035))) (node (node (lf 1279072873654468628) (lf 8486457122796149047324) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503843523) (lf 116555346788436) (lf 15503843523) (lf 15503843523)) (node (lf 136904835899593) (lf 1103509466550960216) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391851) (lf 936859778536783940) (lf 3391851) (lf 3391851))) (node (node (lf 88255274378863047984037892) (lf 125351037157416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027448523) (lf 136354743648356) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 972878683709308936) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136348770959400))) (node (node (node (lf 1269899) (lf 94565113888792) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 112157300195386) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867454554312) (lf 138001058545686) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260687) (lf 909808493555908628) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 126452293746712) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 109958277054536) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 1130534359763107882) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 9150593952646429409308) (lf 6375596055) (lf 6375596055)) (node (lf 14564335817) (lf 136353669906516) (lf 14564335817) (lf 14564335817)) (node (lf 7315742821) (lf 6272559592575707807752) (lf 7315742821) (lf 7315742821)) (lf 3424633)) (node (node (lf 126455515504802) (lf 868392) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912858317001) (lf 1130493675550572552) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161176) (lf 8560226073697495678984) (lf 206716307161176) (lf 206716307161176)) (lf 9328869434))))) (node (node (node (node (node (lf 286725) (lf 9329164346) (lf 286725) (lf 286725)) (node (lf 57727649128487) (lf 136347898544168) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229322191048) (lf 1103478674856214536) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136904835801273) (lf 8781695088973470040072) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 80999653353768227677749252) (lf 5771837464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 116554273030202) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454554312) (lf 1103509462121775126) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227927) (lf 7969930269934786052116) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 85765799608348) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719620923834398) (lf 125357748158536) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 13134568226422340206660) (lf 1130514568956166192) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3195211) (lf 7969930279830390702118) (lf 3195211) (lf 3195211))) (node (node (lf 1826975) (lf 85770363551772) (lf 1826975) (lf 1826975)) (node (lf 15638012041) (lf 737366) (lf 15638012041) (lf 15638012041)) (node (lf 7315497005) (lf 8191020976244990836744) (lf 7315497005) (lf 7315497005)) (lf 3187075))) (node (node (node (lf 1597587) (lf 9328869462) (lf 1597587) (lf 1597587)) (node (lf 95669055742090) (lf 112161729380396) (lf 95669055742090) (lf 95669055742090)) (node (lf 46734814781461) (lf 1103512759717183496) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056381) (lf 6051207673089068548108) (lf 2056381) (lf 2056381))) (node (node (lf 647185) (lf 1008916274136809496) (lf 647185) (lf 647185)) (node (lf 105564995961004) (lf 8456454202) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321741) (lf 1130494776941264932) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 7969930271034297679894) (lf 3227941) (lf 3227941))) (node (node (lf 116558702747780) (lf 954848888547131420) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115557171377) (lf 13690912844) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 138003608961118) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277145) (lf 936845484885573680) (lf 3277145) (lf 3277145))) (node (node (lf 1008911880251736208) (lf 7114014760) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 927853687049044106) (lf 1032278) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 6493992579054663139336) (lf 131407076245678) (lf 131407076245678)) (lf 9328459800))) (node (node (node (lf 10000375941) (lf 15033524320) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 8412724198492798189612) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 1130517865075179532) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 7969786150348663422988) (lf 17249018081) (lf 17249018081))) (node (node (lf 927837191354318986) (lf 1008922871206674456) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819308711) (lf 954868679890862144) (lf 12819308711) (lf 12819308711)) (node (lf 15034212558) (lf 1103478676869480486) (lf 15034212558) (lf 15034212558)) (node (lf 3457325) (lf 8560054952304818077732) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 900805695837372444) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505150531) (lf 126457528238156) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500754985) (lf 138004682096708) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391845) (lf 972888582535184458) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 112157300195368) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260748) (lf 136347898544218) (lf 114362968260748) (lf 114362968260748)) (node (lf 2007219) (lf 765686708007419912) (lf 2007219) (lf 2007219)) (lf 10469212171))) (node (node (node (lf 79791760605869320014209030) (lf 10469212184) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228259887) (lf 105559156588602) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865689) (lf 1130517865612050452) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 6494019607249497178132) (lf 3293449) (lf 3293449))) (node (node (lf 1712273) (lf 737304) (lf 1712273) (lf 1712273)) (node (lf 34638576050203) (lf 8265060189303468556360) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272273) (lf 1103478677137915946) (lf 15101272273) (lf 15101272273)) (node (lf 3522875) (lf 8560289139485441769508) (lf 3522875) (lf 3522875))) (node (node (lf 86322065875085) (lf 85767947468828) (lf 86322065875085) (lf 86322065875085)) (node (lf 15436726466) (lf 116555346821204) (lf 15436726466) (lf 15436726466)) (node (lf 61030211084363) (lf 1103512766159634536) (lf 61030211084363) (lf 61030211084363)) (node (lf 3285391) (lf 999917870841004100) (lf 3285391) (lf 3285391))) (node (node (lf 1026915284114751620) (lf 7114276904) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 1117019159881777254) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 909801896486141960) (lf 8121147495) (lf 8121147495)) (lf 94565113888779)))) (node (node (node (node (lf 286739) (lf 112156226453515) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 94564040261676) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229187940496) (lf 1103486371437723656) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9187586568371679461560) (lf 6124985642184786214924) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 112710479126669) (lf 475160) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622125) (lf 1117009263874179130) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 828752501456273430) (lf 3408153) (lf 3408153))) (node (node (lf 46731190542357) (lf 85767947091996) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565935485086) (lf 136352864600136) (lf 105565935485086) (lf 105565935485086)) (node (lf 130307766132901) (lf 1130522265537675312) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178833) (lf 8560081977201117233194) (lf 3178833) (lf 3178833))) (node (node (lf 12819095703) (lf 864785690750451752) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906121) (lf 15033172054) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 872488965) (lf 8456421387) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 8265096202707324796972) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544200349672429731860) (lf 1130485979237498892) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007277) (lf 7453160222693544607756) (lf 2007277) (lf 2007277))) (node (node (lf 647215) (lf 109959619084312) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 15435874362) (lf 1466419) (lf 1466419)) (node (lf 6241755165) (lf 1130500274499485732) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 101165405077530) (lf 3260711) (lf 3260711))) (node (node (lf 84023517438318590189256710) (lf 1035913683047759900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197695665) (lf 1035940071327088716) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288167) (lf 138001460527166) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440987) (lf 8781623053369664536624) (lf 3440987) (lf 3440987))) (node (node (lf 2617548835) (lf 954868679756480552) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 123152416637018) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 7674584199774221926408) (lf 974931) (lf 974931)) (lf 6039994375))) (node (node (node (lf 73735) (lf 868363) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 9150611975841031946284) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603545) (lf 1130488178797658132) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 936849886958714892) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 1117009263874179096) (lf 5435957261) (lf 5435957261)) (node (lf 16577405079) (lf 105561572687936) (lf 16577405079) (lf 16577405079)) (node (lf 123160269275294) (lf 1130507971215212582) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309873) (lf 7969786163542802956324) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 8486421093999130017820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 136353133035596) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139051561) (lf 1130531063375659082) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539301) (lf 999913478834339920) (lf 3539301) (lf 3539301))) (node (node (lf 2751766563) (lf 116554273030184) (lf 2751766563) (lf 2751766563)) (node (lf 1695823) (lf 1035951068054077536) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 7674638242969750470664) (lf 2023603) (lf 2023603)) (lf 94560953106443))) (node (node (node (lf 13422952585) (lf 136347495235608) (lf 13422952585) (lf 13422952585)) (node (lf 7449468971) (lf 109957203165242) (lf 7449468971) (lf 7449468971)) (node (lf 66526426767385) (lf 1130534358286712852) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 855785094202769428) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 123152416636952) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 116561655005256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913040483) (lf 138000118349866) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7969786164642314584102) (lf 3309887) (lf 3309887))) (node (node (lf 103914386137229) (lf 1026906483659063324) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120437257) (lf 123159530176596) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801067) (lf 6272523563778688778248) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359091) (lf 8560226109981379395658) (lf 3359091) (lf 3359091))) (node (node (lf 10846892702916925472774) (lf 15033172008) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040845519) (lf 1103458883646619656) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 1044909887320522760) (lf 7986798679) (lf 7986798679)) (lf 1116987274916986924)))) (node (node (node (node (lf 1138821) (lf 13690830859) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 8412580083304722071596) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1130514566271811592) (lf 6107619411) (lf 6107619411)) (node (lf 1007723) (lf 7010429357724455305228) (lf 1007723) (lf 1007723))) (node (node (lf 112711552966797) (lf 954868679756480536) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416572945) (lf 7114244154) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357895706) (lf 1130514567479771162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244315) (lf 7969759134248457289750) (lf 3244315) (lf 3244315))) (node (node (lf 83418980732527781374738436) (lf 774704901707366428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 21475369008) (lf 8265096220299510841420) (lf 21475369008) (lf 21475369008)) (node (lf 1099008066820260004) (lf 1130534360165761072) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375445) (lf 936842186350690346) (lf 3375445) (lf 3375445))) (node (node (lf 15100797085) (lf 1026915279751708712) (lf 15100797085) (lf 15100797085)) (node (lf 50032947060803) (lf 1117018059967332438) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503584176538450182190) (lf 8191029983444245594120) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 9329000538) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 1008900880974135340) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 134154915848402) (lf 1130494775330652172) (lf 134154915848402) (lf 134154915848402)) (node (lf 69826975227999) (lf 8560027917512914272268) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1433745) (lf 1008918473160097816) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 1032250) (lf 1466515) (lf 1466515)) (node (lf 69825498701911) (lf 1130514568150859812) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457321) (lf 1044919782925172762) (lf 3457321) (lf 3457321))) (node (node (lf 13745439023113) (lf 7527136358968959959068) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 112158642487372) (lf 5033730115) (lf 5033730115)) (node (lf 16577847527) (lf 1130525565012131902) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 999903583229689918) (lf 3318163) (lf 3318163))) (node (node (lf 6644129827) (lf 954873077803057192) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921869) (lf 125351439925338) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 8781388844198808289288) (lf 811091) (lf 811091)) (lf 7113736203))) (node (node (node (lf 22541666164741) (lf 1032203) (lf 22541666164741) (lf 22541666164741)) (node (lf 8707709976289488486564) (lf 11543593004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882121) (lf 1130496974890811412) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 7010438369321756573716) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 125351037157400) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287270054) (lf 125357211287616) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332555800657) (lf 1130517866820010022) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473717) (lf 936849888569327652) (lf 3473717) (lf 3473717))) (node (node (lf 86871821664394) (lf 918820094346887196) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115943860034904068) (lf 1008922871206690900) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136904835916005) (lf 1130534362313244752) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506535) (lf 1071975470918910040) (lf 3506535) (lf 3506535))) (node (node (lf 6778331173) (lf 1117009263874179112) (lf 6778331173) (lf 6778331173)) (node (lf 6375989323) (lf 1117015861346893920) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 101164197117960) (lf 1859795) (lf 1859795)) (lf 9329000488))) (node (node (node (lf 352267) (lf 954857684640038936) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1008918473160097850) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930389) (lf 1130496975025029142) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 999900282278887444) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 125351439925272) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 13422477384) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 1130525563669954602) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 909828290939273254) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 8412724189696705167388) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 9150611997831264501844) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288167125515646877738) (lf 7674476113383164837896) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3252619) (lf 8781695128555888640080) (lf 3252619) (lf 3252619))) (node (node (lf 11745419427) (lf 125352782102568) (lf 11745419427) (lf 11745419427)) (node (lf 12396576851988690042896) (lf 1103466580228128776) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 8560199052099731406856) (lf 2039929) (lf 2039929)) (lf 116553870163979)))) (node (node (node (node (lf 1204363) (lf 14227767307) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 109962706092076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 1130522262853320712) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 7969660049559096819724) (lf 893021) (lf 893021))) (node (node (lf 7527046286980976582794) (lf 12885426200) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215908654132681310224) (lf 123151745499194) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241869909) (lf 1103509462390210586) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 7969849206241004863510) (lf 3375389) (lf 3375389))) (node (node (lf 954848892909928580) (lf 774704904928591900) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 954875279644983372) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365607) (lf 138002669437008) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 936849889374634032) (lf 3539285) (lf 3539285))) (node (node (lf 15101075601) (lf 1116987273641295912) (lf 15101075601) (lf 15101075601)) (node (lf 99739700883462732043010058) (lf 868438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 7969687068957837836296) (lf 16040902862) (lf 16040902862)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 8456454151) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 1116987273641639980) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 134702523580428) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 7969759128750899150860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695883) (lf 1117004865827602456) (lf 1695883) (lf 1695883)) (node (lf 20669825044) (lf 7822338327135587500096) (lf 20669825044) (lf 20669825044)) (node (lf 69825364451359) (lf 1103509463061299236) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260715) (lf 7969741127546529169444) (lf 3260715) (lf 3260715))) (node (node (lf 1261056275853246472) (lf 864776898818342940) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1728707) (lf 9150593979034708475980) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 138002265882692) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 118759604551748) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 112155958018088) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323595) (lf 136347495776346) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023669) (lf 7969741112153366380552) (lf 2023669) (lf 2023669)) (lf 85771235426332))) (node (node (node (lf 79790579942186610048679940) (lf 900805692213133336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488437388) (lf 11543756844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769429) (lf 134702523645972) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761))) (node (node (lf 1187977) (lf 8456421400) (lf 1187977) (lf 1187977)) (node (lf 1107989973884518550) (lf 136352327729216) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1585320401323098192) (lf 1103509463195516966) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391803) (lf 7969849213937586257956) (lf 3391803) (lf 3391803))) (node (node (lf 1279072873654468620) (lf 954848890023739420) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13826064578) (lf 14227783764) (lf 13826064578) (lf 13826064578)) (node (lf 136355080093924) (lf 1103512765085892696) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441003) (lf 972888576092618820) (lf 3441003) (lf 3441003))) (node (node (lf 125905692565667) (lf 704552) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712335) (lf 15301853284) (lf 1712335) (lf 1712335)) (node (lf 2040053) (lf 999900281473581064) (lf 2040053) (lf 2040053)) (lf 94561892663303))) (node (node (node (lf 1400971) (lf 11543085080) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 13690830906) (lf 11745452199) (lf 11745452199)) (node (lf 123159866671304) (lf 1130507970141470742) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293455) (lf 936830091722784788) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 868376) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956063) (lf 13422510152) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 138001058758704) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 1044936279760633894) (lf 3195205) (lf 3195205))) (node (node (lf 6375858207) (lf 1008892086894460956) (lf 6375858207) (lf 6375858207)) (node (lf 15638077641) (lf 14228111444) (lf 15638077641) (lf 15638077641)) (node (lf 7315742797) (lf 6493920521460625080328) (lf 7315742797) (lf 7315742797)) (lf 3449251)) (node (node (lf 26940786663461) (lf 136347495776296) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573325) (lf 1103473177297993736) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307046488) (lf 8191327221019652587528) (lf 206716307046488) (lf 206716307046488)) (lf 9329000506))))) (node (node (node (node (node (lf 548869) (lf 12885426187) (lf 548869) (lf 548869)) (node (lf 57727112241161) (lf 864785690750566444) (lf 57727112241161) (lf 57727112241161)) (node (lf 941365585509941392) (lf 1130500272620437512) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812360920) (lf 5534689831825006821388) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 81000833945388945089052676) (lf 6040272920) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 1008922871206674490) (lf 16040583343) (lf 16040583343)) (node (lf 52233044189211) (lf 1130534358420930582) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277079) (lf 8781623037976501747732) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 918820090991149084) (lf 1220629) (lf 1220629)) (node (lf 11732696719070832476190) (lf 126457259802696) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13134568226422340206628) (lf 1103496269726875696) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3244363) (lf 8560262118987189125158) (lf 3244363) (lf 3244363))) (node (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (node (lf 128107668971721) (lf 136347495645270) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676941) (lf 8559955857719852957704) (lf 15906676941) (lf 15906676941)) (lf 3219847))) (node (node (node (lf 1597603) (lf 7114244107) (lf 1597603) (lf 1597603)) (node (lf 94569476931722) (lf 9150503889449974857772) (lf 94569476931722) (lf 94569476931722)) (node (lf 51133264076869) (lf 1130534357481406472) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105589) (lf 6272568601973985820684) (lf 2105589) (lf 2105589))) (node (node (lf 253963) (lf 1026930672914726936) (lf 253963) (lf 253963)) (node (lf 97318457409680) (lf 15033172026) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321693) (lf 1130496975964553252) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 6493992588950267789338) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 85767678803996) (lf 1237015) (lf 1237015)) (node (lf 12953559225) (lf 112158642454604) (lf 12953559225) (lf 12953559225)) (node (lf 16040927463) (lf 134705745166440) (lf 16040927463) (lf 16040927463)) (node (lf 3342681) (lf 972874282441408560) (lf 3342681) (lf 3342681))) (node (node (lf 123158188507280) (lf 475176) (lf 123158188507280) (lf 123158188507280)) (node (lf 927853687049044106) (lf 136347898544214) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 828752500516749320) (lf 131407076245678) (lf 131407076245678)) (lf 3892510731))) (node (node (node (lf 11074117765) (lf 15301640203) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 123156845821996) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 1130525561656688652) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018049) (lf 8560081960708442816524) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 1026937269984591896) (lf 1187857) (lf 1187857)) (node (lf 12819308695) (lf 116561118134336) (lf 12819308695) (lf 12819308695)) (node (lf 123160269275294) (lf 1130500274633703462) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 828759099465662500) (lf 3178801) (lf 3178801))) (node (node (lf 85231410240267290920763402) (lf 918820091662532636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 13691076684) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273269289) (lf 1130517869235929162) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424613) (lf 1044946176573243466) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 13690830888) (lf 15235113123) (lf 15235113123)) (node (lf 1062963875027697804) (lf 125359358771296) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056439) (lf 7969759126551875895304) (lf 2056439) (lf 2056439)) (lf 10470121500))) (node (node (node (lf 9664798852) (lf 85770362912792) (lf 9664798852) (lf 9664798852)) (node (lf 7449485359) (lf 105560230330426) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769417) (lf 1130525562193559572) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 828755799856988180) (lf 3326217) (lf 3326217))) (node (node (lf 14027202705) (lf 136347495645208) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 112163608428616) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821457) (lf 1130500274902138922) (lf 17248821457) (lf 17248821457)) (node (lf 3211583) (lf 8781695104366632828964) (lf 3211583) (lf 3211583))) (node (node (lf 10537312397) (lf 1026906483659030556) (lf 10537312397) (lf 10537312397)) (node (lf 1646665) (lf 14227816532) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 1130534363923857512) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309935) (lf 1071975465952673860) (lf 3309935) (lf 3309935))) (node (node (lf 125355399856260) (lf 737320) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714443) (lf 16643981418) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 936823494653018120) (lf 8121147479) (lf 8121147479)) (lf 94567328989228)))) (node (node (node (node (lf 548883) (lf 112159514902604) (lf 548883) (lf 548883)) (node (lf 57727649128457) (lf 94565114003500) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 1130507969201946632) (lf 1728595) (lf 1728595)) (node (lf 9445854496202495295672) (lf 6272559594774731063308) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 95118293049477) (lf 8456192024) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 116556688949306) (lf 35737416605737) (lf 35737416605737)) (node (lf 50033349713947) (lf 1130500273828397082) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 8191093041535610290198) (lf 3490073) (lf 3490073))) (node (node (lf 1677893637) (lf 1008892084880736284) (lf 1677893637) (lf 1677893637)) (node (lf 1581121) (lf 13422805064) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611234) (lf 1130525564072607792) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211601) (lf 972878685991010346) (lf 3211601) (lf 3211601))) (node (node (lf 14966579351) (lf 94563771711528) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874766045320) (lf 1117015860944044118) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 69826438324327) (lf 6272568599774962565128) (lf 69826438324327) (lf 69826438324327)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 123154631229530) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 954857686116761644) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200348022960848916) (lf 1130488178260787212) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007229) (lf 7674521151578461880332) (lf 2007229) (lf 2007229))) (node (node (lf 81605370723245044590002182) (lf 954875276826345496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 483379) (lf 868410) (lf 483379) (lf 483379)) (node (lf 1826911) (lf 134702523777060) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 936849887898239002) (lf 3309863) (lf 3309863))) (node (node (lf 10256777031044682629126) (lf 85769020981276) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17248559281) (lf 112157300310092) (lf 17248559281) (lf 17248559281)) (node (lf 15638257831) (lf 1130514569895690302) (lf 15638257831) (lf 15638257831)) (node (lf 3490139) (lf 8781695110963702595632) (lf 3490139) (lf 3490139))) (node (node (lf 2885984291) (lf 1026926274868150312) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 15033172058) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 7969732104954111623176) (lf 974899) (lf 974899)) (lf 6039994379))) (node (node (node (lf 188423) (lf 1138794) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 1026915281496997932) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348809) (lf 1130493676355878932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 1044936278015803404) (lf 3219847) (lf 3219847))) (node (node (lf 3288473609) (lf 116556688949272) (lf 3288473609) (lf 3288473609)) (node (lf 12819259559) (lf 105560230543424) (lf 12819259559) (lf 12819259559)) (node (lf 14966964382) (lf 134701315031078) (lf 14966964382) (lf 14966964382)) (node (lf 3375413) (lf 8191147092427720228900) (lf 3375413) (lf 3375413))) (node (node (lf 711654513434574986) (lf 918820093004709916) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926090784102505085681668) (lf 13691240524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500509225) (lf 1130534361910591562) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359079) (lf 1044949475108126800) (lf 3359079) (lf 3359079))) (node (node (lf 3020202019) (lf 1008922871206674472) (lf 3020202019) (lf 3020202019)) (node (lf 5436465227) (lf 15033253984) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 7969786148149640167432) (lf 2056419) (lf 2056419)) (lf 94567328481320))) (node (node (node (lf 1138699) (lf 864785690750451736) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 13422362682) (lf 4228243495) (lf 4228243495)) (node (lf 103971162662587912732344344) (lf 1130488178931875862) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260685) (lf 101165002424340) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 15033171992) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 9150539933640156676168) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181475939) (lf 1130514568553513002) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 8560081975002093977638) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 10469720092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333745221) (lf 9150593983432754987092) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 6493884492663606050824) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 8781650089261079969866) (lf 3391859) (lf 3391859))) (node (node (lf 88859811084653856798556166) (lf 1117015860944044072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 1130480481410842632) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1071931485487398920) (lf 16712130791) (lf 16712130791)) (lf 94566456066059)))) (node (node (node (node (lf 1204357) (lf 13691347020) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 864785693569187884) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586627) (lf 1103496267042521096) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 666609715228344332) (lf 1007707) (lf 1007707))) (node (node (lf 6346382602072256233604) (lf 105558888153112) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 704570) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584816600607743361050) (lf 1130517866014703642) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277083) (lf 936849887629803542) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670547) (lf 7527046286976412385308) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691421881) (lf 8486457149184428113996) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099008067021611172) (lf 138001461477438) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3391829) (lf 972870983906525226) (lf 3391829) (lf 3391829))) (node (node (lf 12953297041) (lf 1035922479140667432) (lf 12953297041) (lf 12953297041)) (node (lf 58829979623499) (lf 125352782102614) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 828747002958528520) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 737287) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 1026915279752052780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098997070630109332) (lf 1130496974353940492) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69826975227967) (lf 828753600296828940) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1695889) (lf 1026932871938015256) (lf 1695889) (lf 1695889)) (node (lf 20669939748) (lf 7822320312737077985344) (lf 20669939748) (lf 20669939748)) (node (lf 69825498701855) (lf 1130517866685792292) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 8560226083593100328986) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346069) (lf 7822284264148849655836) (lf 48929945346069) (lf 48929945346069)) (node (lf 5570650179) (lf 8486511192379956658252) (lf 5570650179) (lf 5570650179)) (node (lf 16040911015) (lf 1103509464806129726) (lf 16040911015) (lf 16040911015)) (node (lf 3342687) (lf 1044939579503476798) (lf 3342687) (lf 3342687))) (node (node (lf 11208532131) (lf 1026930672914726952) (lf 11208532131) (lf 11208532131)) (node (lf 51132458688581) (lf 15301640282) (lf 51132458688581) (lf 51132458688581)) (node (lf 811059) (lf 6494001586253917896712) (lf 811059) (lf 811059)) (lf 9329000472))) (node (node (node (lf 22541666230281) (lf 774704900767711256) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707655931444491223180) (lf 1116987273641803820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106505241) (lf 1103478675661520916) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 828747003763834900) (lf 3449251) (lf 3449251))) (node (node (lf 1187981) (lf 7114244120) (lf 1187981) (lf 1187981)) (node (lf 1107989974287270038) (lf 126456722931776) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12986944728738600517712) (lf 1103500667102363686) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 972878685588357156) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 954848888681562140) (lf 1286173) (lf 1286173)) (node (lf 15503794371) (lf 1026937269984608340) (lf 15503794371) (lf 15503794371)) (node (lf 128108608659657) (lf 1103503968992739416) (lf 128108608659657) (lf 128108608659657)) (node (lf 3309929) (lf 1071984267011932264) (lf 3309929) (lf 3309929))) (node (node (lf 6778363941) (lf 116556688949288) (lf 6778363941) (lf 6778363941)) (node (lf 7449731147) (lf 126459138850916) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 909828288926007304) (lf 1859763) (lf 1859763)) (lf 327691))) (node (node (node (lf 614411) (lf 94563771711512) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1026932871938015290) (lf 11879702695) (lf 11879702695)) (node (lf 136903762026697) (lf 1130500273559961622) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 1044936278552674324) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 15301640216) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1117002666804428872) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1103509463463952426) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 936849888703545382) (lf 3506497) (lf 3506497))) (node (node (lf 6375596059) (lf 1008892085552283676) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 126458065109076) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176132714901618730) (lf 6051198663690790535176) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375481)) (node (node (lf 15503515811) (lf 15435874344) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502259728) (lf 1130488177992351752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264484952) (lf 7969930263337716285448) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 5771837451)))) (node (node (node (node (lf 1335435) (lf 14228217940) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 900814491930394668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 116562394103954) (lf 1130525561388253192) (lf 116562394103954) (lf 116562394103954)) (node (lf 208915397443676) (lf 8191020978444014092300) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 7527046286980775231620) (lf 918844280247222296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 125351037190202) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869901) (lf 1130531060154433562) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 909809593067536406) (lf 3440925) (lf 3440925))) (node (node (lf 116558702747794) (lf 864776894657544220) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953575609) (lf 112156226535500) (lf 12953575609) (lf 12953575609)) (node (lf 65428391780391) (lf 134704671424600) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359063) (lf 972878686393663536) (lf 3359063) (lf 3359063))) (node (node (lf 105563720745104) (lf 94566456066088) (lf 105563720745104) (lf 105563720745104)) (node (lf 99740291179273090748661770) (lf 136347495776342) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 8559982879317617229832) (lf 16040902830) (lf 16040902830)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 8456454155) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577771) (lf 94566456410156) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641470487) (lf 138001058463756) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544902529086) (lf 8560054939110678544396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433759) (lf 112158642372632) (lf 1433759) (lf 1433759)) (node (lf 12819308723) (lf 8486421113790339317824) (lf 12819308723) (lf 12819308723)) (node (lf 105784551419033653416149022) (lf 1130534359360454692) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 8560036937906308562980) (lf 3309867) (lf 3309867))) (node (node (lf 1269787) (lf 7527172387765978988572) (lf 1269787) (lf 1269787)) (node (lf 1859779) (lf 1008918475173527628) (lf 1859779) (lf 1859779)) (node (lf 66527500755045) (lf 134704670638148) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 122058139484228) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 112156226453544) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 8456585306) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 8560036922513145774088) (lf 2056437) (lf 2056437)) (lf 85765799510027))) (node (node (node (lf 79791760533807327459983364) (lf 85767678558232) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 918839882200645690) (lf 1433647) (lf 1433647)) (node (lf 53332287332377) (lf 138001058529300) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 828752501322055700) (lf 3211529) (lf 3211529))) (node (node (lf 11879456905) (lf 123151745499160) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 12885934144) (lf 16711688377) (lf 16711688377)) (node (lf 15101321433) (lf 1130531060959739942) (lf 15101321433) (lf 15101321433)) (node (lf 3440955) (lf 1044925280483311652) (lf 3440955) (lf 3440955))) (node (node (lf 10478164980977407000588) (lf 116558702215196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 126457663258818) (lf 1117009263874195540) (lf 126457663258818) (lf 126457663258818)) (node (lf 128108541542600) (lf 1130534362850115672) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457387) (lf 1044946171204288580) (lf 3457387) (lf 3457387))) (node (node (lf 125905692565637) (lf 136347495612456) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966989007) (lf 15435907174) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 1044936277747367944) (lf 2007269) (lf 2007269)) (lf 94561892663307))) (node (node (node (lf 1663115) (lf 1116987273641295896) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1117004865827602490) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007636) (lf 1130514567211335702) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326223) (lf 972858889278619668) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 8456585240) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705583) (lf 109959619231816) (lf 69823216705583) (lf 69823216705583)) (node (lf 59930430971973) (lf 1130507971886301232) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227973) (lf 1071957877524906022) (lf 3227973) (lf 3227973))) (node (node (lf 1302683) (lf 125354795368476) (lf 1302683) (lf 1302683)) (node (lf 14027399305) (lf 123151745499222) (lf 14027399305) (lf 14027399305)) (node (lf 7315742765) (lf 828743704423596040) (lf 7315742765) (lf 7315742765)) (lf 3473785)) (node (node (lf 22542605918217) (lf 8456585256) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573321) (lf 1130494775062216712) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185305) (lf 8560262102494514708488) (lf 141303956185305) (lf 141303956185305)) (lf 475147))))))
set_option maxRecDepth 524288 in
private def p30210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf341ee835900d631ec027826720e641f6057867d20f70a6c366c6550d9941e663d8173192141de83b8c9b02f631ba83bc17302ee320a83ac07300ea3232839c0d3019e3062838c1b720d7011c0f05067850601e483181e903060c3418782c505a2035c062905f20ce41ac6748c7b19fa3244136817300e60f34027902f01a60f7468e506f991e05cc63b506d991a05cc63a506b99fa41ac658502b80f2059c815506b845a33a2834c7850d05419e1629069007e419a34bc7650d2d41a616280d700ce419e658906599fa082460549979332267c2c78996a0c706fc1145061861e3f5a82ec0af0cf2192e32986ab206d07a60f4904b1a2907a632581e90c4a188c145825504fe410c695505984c6014405790538cf2194c35581ec8c97060c3254a1f943e1a9a81dc1730255192e82c81e9048e345482e8c27019e01341208cfb04c2414c81d830d033e0a0c0b38ce318da080c81b802f0d4e192c32e805d1a5604d41638c86a0bf058c823505da0b2011c7da4fd7852e3f5c0f6505b8f0a1a9a82cc1e920af412c82ac6250c46096412e807d04fe413a829c1e90c4a188c05880b3016a0c3415080d704b2414612e904f837208a2826c7870ced412e0c1904984f20c8c18641e983d234aa823c07b02a107a60f49042a08b192c32e805ca087060c18f830ca08303540335033831228e20f4c0b50176190c67d81e904f234541168cbf045e312c02380970506338c05f82c7190e011c0f080231472059c819503f8d0e1d943565033994203bc0b9805118da3ed46138135005e080c0678fc1825601743418a1f8f0a19724c7c7870d0107a64c78d2b063a34540f48a1f03c632fc0fe82c519c5263e0c1830d03d2287c141827919c634540fe81e3197d1f361d6839c8c8701f481943bf877e0ea210cc07f1f81085e32a86ae83d3267c4c881e90322263c6b141e99332262c3e7903319f6085c10c8a1f149615ec27787cb0f9a26444cf81e905ee40ec18680b5050609e46718d1503da1aac32986790c8602bc06580cf1896309c81ec03f00cd190e30890290732190c2b9879b0eb71e343ad503b863e34aa81cc6af015e195433e503384fe089280ecfa71ac507a68198ca102e640720f1c1e3003207a2819c171014e028450f8a4b00f605440aa816102ae058c00b802318da312c01a80850cd6193c364903303ca075465f503382e202a40509033061a0c3c19182971a2940de0d881eca06705c405d80c3206640d62678d62a03b4074643503382f605dc6438ca1206303f40aa502f852e40b605786c70f0a19d2815c045012d40a61ea901f9fb6353a4c7c4b9131d287e31185cf0b7e143c80f8a1f0c0a34aa813c283204306dc0fd501fa03e408452d50238c46173c2df80430a29408617b8611143e111429e8a5d0bc618fc7c285f6943f188c2e785bf0a1e408c50f90210aaa188c2e785bf06c21454812c01b004e0782811ca1f14b5408680f855b14b5196e3cb865b0f131e2430f501f8c46173c2df850e943f407450f4a538ba216fc21a4a3980f6055250fd01f1abe173c2e382f7190e287c6b3853b147210f46b18191147f0fa42674a39947215144c74a1f8c2214f47c38a59147e287c2ab8a5309e217942fc874f8eee196c3a78520947f357c22a8a3e9f0f178c7c3501f858a34aa80ec2c71a55406e060830ca033178421a4ff59fea1b6a0e0c1c10386176a80bc5dd08ee15643035015885a1c6c2fd86598cb21e02809c5e10c65404625384d8a01f02341e5500d8286056a805c5e30da53fbe7f786daa0130ae4803c7790da31e3436850058c961c341fa50038bda110a7fcc0c30999136e30f84db1ff21e2a800c5f10bba191c16f860a9fff1cfc32c86f706253ff60dd80288de3196c3784ffb8e2e3fe63c6873a8da7184c32046578da60c4c32b86f49fef1e5c7fac7990d9d3fce15c81bd8c3e06f436947718ee216ea38cc77d0e311ca639487990d391a3e32c868e9fe31e643944fef8f321dda38fc7990e3d3fb634f8feb8efa1b4a7f4c27d04453f9e2c383c29fcb17dc39ec4d7081b1dec3be873c880b101405b840c9fc7177c21a4fe1889210442154fdf81be019a7eec33b07493f6e03f83e306760eaa307c6450c1d3f6614c8fd78d4e1e143634fd585e218ca7e9c0b7018206827e8c0dd00d13f3e3b286869f9b0d7c7e5c5230a56176a7e4c0bd00513f1e30f8747037b1df43c741bb837606f42ed4fc587c60d727e1c07f183e3f061f283aa871303941c480689f7f03740c0819e9f7b0fb40624fbb830a131a7dcc5ef0c193ede06e818103413ed606e806683533e9c264411d81ea04720d1c1a90166068a7d9c38b00d53ec627083df08153ebe06f806a9f5b038c7d5c32b05513ea613d85a4874b01fc1f183a489cf139c31944c9982a123460f44c5899203042624f9f87ba3e7a7d3c1851f4b13847d1c3df09953e861ee837f06b93e7e1bf840a9f3b187c188878b0f1a1bca7cdc2f50c653e6617986329f2f127c30b83970afa3e562488f938c3e1ca47c8c7990f113e3e2fc85071f1b1de43a2c78d0e893e2e2e885c30b1618ca7c4c617097612641eb863c9f0f17e431f8f858eee3e0e3cc87969f03179c22c85fa9eff04140a74f7d9efa2db42258b8c9efb114422e8b5c9ef7106c20e80289ef316bc15b4f778936185c25884150921) (ReplayFast.packedGroup 6 0x438464847178f1a1c5a87fc2af057143f62e985c705b91bc618e8c908db70c4437886daa1f7088435d87750d56425c87cc5190b3919062f584b50c8143de15782b6a1eb34bc1eb8d3aa1e701ec1138225004602fc51c50f18356089a877c2130656417c6188c3b046232b2876c17f20bd43860c3903082cb01ec0b250db80f600b40178c4118c2059607b816502a540ae06b902aa1af0a1c82ec3e10b4534a63cc879720151a0634087870cbd029e053899a835332342b78c94814f0a2c0d48c7b014e332c0fe8203040a32c46058d2901ba010c3e5c38500d506a6053828721ae06a466581fd040632c4605804320b913262648bf68353190c0c185c70ba60a1c05390d705b240c483a81a9061a0c3c4cf898b13221f2c2d183cd07ce0f841f684bd205e034c6a88d47091a325a25ec145097a326a86bc2870a6e167a864c3e1018906a613082631985029e14580a7035201ba862c3d521c142e61048ca4a1270a1c2d15087836e078282ec067016e168a7e1c4350241266606085a28d930f342d140a7814e06a61439042814f06a40b880a70d9228e44cbc0171f691b260b88fb521360c7c06e819e83d70abc86b40a78352029c0b8826300a2190c0f58a411332283c52c8203028a12f46018bf7036228e410e802501d203dc35d8fc317e21dd460a865118260cd401d801283d706a405380a103d2190c16390430176030c0f5906d1806080c36441eb84c607ac028856f20ba080c4cb851920e73f6c851505d82e22fcc60a817307562fdc0128a3883530a2c0d45059825603bc0758c4c8d6f1e1435b4c31a17230c461b4acf9fb633ba327c05104ce41720d4c06f035207a2148c07d04fe08a40d590588353424c16382670306410c18f80b50176030c13f819f02ae421c1489055012a417c1d4864f218a033c8398c0317ee06a42b78acf052a2792862d0752189193e83a8c9518fe305407780cf0c9d421e1e983d707b23f6c6a38fa71a950a467ed904304fe01441338291182a33bc067820300ea4172329c7750d550a460ab904304fe030c0c182c700a2099c03b865320be421c2b78291218b436c1018bf317ee03bc3274291819e41cc5fb81a913ca0a44520464f80a202bc86d86770406193c5fb84cf0d2613240a4508798ea421c86290c88ca701dc0ab818300a2099c86e80af0cee19e432786530d721a1435590ed18ea421c864816121d543b603b805104ce06c481b856f040608741178beea1d731d462a8c0321cb04d409550dd819e032c5f750dba0ea014405786790ca61aac81b8c75210e432467750cf83fa080c5fd50b9846608bc653509383060c7c06e819f00ce426c00b8a388cc31dd4330465580a2080c85c406f858e31ec03790cf03d231cc32a817102e6322c821807b1472417c061827f004a415461a8cc3075608bc668856f14a901be037807300ea322c66181892125433e06390da8cab437463d8c73219e013c0f490e304ce02bc33e86550ece439466181832086030c86f84cf19b63f6c668856f0b3212e45dd50e9809e04aa873c56f19a1439603e827f044a08a482a801903723294104904117fd437663d90dd198609fc85b50dd98f6437463950e19fb6334286ec07518f6433c0f482670306410c05a80c321b6437487090df21c70f4c1ec8cd51f4e336a870c17302f6322c66d904702c2132c26f8c5319b204dc43550df809e02bc838812ea1bb133c66d8fdb19a215bc4f284b913fd436e06780cb17fe40f461a50cf81d203bc86750d981a602ba86bc2b71fea0baa86ac7990db5434e07284e5034d434606780cb20e60efc5f750cfa066322a866c2b72197401c2fc50c980ee41b464680af0cee193c3498149091a431e2678cf4a18b190c06380d3019e032c6788c03186e060c18f803f00d201e404d90c38802069a364c643031228e407b8c55208e055c133905f186e00d404286c90cd5430635c86c98d920a6285fc43d170542f60ab8148986308b461850bb80823f4285cc02f00b942de2e985c720860b6285ac7870cd540b681682989f2316ec30f8f910ed9196e32d8640a16728fc6a850b181b642be0238096a14f01dc8538051031a28fc67a8177215b42b405750a7818e034c06780cb19e2300c8538c36a15b19e432986ab03e142ae35490a98f0e1ae2853c03f06fe01a2852c051212d428e6688c15212e033c7ec50a18cea1e14334509f80f200fc04b509d80d2426e312803f008205ba1dfc3db077d426633c80aea12f06c40f743bf80f20efa84ac167033d424e51c827f2123008c114508f84fe08a2846c3d721173f6c682503180f640c2844c8f91206418e2c788fc98f7418c82a8643058a31ec674508781d203bc8198c8ca10b3f6c64a4c7ba10a07a483182c520aa0a0c0c1830d05a231ec61f507d80ba000c0954fb380863eca63dcc7b045e09b403a908702e6013c065822f061e09b403a9089211603141e6907ca11702dc0ce84cb1a4a297452184b3148d422603f87e70ade346a843c30f192228e482380170046055c0cb806703c232c4065803720ca021414b866b0d931e1c3645085858a33f2841c07f21030f6c0625063858a060c831507fa0ce02ba83cc7750d0941c634287750cf1419e33d8fcf0255418e14180d720ce06dc023807920c607a418680c5061e0b4482f9071045641d40fd907919fa)) (q (ReplayFast.packedGroup 6 0xaa267ecc3f18591a561ea8fdb18fd028e83c869480ab028c1018055225a33f2897c27905a944b62e985c720960b52826c013015e413432651158cfa086c35fc7350d7d41be099818d05a9015605181ff0406015412f826f04d2413c837904b196541be180904b19d5413e6568ce700fa413a02ac0a30bea015268bcd1719410c060dc83008d07030c205405583fe080c02a805719221a0a68bc2e519f51a0e656868319fe0c7c1704683809a445462d813518ee438464780ed05ee0b841878d1718763e24341810b20dd345e0ba80ed00e60bdc0ac906f0d0601f40dc8227045208ac14080851a2a19ac8468d16a0df05d4039906ea22b0bdc88a5121a1de0b7237fc7750dfd447e0dc8258a23b09d466140a39996028c8259043050e01ba051c0a3222b43f4877c0f519b306040994c3f80f208f4112492184f6168a051cccb0146016c2fa8c53187e04ec09a8cd918e643841638c8b199a01cc0ba810b05c20c3c1958cc70412099465289211f12330c172906f8606051c4a2c6ed0e6a1a62490ccdf0c4a05bc1c08945124240ce8879023a00e43da7e1d0a1015d3e2602382410372078268bc787193f19dc0574c9186560b8261fc0ed01d6322c8708c728d07339c1728cfe883301f4891430180fa08ec11340a38a9e081c106820f1f123f0c18080a32066332a051c30f009a106416482c50656323c62d906f18ee33fc076802f026a04ac34186850f0a1dd432e86e900be028c064830318760b9403c90ee883332c467e827718be3244312904b01c6345c1538247047605bc61f8ce902b20b9449843018a7a0c04656832b19610c062df86230b9e0c0420c8c9e9f873f0c8258cfd058a331a7e1c53d2046174c2e382d70a7a408c2df85d30b9e171c31182dd06563f0c65650efa246339a832c049210d408e81182c920670cac66350238b7e173c3118ccb19623f0e02481b7193d3e26103820f0bea3e22627c04d0192313a7c4c2e11996448467e4ca78bea0b8264fc50f03cd313e042805f148319843364a1781de04aa3f2c2e504351ece24d84150962124a36ec0e30db91e5e0c4872b84f20c3236ed0e10ba6171c825911f05b90bfe05f87b2839b01d410d4151886a0544870807b0c4a174c2e3862302fe417c82b82ff05ad054636e81cd196210d487081cd0dba31c403d817f02a205846278135086a05fc8798ca710f643bc81146dd886a0c040f08419a1c2174c2e38023036e40cc16e4417851e0c52180c07b002e05fc0aa42ff85ba448c12c80e30656447a0e6c43500f627ec0e581cd02fe28e482f8023189a074452c41eb85f60c420e6c9fb03a210d403d81cb02fe417c51c8023189a27ec10681eb221e1ddc3cc87970ef21e3439586dd0bc600c4026861114821f9450781cd055e0bac177830105fe087420b805710f507ae4fd81cb086a438403d80530c2205fc51c905f004610640e88c4d14b2283c52b81eb05be285a626c6250c46097412d86db84ea08a220cc5d30b8e0b5c825906483d70bec0f544178d761ae43ba87870ca219dc0578f89082e106400941eb855e07ac17582090db52e7e3cd8a958f1a1b723d9c0b3055110d63d98c4d086a2fdc476c0411f6910d67e18c8f13f632443d9820f193e10d430288ed152a2e7c5d08c99a21e2c2e157900891db27ec7e18c8f041e327c64884350c0a23b41c0848291db27ec476805b1f86323c64887b3189a0824644820f193e181417080490336137c0928c9b08e62c2c25c8afa91db23fc47184b919361ede0c284df222910d67e18c8f13f6082464487b3189a01241018c8b19220b24637911d192616fc2e88c99086a04e409288c90f6e235c0cd844711d93f0e3d98c4d1f8601047ef4fc397ee3f0c3788fc30ba6171c896832b05ad44b67e185d30b8e44b4895c32b05a93f0e4fd8fc3209644ac89685d30b8e0b546458207193e1814170512d85923242895d04b224243f2894c0e30551449e38986ef0ce53f0e82587b3189a27ec2df85d101c6447c64590fd03fe03d464480491f8544961be8362a243038c88fc27705514476162904b223d42be03c80d9048e42ba82cd04b191d23d60218fb48f6b1dec37a47b399221ecc3da8bf68f6723d43d989fb05c2408c09a813b18de326416486051916081c64f50238c2223fc445889b05f607aa47ac7b313f632443da8bf703fe322c16282c9192631bc09a87b791fe222c17d889a8f6b041c2df85d10f6a10e488d47b58c4a05bc84d90408f6744845fb8c9113f61ecc3da8c890656323c0fe820b1916327c1648c6f026e037464c838d871a01b23dad121223a2fda3d9d12117ee1ecc64587b5223a32223dac9fb03aa07f447a8c8f20463f7a3d9c7b511161edc3d988ff22422fdc648810713f60b241628c6f192605e482c82ff0d0e1d9435e911d191207340e8821d191a448e0df827d0451447688e8fb4a24332444fd88fd026a31bc164832b223f322c1018c8ea23b041c31285bf0ba2011c21c816f2237446c085811112b9446e464811310c544662fc91178c3e1de43c6878a8d6b1dac35a511587d2132a889c5a3190d44462098465093a405232cc6590e35443e2f185f8a21b060c825903320be008c00b905503c101be0378cc6a2171e34395510986fa101a883c139026e2fc23bdc77d0ef5441633e80aea207324c8708c7ca203) (ReplayFast.packedGroup 6 0x351c0688d331a9e40a40bb8073009a45f467e8cef04da02bc87dc6790cf61dd43b286ab0dd631c487d8d2f22ef412c63d4c7184da049c6688c711a5e45dc1864c7184da05dc6384cfd809a01f4891822919a2009c0d581b904e232d405781ff006219d48a987850a3233f28bec48d1a8e03446998d4f205205dc0398127009a414c677826d015e19e43ba86ab22d645f4186917719a20b1468d5177809a40dc1018d1b063a34128b5c48d21f7353c172863b1569414e05e8d33091a353c814817700e60134891822919a206ac0dc8271196a02bc0ff90529a673f6c8bb8d3300e601346a5918307c2461412f827b050a0a1c1408d0f19b634d467a80cf0362080c0ba916b073243ea8b5c3e1009a45aa8c2d05d230745dc6a58073009a354406883cf2282030c12f827b050a0a1c1408d0f19b634d467a8203036205d48b5517b863a3492616c04d224608a466d81b904de30b465d5177a28212340bb8d3300e63f6c8bb5179819e032461d517785020a1413d825f018601346778d0519a2033c10181b10b3a14648a984bb156918de31b80aea2d743e48a95163a09634126afc6250c4601f41128229018a06e46af514187d6168a6a4c0e9026534ce0a28d3322820a1c6a48d34a283352469a90431a4934ce6999141050e45f28a0d1411a66123469782872086346a8b0d04b1a1d352603982e519ea01f489182811a9208a466d8d4b035606e41378cbb03fe458482e8d50a2c3013406883cf22a614641f585a6a2830f9c2d150bf81ae0312699c48d028a01cc172917b00fa448c1408229035606e46a4905d1a65357e06d825c9a9301f41408229004e0f9c1d54d33809a351c6688cb507d603441e8826f03fe169c28c915298fb0a042d14c2d815e07fc01886378cf219840304127817e03040bf8637019203440938c2f192e0efc2d1916a824f030405f8183030a3f6c61685a3024e31f469a8d4b1ac60b9434a4c7d824e30b47ed818318fa2a845528d330c7645e2699cc2d18fa2a9405f80c10c6e03442d18181190e3554548843d096a357c2728a9c98fb049c05f80c10b4630b47ed818303020b9463e8d3b1a5e15bc6a490bf1a6535260c180c10c6e034409382e5228234c2093c0bf0182049c31b80d10b4630b40c28183030210646758c7519ea33ec678863b171210f4679837b15fe0d8c2978ced06e633e2616c637019203440608fdb030a060c0c08127083202fc8be917b185a0b942d1918322c2352c31d91631a9210f454d5163818218dc0688fdb22c245046a35161830a02fc06081270c6e032406885a3230610648bd818322fa0b940c08c2d091a15bc8b08d590272222a8b0c63701a206146a880c1228302cc8a44c8189ca102a616d185185a0efc6404637824e030405f86371fb644fc8b5463782fe049c20c907502e2030405f804d0c6e06040c181852302450405786770cf61e1c3b286930d721c14399913f22c205248c39176a2c33f6c308918b23124584077814d05ca0b9c69a8d2f0ade0e8c1d08bbf00220cdc19c84ad0c6a458c10e5189990e462469d518b8c2233ac5678c7519ea33ec31d843f177d462607782e50299461e0a4814b01de0b9463e516198fa31fc1cd83a2956318ec89e467f8cfe02ba31bc17f024e106483a8171018202fc0268181030606148be918122f6450417280af0cee19ec3c387650d261ae438286eb228e3f6c8c191850c6e03bc0a3463785ca087c8b08d4a843f128417286110ade123c1cd81b39562087c110839f0c6e06ca8c2cc83091a31fa8c1cd63091a407a8c0d18104d609b489f8d3aa3031064675913f227145fe56783d719f545d689c9174a283030405f85a320524504889517d9a6a3f6c2468d2ea2f72b3c2468cf4a2f315bc697517781de31d28bacceb04da34ea8b9cfad05ad45c6059916f817e0a9a8b6cc8318ce311c0778159028d45ae093841902fe45a60a89167835232821d1c56f074544e61359138a2cb0b1469241b58cc21c420d9c1b50366458e2c28f90873709ac172800f002205341cd8220a2c318ec183456b815e159633d87650dd60c1a220c22d142510fe31d80ef091a15ac2b2814d0292130426182e3094e110421f8f90a2bf19d4057515da2860994675515b87aa42128acc5271a25455e1ea91519fb634ba8a7d14f04e209cc666514f99c609bc69d514b83fe07b2889cfdb1a9533f632e914a98e318ec637c2e5060d1a562b78aa0824f06048a8812702fe05c405f80b9009a31bc6398c8300e6453c34a911318ea08a401381b918e207fc8a38c8704e2455c8a980cf019233f463b51578182455628c8364a2a740e40f75113824e030405f9113024e4544641817f18de02fc7ed8c7f091a15bc5df863b216e31f28a8c5d30b8e06440c782dca29f02fc05c81ab036208a463a4cb199d20c04658514d8ade33aa8a5c35f06ce01823b7c78d0ede16ea8a4c4e506f6102a093c127017e174c2e390b705b90c0e1728302a28f030405f85a2a28b33ec1808cbea28709ac1308cfea283030405f83d71ac644fe29b85a6a27b15bc6a54165805a00bc61a816518a544ee026803306e6017a89cc27319f544de0b880b3017e18ec182830f055144d606080bf226714a42d34fc1809a41f439a86af03da00340028fc0a0fb0134332868920f940a61ec9028a2631d94375512d817e))) (q (q (ReplayFast.packedGroup 6 0x1022003caff009a173c2e38333000e0d9402f80610a76156402a8bc481e705d4039804d015e19dc3c387050d721a4c0a08d550c9e407c07382e503620e6c1ce87fb0296086c1d6808302ae08ac04e8c4a81e32a940a5814d073a15a42b88639095a03cc0788f90a327030c2e985c71f5a0b52658c7870e0930b661681271962133a8c8c07d04ea03128c7c07f075132c61f48c2d828201cc0268c2d230a32c469a81771fb634bc490914f0a3e02bc33b87870e0a463c8cb518587a20f3c8894cb1985a05040938921229e32c466d8ce30c762a9442082e5198609d4695c0e3018932c67ed807302ea013405786770f0e1c140a08cb11a5646441728aa5230a05d403981410cee1e1c34982e5029a03a409381332311464633d87650e6619dc3c3870502ea050403991930c9d34ae1b3833306b932c67ed86770f0e1c143498175028201cc658919105ca2a940a581571a5646161d191949a57049c8c28d2aa3233f6c33b87870e0a0504039864f23164642658c6770f0e1a4c33a87850cba05d40a08073024e0134003800f00c205340a481ff05ca055c658918581c646128ccc04d015e19d43c2865d00c200148a94c2d828201cc0268611017a030c1e68c2d1a6a05dc7ed83eb1a5e453c28f80af0cea19dc3c287870cd21a4c35c8705232e001c0078011066e0ce40a6919919d60b9c2b78bbf043a0e8431a858507623e428ccc21f044a310411583b50111465e1d1839d19d60ed410f8c40a31f3f6c697918d866a34b2616c3cd028201cc093804d02ea0fac8a780af0cee19ec3c387650e0a1ccc7ed918d185a45f48c7919305ca0e8c55291958c76352a8c9c3ef0c46464431d84c107e20e7459a8acf043e0f1a8c8cd4b19ea0e7410f83b5188d463e026814107d60f340398175229e02bc093867b0eca1ccc8c68c2d06ce19e43ba86ab066600441b0851903e545f633b87870d721a4c0ba8073203e193c1cd917ca31b05d41e68cdb19c618ec8c3c4c109a244aa616cfdb0cee1e1c3828141230e45f4616918b8c762f0a616c175079a030c05e814100e630b28bec6770f0e1c141e6814100e645f480f4c2d985a352c1d18cf4a30f19dc3c386930cea1e1432e8175016e05040398127009a001c0078061029a05240ff82e502ae32c48c2c32b033d460e661821f186945f61ce83af1a8945ee620821f19d544ae05b85d30b8e44ac0d35177a126147a8b5cfa71a61459606c9144875701fc1d5516393ee27ec2c78a02a2c3099c1388cc6a2b33e9c25790b2a28b09dc06251259f4e342287dcfa71a9b311410f8cf09a7733ec10f8c4a83671a4c35c8705036534ce1b683f2997701fc1d4862304ee15942b580c498e309dc2d1448f809a14648a98203040e4562244c0b701860a9a0d9c2e504d605d40398611091e12241cd856f036530fe1f689ff850a168a447c3ed124120161ef83ed1aa91ba609384ce82830504353c127147d193e33c87750d5633ec03e912319c60bdc8a7804d228a07fc0d681ec8c9b09941378cc6897b049c171c3ed099d05067ed8d3305c6358c6a58141019e03246878c47209634d410f8cf5052f15bc1728aae843f09d461f41419a660b8c6b18d4b07ae050469a821f19ea15bc14b916519b50a5e69982e31ac6087c67a8073027e0a5c687820313fe193c25e89a4852f049c13c917b0619087e093804d00fa448c13f864319b608a4186822b04e206ac0dc830f197607fc0f686a70f0a1b1c14b9160828334cc1718d6307ae01cc026817504e602bc33b87870d261ae43828141083233d42b782e5043e08840068146828334cc1718d6307ae01cc0ba804d04e602bc33b87870d72336c0a08cf50ade0b940d8822082830b8c66d8d331ac60f5c0398175009a09cc05781411a1e080c03e82730b3302bc33c87750d5640b41158227035607b20a0c07d0cee1e1c32686750f0a19a41718073009a09d461f82250452311c11581ab005a0c1c04283950282004a037c06f1995159603f85648ad703641e5456587b6039c062451f83d234ea243c4fd03c90b8e7ed82e2860f00b404442e3891a34cc814817700e6353c24382e319de0c1c697828304f2414c28f4307891a0b8c677848704be34cc6a7902902ee01cc02682e50c760c1c13b8d05019e15aa183cd33091a353c31d82e319de0b94243825f205205dc039804d19a206c42b280af009a0c1c3748775111e1aac02b81ec8acb18ec17281770ac90b8e699902900e605dc243825f009a123413a8d05019e02ec8918cd11a9e09fc697863b01860b8c2cc85190a3644946a64599815e19f439a87670b35121e1718d33091a353c814817700e6049c026848719de09b42cc88051a5e414c05786790cf61dd43b286ab0dd645dc6385053819e458a402ccef05ca18ec4028d1b81ca03122cccd33091a353c2438cef04da40a40bb8073009a02dc2cc80af019e3414154832b1a351666699848d1a9e121c87d8cee891702dc15444879a6612346a7902902ee01cc243905319f9121e06780c91a0a30fc62142e39a6612346a78487091640a40bb80731a8e03448be82e319de45ac697828304f2147e6688d050a3b080c32742e3a05201cc0bb8d4701a2013412f80af0cfa1cd43b380bb1a9e184413f912304ea34bc6688d050c76080c2cc8ab50b3640b4171851f0a3a15fc7c8517d891a) (ReplayFast.packedGroup 6 0x34bc8c683a2876705048a782e515423f6c1d990e719c50ece02690f881e710fc8278073009a32948a780af0cea1e1432e8c71000e050409383b31a6203cc6668ceb1fb6357c1018d2f016a1a9c69680331a351a9e05786770f0e1c142e785c70a3214ec8a9837d0f990ece65281410766338c35391a0876710fc8278073009a32948a78c710282080c41a83b319fa42b4061851918e2080c039804d015e19d43c2865d22ea346e030836706c50ece652843f000e0504093828919f63e9435383b30c76210468d48359aaa42b428c883499fb01f46388cfd0451329621f904f000e01cc1f58f91228642c4652916119993296039804d015e19dc3c386b90d260fac638800702820b943fd814d029600340ab821b045608bc116914d194942c621f904f00e6001c7c8914307d6458466a4f9187d63e4463e8cea9f233e4421f904f07d631c41328c7d159e330c85e836700e6013405786770f0e1c141f580070282168c2ce80b5091e1f3620380110f99413e0ba916b0c9d329661a90b11949407e1d684069f2331c421f8cd519e234c4137807d050208a40ba8cfd8356467a638c43f000e05040938d0918e233f468a8c7b198e422c1ee8d4519ce15bc4f282071a260df457d805b11c5351613f8d5e99fb31c417b843f000e34242c683e122ed31c621f80071a1245f41ee8cff1a2a05048ca443f887e0f4c1e79185097a407a21fc0070282447421f8c7b18e2279c037c20300dd31c6003911d087e31ec0f4833700e6049c0268cc718e202bc0bb8cbb947e343a638c04d0cf21dd43558c7119ce01f413f8229209e06ac8a54c719fb634140a08cba887f44740a08127087e33f420c8f9118e218d68c5863498e3447467e841902823e4409f8c7099fb10fc0938cfd223a453c8cb814100e601346a2851f199a3e4441a820300fa14648169153045643c26a2d11d229e01cc02680af0cea1e143639197028235148c58bc315460bec14e82030d4e336a6a2d11d229e01cc02680af0cea1e1432e919719c6080c8ba806106da35128bac005233d10fe88e8141233a10648ba8f9102ea10fa7c8c51f19d63f6c7c8443f80e60134057867b0eca1ccc33b87870d26106405b911d028204fc09383e9076610fc638519d87d2193c0a0911d232e3f6c8a780c3017a01cc026919d0a3e33346978203177640b42b7822b044a33aa8cec141223a0fa406180bd233a08a40d5919f19c646868c58cdaa33f01cc02680af0cf21dd4355820303d9467688e8141027e0ecc8c58c719a2e31c28cbc007223a050467f8d15232e46563749194a33718ec2cd5197800e05041f49195a316343a88ed11d23270fac849511da23a46061f589fea23b049c1f58cfd22fa0fac0038073223a333463e826322c233aa88ed17d04ca44748be83eb0b3a168c14090bd0a4e0ddc67c517d800e01cc67f817507d631f44ff8ce7198e19348b0c1b1229b123c2ce511d85ca31c287cc203206d42f60398cc3040643e48cc4f919a5e32ee2b78bba98e30504551483597862eec2c78bb88d2b33fc87a8d14866f453c8b081e8800f05040938007083209dc19b83cd0d2a168c65d851f07ae31c407380c51082164c41a4cbba05205040939159076531c665d8d468d2b0f341e983cf13fe407a19bd04b066e001c13b84190282049c7d285a318e21a547c890bc98e334c428f80e70aca31c406250bd99f633ac678863b01ce21040624fa587d20fac7d290bd01e60ecc87ac2e50c762a9285ec3eb07ba35527d2c3dd19e13e461728aa50ff618ec06280e71aa90ce61f683e11aa10cde0938339066e412c67ec4cf0c9d0cde8258339000e049c19b89ff0d2a28fc69a4c718ae234ba34ac4190282049c31ac4cf076733d46b18fdb05ca1a546a5433780e6013419c800704ee460405786770f0e1c1420c81410c220ecc31a8ceb0a3e3f6c19b8d2e8c6b0ce400382770832050409f812701c603143fd88410c76345a1d9c33918e2001a19cd04b06710ec65528a9d096a2a4219cc33907d2193a19cc00708320fac8ba814100e6013430880af0cee1e1c3828cfd19d6147c7ed83e91a5e34d419bc56f232e2a845df83a1066e0ce4173863507620ecc7c84cfd800e10641f5917500e60134057867b0eca1ccc33b87870d2602dc0a0812722fa10fc5588c2d85ca2a8a558c3e919e910fe20c80730c2218ec5528bbf09820b942688acf087e31d409981a101d242f2327c17502ee34d2003d04b000d15a61349036800f001c2b483cd124218e67ed90f48ad330b40038d31024e15a47d28d348ad330b40038d3101ce33340a08073024e013430881770ad224848a7851f015e19dc3c386930d721c147ed8d2f0ae2031413a8ceb036215bc1d18aa1177e08741d0800f066e0ce417386350b0a05242568f908ae301f48a688348ad330b400380f387ba34c2003c127000e0f3426780f32052358c1eb911281e70f3449040078d4e30b40a08127232624840038cdb19aa338c31d80e7154a210406282e52239001e0ba8073009a30b48c98921229e02bc33d87650e6619dc3c387050cea1e1432e81411fb603cc00382e515422ac455240079fb605d4039812700aa001c567827519f901566a88cf501ce4642003c17512420504093863b1082130426880e3018a09d4678800706ce102a003c4d1028201cc003839d075a)) (q (ReplayFast.packedGroup 6 0x318c10183a9826a3f020d4c007024e133c00740ad824e417c8bc406f80f6049c0aa80f721c2339c62a8c7500de330a04ed14322ba339a037c1350ca901560038151013a01bc28f80550ade454202ac06f00aa09d4675406f813a049c311806f07fe106413b80ad03520ec41f7807f075215ac8a243ff9fb602742e985c70cfa0ffa095c07b024e055407b80e921c2001c0a8804d00ee0f5c2b78c5518ea04d409586870eca19ec05780c920be30da0a0c007001e01ec093815501ee03a4870804d19f6358c31c807520521a1c3b2867b028202ba1ffc007024e328464583b1060228fc6448c9b03fe18ec5014141819205021d8c00722d101be1ff806f0186027420c81a921c2174c2e383b08353001c0a88127192e32842b281a880df001c1ff8695001e030c05e809d024e453c35590e102aa008c07480f704523f6c02b83dd00dd1aae1ee8c968d2b030c05e800702a2049c1ef880507ca325c6a381550ade008c1148cf08cfb438416e43ff818602f404e8007024e0fa40078695083244e41ff90e102aa008c07b81fb0a32106489c8007001e03441e68151009a14bc1ac86ab00ea02bc33a867d0f0a1cd432e87670d9215bc8cd91128d9303440268c8718da359c017813506ee017a355ccfb19ea33e431d8377161d1a5600383e9001e02748a780d1018602f409383ff21c2055401180e901ee08a47ed8057879a001c0a8804d00ae01d405786790eea1a1431c856f18fe43946314639809a321c8728c6c80af0f3406180bd009a014c02b8077015e41c487543ff81a20f3406180bd000e05440268ca11fb606a464a8301043e089403b8c89185e08ac0578031076a428404443b1818645ca19cc179190e31fc19bc56f18e9052e05790050ce9050682f8c4a81e709bc66140ad80f634aa04ec27b228101be003812701920344622905f192d0166071914480ab001c0938c9319d601ec02a4057800e049c64a8cef00ab42440aa400f82f205f464190e11935001e0938141000e031c06780d1001e01548bc8d0900f20efc829805703d231ec66383dd1a8a339c2b789e500b2081c04e8afa80af0a1c8644055a096003e00380d1019e05040378055001e449434a8d0e801f01540938141000e033c06480d100de02b400782770aca03cc28f8d2f0ade27940a0800700aa01bc079851f01a2049c0078277019e032405685651a5e15bc02b88e281e7049c0a08007019e0324068806f015a003c13b856500aa031c1728aa10ff645141ef80f321ea44f2079c1270282001c06780c901a201bc05680c7001e1fec8a283df1ac6268c003814100b229b41ff83b0801f01540a08007019e0324068806f015a003c620851f199a0efc697856f13ca0154037851f0282001c06780c901a202b462083bf1a5e15bc02c820715f60df469c400f8282003c02ac141000e033c06480d100de02b402a9179224a33fc68a8ce700f2343c891863b198e27a400380cf02820164103809d15fd01560a08007019203440378d3b21f645ec02a841919ea18ec474805713d1015600380c92306034487d806f1a76049c0a080cf015a031c07980550c762104062827513d2001c0a08059040e2bfc1be8cf881e7050400380cf0192034403783dd015b34246988d551a9a0b94550856f066d02761be8d1280df02741f08921000e033c093814101a201bc0078cfe813b001c06880c9019e05046848d311a9a003e17289a3000e050402b8886800f05040938007001e0f34056809d0c7207a463d80f30672438c6a2917f0406052a31cc09d001e0f34849443f9a0a0f54687409d801e050404e843f20520ce431c82e515422a942c9901c8c73003c31c843f801e10fc31ac2850d9110fe00783cd024e10fc8ab84bd899e34d221fc43f1f4e18d40a0809d05ca12f466d8203134518d600784bd218a080c04e82e50282268a2b8c22f141910fe007843f024e3f6c6a383d5216512f6003800f024e422c1ea8cba813b003c21f8127013a40a419c901d07ae45648894339801e10fc6aa83d7066f3f6c6a340f3a11a345204ec00f013a2b3c1ea84bd19e902761e68c7c80df342467382811abd003e003814118e2003c07981e918f60cdc04e806f0297013402989a313d227942c782150ade41ca04ec007001e03cc63d833703d231c421f814100e604fc093804d013a052c6a28cc3040627a44f2858f159e429c83690ac8297003c21f8c7107ba0276678827f013903ce0078287087e03cc82e918119a903ce63880f304c2003c143843f00e6013410190370d5e1cd433e80af02ee0ce42d140f398e210fc007828721ae0276093830d061e0134678807d2246190c1148cd5045606ac10182631fad003e638843f000e0504039804d209e03cc20c915d015e19dc3c386930d721c140a58635185a34c428f8fdb1a5e15c42b783a30742003c00883ad029208740ab822b045e310406d809c8c6b052c21f80f3083205040938cfb19d63e9431a46a786fa0ece2978362829710fc8278073009a31c400380f30832457405786770f0e1ae434986a702960ecc698414b850a10fc0a0807305ca1fec0a6814b001a03b40ab821b045608bc116905d18ca311465b89ff009202dc04b46a7883233c41d9c3e113fd03ce21f904f18e20504039804d194a453c05786770cf21e1c3ba87050d5603cc1d9851f1fb6) (ReplayFast.packedGroup 6 0xf1c14882e5043e0ec46848d51045e1234506421f8c4a188c12c8c3b188e123410f8a0c87630ed45048a73045e123468742918c4a188c12c8ce7186e33d4678848d076a288c10fc8f5186106a6326817500e6001c5ff8c191806301c02880d3079e0b940d880af0cee1e1c34986b9043608ac117822d17de2fec03c80472056035c5f8809701da055c0a340f18ba6171c0c082dc80af171c2e982dd0302015c003829117ed015e02b80070522303a02bc0730352015c03e8275044a08ac10f830102ea0ea4148800701e230521d4c0e707ba0312148c05700fa09d4148822881e3001c61383d717fe0144078433981ce0cde1ef80c48523037c07941a980ae0fac13a85a281e7006403340f1800e2ffc60c8bfb17de09bc01b83b5019a3f0c044405780ae03c40a88a3f0c9d03c60788c93111e003a078c88f0c9d015e2e985c705ba015c078815101e605020b2c1271f7d05468b384348283001c6078c15184e0b942b78aa1147e1322093d09b1f6903ce4cb813281e3038c13d85d30b8e3eac16a40a98e0a1ae4349848d000e18445ff8c0f03620b941cd80f10441015e02b9075000e300c6778c8d1986037c02880f319f60f5c093812b015e02a40038c0301be18847da806d21360dfc1c184e91f6d04ae33d87650e66431c0038c0319de33ec1eb8c8d19d618ec24684c1098623a426884531f6e33cc1c1909c824f001c6018cef19f60f5c661805100ae049c057812b01533e9c0548cf08257001c60180df19de188467a848d07ba3e940668c37007e01a41c184e92255049e67d8ceb0cf61d943998ab107ae18ec246918681e7001c60180df04f60fac056c0c5003a04ca054c0cd186e01be01f904080af015c13582691999015e0798cea80ab09ec1544053843600340d8814d19a2123466d400780aa412c0298007015a0152029c055000e049c20c805700de417c82a8053014e44346184053800e01540378c7b024e015c03d8283208e0c340cb80c507da0b440298c7702f6343a02bc055000e0b4420c805320ee30fc1d840079fb6015409380a900f60554011908f015201ec0938155002e008c02b8055000e0544095848f20be415405381e1186104ae02a90e1050e42da054c05700a602840548055000e049c0268c8b191e080c095807d0c8609fc114822b061a06ac830412b80aa464c1d840ad825631ea029cfdb00aa014c0378c7b23260152037d04b00a9014e02a85d30b8e014c03790e1015a1e5c18e82d880df033c02a800720b1014e02a805304be01bc87090b680df0154093825f061a001c64582630de2323a029c055024e050403d81550046423c037805700aa001c0a8804d00a605940f4848f07ae438c2c88593159e080c4d582152145059603783cd21260152037c14100aa059413f806f00ea01dc677406f800e054402b80550282059413f8287091e07a402680af0cea1e1432e806f0ade14746684165a1c242dc02a414180ae015417b8007191e32546458141079a0f5c8bb41418406001c64a807700aa013405782910cf2192c646405780aa001c09385d30b8e09e4186831d22020b6202ac05722a2001c02b9103192601ec093815501ee318409a80e900aa02b40a8807702ca333420c8ceb013a15bc28f8635028205ec61f8d34828301340a080ae82cb01dc00380572206324c03d812702aa03dc6308135208e055c02a80ad21b633fc32a865f0f0e19ac0b2817b1a6a45ac82f8c41076a021a0b2c05500ae33fc0039103192601ec093815501ee318409a80ad0caa19743c2867504c601dc02680af079a0f5425e412b87ce27fa02bcfdb000e05440d4805708320ec487083390352015c20c83b100f6049c0aa80f701d2015405690e1227201340958c7f18c633bc09a8075028202bc1e69029099e352a0a0c04d20cd04ae0d4805708320ec403d812702aa03dc074802500aa02b4870800702a2123c89c804d00ee04ac05783cd07aa0f5c81a412b800e054420c8337009a014c33c87750d0a04ac2b790ea825719d43c2865d009a31b4017813500ba017c10783671ace14bc1b04057800e049c2cc80550352453c2b5807b024e055407b80ad21c2015c1ff908a80af06a48a780550ad601ec87080ad024e055401180e901ee015c095814107aa0f5c1e7901d1aa90506879822b00ee01ec093815501ee03a48238157015a438402680af0cea19e43c287750cd219743428141075205946398c53010a04d461a805d048242e21d4c077075105060268c7721ca316a095c12b0dd205022b5c007024e32841d88c8f192a322c03b83d70ad6166651f800e8ad7080c067807d009a166219bc337190d123e6828ce70ade34521d4c22b040601348164057818608a402b41a987d627fc1f581a907d6049c26783a8887f26344c582fb133d0ea602a83eb0ad601ec8708127015a055407b85a305020094326804d0752331c661816518e6314c66d807506ca04d48628527015e337c33a820f20890ea602a83eb0ad601ec8708127015a055407b85a305020094326843f040618e41b2848f18fe0ea4631448f836201d40268519091e425c1ea86af1906319c39a813520f910fe02a8d0500ee10fc1b2463998aa0ea463a443f99ce10fc0d8848e8ad719340038127192a322c267800718fa32340d88077191e033c0078c9b22b645321ffccd118fe)))) (q (q (q (ReplayFast.packedGroup 6 0x12f60038c188977001c60a448f800e304a220c007180d10fe0038c0287ff001c5ff43c7800e2fca1d8c00717e10e8e0038bee8737001c5fb4399800e303a1c4c00718450c162c3863286071b54171c76b0d890a5e1e084e6852b07f414c42918b160f0a144c17500a2285a10fc4e50345086e0c284df034106ce26f8fba83533f4c266416581ca101a0aac1791f81054625a8a32824f412c00740f18dde1c2a057c7850d2100d603880cb046600dc042400f81e2003c03d800702fe055400b8fb5182a303c03b817f208e05840ab905f21c2001c6038bf321ba2fbc5f88265009e05e401a8127010a19ac3c3867707fe02bc60c83d51f4e307a093c007045608bc8798c0281e3003c87085d30b8e0b5c19586dc813b096c06c82a880d3001c605405783aa3e3a007c00f0832015c8c0815080af01a4007805719fe001c60780dd083233ac69786250c4623d40338cb304aa010401f909b045a3184620821b1a59015e0038c0f01ba1064312862300ad01a62e985c700d20274078816505ad03c606e85bf0b8e188403680672136068c0cf82e108f20614303838b09d1027603480dd043e0b940078419035202740ba90750c4a1884311830f066223d40338255008200fc84d828905920c0c37686eb0dce1cd43b287870d321c2435e80f11a0a318c6218c3102b22452078c17505220e6c7d380f1024e0e8c8c441278366345465f81af024d0a46172817522da123487a9188851346040074069801e10648c08007182a01a4613421f801e10640d48007180603746778ce70c4a188c47a806704aa010401f909b18aa30dc6188ced04370f240ac83b9122d06a600784190c4a188c07181a900af23d402b80e304ee0a9a0d4c0e304ee04ac154414983020312095c0070656302a078c3cf07ae355202bd03d04b5014e0218fde801f014c00781a902a2001c0958bf6801f014c64a807700ae324c645864d001e323c0038bf70c4a188c47a812b1912323412a81fd045a10fa007cc93001e323c0288c9b22b6001c5fb830f11ea32240fe821f00de30ba029c05700a634bc0788148835306141714149999a34d42468cff000e303c47a8cb303fa04ac67f8cb30c4a188c6758255045a26420a0c04300d5014e02980f1830a28fa034c007052e300a029c06900ae001c0298c151a9e352c31d812b000e305447a821a80a705040348057000e0a2407880530292307c095c0dd00fa23d4095806682930f5c32681750ba6171c246863b05ba06040b28073000e06a406b819f034e055c0b384d117e21304076873702921bbc34d41a9907a06a486e80b5015e069c33d84d10eca1ccc26040f181e20a52144c64d02ea01cc00385d30b8e309c68a8ce31ac6014424688f505ba32fc0c08fbf035a07f40ab81ed0d5e1cd434c8d490291050603480570c9a05d40398007061e050460a8cd11a0a352c47a8051205232d40fe821f00de310a10dccb51a0a18943118cef04aa0b94220414180ae0c3c034800700a605041448bff19b6123431d883d00de086a144c14101e20c3c028821b00de001c2648c1f0c7627a47c490ce84370f5c078807d0c9a05d403986250c4606a405a821b11ea09740798226843f08cc065902e8437001c60f90dd0c7602bc33d87650dd60c120a0c0f1061e19340ba8073000e309c6b188f5205205040378c4a828332fc0658233043503c603e8007180e037447a80f10257006401f8c4d044d03c60038067180d014e02b8069000e0a541c480f102562ffc6618cdb0522087c02990f48257015c034829507120f5c09580d700f201a402b8289018a0e640a082e50ade0a440298aa08733001c60183dd052104ae0288057052a01a4326817500e6001c87e821f186e300c06580dd05220f7409580ae8713001c3128623184e33ec68b8d6311ea123412a8cbf045a283214ac007180e339c24782908437338c65f805103fa40ba0d4c07d0c4a188c8288224824f0b9403986b90366086c1178c4a80d3049c03482811331049e311862500ae01a403e8281044a08a40dc825d01ae02a61f580c480d3451c02b864d02ea01cc0038069182a3344677805103620b940378cef1a0a18943118259188608bc0658a0d0436284c35c87870cee02bc25d8d4b1f4e351c1e38a09077634f2034c05703523e9c093848f043e01bc0544053807e123c17280e51f4e19340ba8073091a336c02880530f0e19dc35486e7071202bc1cc829505ca0394533839714be430c03443998c9a12f21c4c03f07123e9c6ac85bf0ba20e641bf90bb1a8210e463384291511014e03986930d720ec402940a985ca3e9c02b864d02ea01cc0038bff0992307c02883d501521e1c33b86a90dce02bc25e8a65052b0a5481b44bd82ea0c3c181421f85ca015c326817500e618943118259097a087c11780cb141a1f74507848d0732336c05781b1222912f600384c90ae22fba247c2e51f4e001c31286230ba2301c687848d11ea09546568a0d046230ec01f902b0712406462d8d031a1a10a454241279f4e19340ba80071806339c6618cf500a20f54246806f000e300c7d38cf501ca01cc61b80cb015e19ec3b28733024e068426884e5097e33cc21e8c75026600947d044358cf602ba0d4c05703520b8c14843ff879e4362148c06f05210ec6115909f2056055c63380ed028d0a46312862304b2) (ReplayFast.packedGroup 6 0x204a64bc2b9192b1b143c185fa8fcf15f43f34c6d80f201f412c82530b1231b2649c4732031323e2838c8d8d321b521cacfeb21ed0e4e1c98395209906f60de90f6991713bc28348138afe204a644c45f190f104c2164c83882211342164c7f885a31f615c8c778d8a1c7263ac015003e0782639c7b304b531c612c80bb01620aa2636c015003e079a3ecc54b0fb1319e1578ff2948300b402f8a41060d319632c842c98c702ec05882a698c3104c504ca090ca9316e57d842a98ab09f40df81fa937709dc81049b593a226ec1a489b498a7435417441c5838a071c2ed42a381c60cac1514c4f841e3bf2626c5e90c7d312e07181830189311619582a49883038c0c280c4987f0fac1b14c3b87ba101a61acf1704ea3c9a243c22b090d0b9e30c82e70edd30c66948776985f3e342fc4c2d876a0ebc70b4c279c3a04e47034c2381ca035c70d471b8ade1c6a60fc48d07393076024812098331af433b473f80761cfa340c07d04fe031208ac3710852045402f40eb81d603bc70441158d02045260ac3c10811051e3798312814705cc0a380a30259304e2f985da813f14542c38589013d303e06180b703f600640354bf187c62fc2155c0d901350a9615580b50549302e7f586f4980f3e0c31e4c0389da141a5ffc411088e10b25fdc4d90f3b1af43ce4bf78c8e18ca092c5e32221047e0928017023d2fce1f685a497e30cec1af475d8dca1d725f7c0db01352bee3558676959f12cc558c49b09b129b62bd888e893312e424c4a6785f60bb2532c64909d128ce2ea850e943f1b7c7f590fe942f112c80a4a138e2e12d439d84d6892b12cc24a4a0d8f0217ea504c719085927fe2f185fa93d309fc18649e586a219e438743058bbe0c124d1c1190871266627b84f5005120f6253883c900b1274402415f8226057a4cbc6a70cd5264630f85a90bf5248688b85f685df0abc17749158372088a447c07700ea20d2420d1170bf520f6039807102b920d62778574900b104c24b47e580f242fa3eec01703c11f3631883c28ae301240f340af81ca02ba263c3e902fe15c40cc84c6866f061407283368f67177c0f347998066033c107837300c11e5e2c583c88f2b05e48744793819a00e41dd8088825f10f4097479181ce0a9a29ac02501f203ec1b285318a6214d42ed42cda25a067a161c2c3059a0cfe19f833d0bb51e3e50f81ee85130a2481f81ec8f171e2c3c6c32f065218ca3c5c16b09ce0aa415580c3012a10223c3c3dd06bd1ba6374872d09211e161c1806a8efb039c15446eb8dd6008c08d4775864a18ca3b9c02d06da0eec02f87719482021a3b6c49b0ca9069605f819e815f13840d2400d85ca09ac05786b705b6003411042db85ca05d40a3424b84960b6a3b5c31d04f20aa23b2c1910ec91da6099802506b91d9e1f483648b2f098c28d85968ecb0a1c7de475f87d20d8a3acc3e906b91d5e15782e88ea70eec043474987ba0d723a3c0d7033d0b6e06b82da84a318142b1424f84a2093c3194321864218ca3a0c2630a363f640f7473f8852045239bc66100c11cd602180668e670f741b24257850e02a2129c2570c62094a397c37f02811c9e143830c8e4b3f1c28547238c3e1b64189472187a60fd238dc261045a06bc860821c8e270104033470b8cee1af426b470581ea04ca381c38106c50b6e2058297080d0b4e16985cd05b51bf602891528df70144856465b8c26196a37cc0750fc91bc60688d328ddf01c462746ed8c263e1a183c071060d132600384c88dd701240f04061809a018202ec04d00b9018e026806280bf013402f4065809a01922bbc6150aed15d630a85748ae718542b944998c2e126224ac6170929124630b8490828f01cc0a341ed80a207b2044c0710111087603a821c829b01cc0a6408580e202121cfc077073d07ce02881f283df01440f741f180a207c2097c04f025d04b6027812c873b01dc1ce43a180ee0e82043c071010d088603a82208c7b184c31e42e98c320ba224bc617092d124e30b849285df186417742ed8c320bb2175c61905d518fe309863e8dd31df43b846e78efa1c82372c77d0e8d19d63c686748d831e3436040138eea004a352c7750d491b763c2915e8db71e1438146d98df61be2364c6fb0dc91b1637d86d88d471bec35146bd8e821cfa35cc7410e5d1abe3a087228d571d0438d46a18e821a82353c76b0ebd1a6e3b587528d331dac3a446518f32194234ac6ef0ed11a4e37787588d231bbc39346878dde1c4a342c7350ecd19f639a87568cf71d9439246798f0e1bf230fc7950c3d19de3c9861e8ceb1e2c30f466b8f22187a32ac78f0c3d16ee3b985ba8ca31db42dd40138ca2004a2b4c0510ad11936077804f2075192e1ee86a68c83185c3d946398c26190231ac5ef202d183e03e8fe88c1b1774307460b8bba3ee2304c0e11f3d181e0728fb0813f01e404f409b80f2026a288c5df0a210e9e03f83a6845301f4114422380fa088a112c07d0449089e03e82268b7f1774303409980f2026204bc079012d143e2ef850e8a2f177c28b45138bbe144a28ac5df0a2910ee2f0843a886f178421b44398bc210e22ccc5dd0c11164e2ee860c8b231774305457180f63dfa0a7c07b029d054e03d81528ad701f436d451f86763f1228ec0431f5d133e0708fb28987001c61344c1800e307a25fc0071839)) (q (ReplayFast.packedGroup 6 0x44ae24d890ca24b17942f38b9aa247448c15d5047908219542d7904693d707444f55123820e10e2647cc8f05794476256890ea22f445c59f84ad12f9445e25284a712a944560248438a22707546574c2f8af630bc66d4ca18d323f5a3a5ccdb19421d2a4c6c1d703aa2632595c49d09522caa888c1110859443608890669ef31b147bc4c5b8b020d3462d46e58dca1bd2881c58f0bd218f2594c49d0952128c594510188962e4287ec111211943ee06b8096a1f331f4218499f83aa267a87ac4b50c791d3e2a184550e9e17ea879c4f10b1e1482878cc8d057943ae2f982d8a1cb439433b50e798160af2872c6ab1905438e63e8c829e2f3c5c30f50dd808e026255ecabd095a24da86dc74b0e9a1b1435590db057542362d6908c92d7178c2f3896aa1b716e42174acd8bce2b3286cc1d51805431e36b86c50d56187c2d8842ea05340a42174d3d896a34f45ff50c5896a32927e3c61509de15ec7e38506a1870cac0338068a1830f6c20550bf816e0eaa833d0670bf542f67bd9018a00f045c014479da00e17f2248c4b90921196e2f584b90cb5135e3ce84d6a1730eac1ed83caa16f00941d54bf785e22fda859cd590a2d40562f39014a163008c012822901860eaa848c0bf01824242856c10721fd0bbe09f82eea14f009400d8120a14b041c15c50a388060312850c5dd0c8a18ca84fc111222120d62bd8834a13b0b846575097820e04fc0b7434386860eaa3b7c61509e217943b790749feb3fd43ab4c678c32319a7f7c2fb221e3fbc3ab50958d561d2a0e3c1c703721442848c229004e0eaa7fbcff70c7d423e0e58514a11b17ec845c7790da21c5c81a50858b7210b283ec0e5081541de3099040a0eb1de42fc4f7f8aaa3dfa57dcafb085d41ce2c78b06a0e3163c5e5506d8b1e2dda433c1130222219a81bc45f206d419e6a88778a0c3044c088885a8297034c0a540578a96015a82fc01b03cd285e2088a16a0bb0a8412e4bf78bba2fda82cc0bf034d103620685fca0a70bbc7fa90f6986330c42fd457789e2163c2bb505185f62a5a827c53b0ab20d7250bc5e7142d41360ef8514a08f3fac15c504582fe0312820c6750ef2443a666c6130cea1de4666503f84ea0aa281ec431207731dc15e503788b6111c4515035885a40a62dc82b8a03b184c2f18840a02f445c2fe501588a22102679c0d119e531ce3168c7298df09ac637428984de0a2229ac3eb0a691d061028740811300dc0444cff894633fa644c49d191105360bb814c825f05ec0974c1581b630523a9c0cd0ea530ee0738c3a989709e462540a381de028a24cc4150931125624d84948ee703343b946f984d61be2377c02d0ddd3ece1e78fb28b3f062c2cf500d8316053a804c27b1f592ffe2518bfe815f0614057430781920c1a802c07300ee42127d2c153004a411c06083ab0312003a4cbc5251f491f9e2c287e6901b126c252880c911f01cc03a82ee8fd302d405b8223004e0e9a11bc23710990b8e1f68281018908de44786150af21fa4335807100ea0b8c11b81d10fad223e30a85790b12211c4cb888e9fd3041c15e4fdf88e613a2641c11119053f6623a85909faf15040e9858318053f56011801703cd07ce0d881f29f8712747e14f139e8e3d5c2b78f129f8b3f145ec8581168d3f162be857b16813f0e25584a912912f962f685e70bd62f927dfc8f711760d3446549b3869a0d2c4d94fbd835a09bc0f64fb9894240327dbc4fb00513ece19a83af0739183e0df860e9f630a9413a825a9f5f060406b90948b3f0f94265459d8b3a030c2cf4fa58b9217042e785d5038209dc0fd4f9f8342338c0cf4f9180da3f4405b86a580360d72282c5810a09076e33686a503b530660b1809888271274209842a941b306426e4155819e0552357c5e708861abc5064f8d8a1e3e1e2ea8438811308cc0444f7f89e6143a3bac32d0ee93c5e36282bc9d43179c2fd4e99a01217e2717d043001d38ae195877c9b7f06c437e4d9184d242926bacdf1077235d2643c49d190d325664a90fe9ac713bc2bd85069abf13cc2884d0d9a1a36fa6acc5630ac213cc28a4d5584de3f026a8c6d10579353e2c580950795353617d900a9a97172c2ec82dc9a931b4415b4d4783aa43da585cb0b0bf9351632b90fe9a7b1c5c39d8d3b8946136269cc3511a6b19e432f4d338be20b7c65d4d318b1218ca697c1fd03fe373a696cc8d056d34a6101813b1cb9346e6c881371af9345e2ea90189a2b19e41a74c079bba3a6409a8e748e73301c39c4d138622343e36c879e9a1b07f46e84d0998ee43fa682c20303fe3b1a681c5890a2d33fe0888bfe98e718bc6394cfd84c61bf267dc5d50bb2072267cc1ad04e207ba67ad019024133ce1f987378e6e1c4206ac03f01a933c637f870699df3f241af4ced8a5e4082675c0c1016e069a0a6c48d0299339e027817b220907ce13481f281ab0354035472983f6007c062415d8e520572671c6491fa91cce399838e99bf11dc80c4cdb89de14122d6c5ad0b5e31fa66ac1830d0133460f482870b3d33362f185f6996713cc6594cc785ea162c04a825899873ba477a856f1dfd32fe2f78cbb8c8e16623c7c78f00c132de7898e4f045e3c8265ac4ab021a320a659c5570a1d32b66568e2f075e38aa656c3b507723a82652cc1909b13286355842a993712a442048138b0a) (ReplayFast.packedGroup 6 0x129480a41c7838e08a27fbc0b520b12f960bf8a3895732f9455c4a49896a1c2a43fc2fb1fee43da11ac21504690e8e43f8a48814f110405383a29e670abc90b4f0b83a23cca552c6170c322a92761c41b08712a767618a9d093e29d253dc5850afe29ea761c49b094a29ca722c2130ead38f60c191f9034d38ce7198f0b1c8a08c47664e339c6608b41198e3c9c6738cc1178ec2a42f0bec17540a78c86029c117843e8ea700e43a952158372089a909c5d70a1d1f7601187dca4230e9427a8514a41f09fc114520d8ade0872905c3ab001d41be83782d89763175428a4b8792f62e1c25a8bb08caf195c15b52099bb63c7c1018ef8928b0a0c0fd42db81da0b6c4a28c6ea40f0bec1894f33a33e302c87b4e9d9e663d4431d8f549cf33a7473c51c78be646842ed518d805e017a682d1c71b4e341475d446788ce4632902c1d121ed480e16c92018202176a8fcc0b501660c328d0c2b32341471e90091f8a3430ad4014519d850a07ea2fdc5e30bf52e7e77c8ed703fe376a5b7d1a1233a471c5b742ed85f61b4c5cf82eca40308240fe8db8a3ff377c79082031df947262ec82d49d3b472474e42e985f60ba28e4c1351bc5237e8e488df0972234a8ddd037237523a647491fd896223728fcceeb1a0a3722892cb0f07e22d3a64dc1111a792e6e0c1830c956f2adc77582071b91196e24f865a96c3179c5934af18bce2782562c5f9221e449255cc5e517352ade102820f1b71235e2258c9a912f225c8fc84630892237244bcb61119e115c578489191ae22442318449112d235e5628ab708ae2252461c8d711852246448844d157147e657c844d115947de0eb8c8e91af112c5c248c99192112c23288d69187230c22c8b5295df2bbc8fb8463089a2bda50dcb7b120211345d1487788c211b4460487190e2286c236887690e3115422c887096b747ec8fc48c996b6116446451f9a3f22d728fdc44b08ca23628fcc45911952bbe5af88cd08ae2bba8fbc8ab0892236a8fac5e30bce2e928f9c4b91f2d47c620090190876106c8f8862902ce0f2a8f8c4e902ce08641e2515783ae455a2bac213072215d28f7cfdb078915ce2778572a3db0f9c8e845498a92152c4dc51eb8be614ea8f4cb67093e2c6a8f3cd0f0c7d4796658870ea3c717bc32284790ab216fa8f0c45108d623528efc49f1671454e8a985069f6f116447744f989f23eda8eec45911e5476e235845110ed476615e8107087530c62f18c3091a3114423588d0a3af034c1fa51bda37a1b3a8eac34d06962b9a248c3970921474e5d7849d16d9474603f80c4a0e341c45e9499f83ae267a8e7c4b11749473622f8111210b19547f987192109472e25181111e2d45668ac857f0af6292a39cc73909b105462598150a39312cc25a88d0a367128c8d950f983ae07544cd4d2d83ae322e6968c8a976b185c30a8bb4a147302c15c4fe18da21a327c2c3fb21451d2e1a6874a98fb044463e4121808a0482579c11121f122967f08af3089a22922fdc5fb1f0a18fa8e3c46915dd471607281a7018210228e1c47f0e6547061f2918ea37f0f6c8c751bd9fe2124a7f0c44908c6234a509c45b14263f828cdc01923352cbe30b8615165d46ee5ae844f15d946e61f88aec9913044463e8c88a36f13cc8dac5870a1d46ce24d8b66a1c7044487151b1816e13323cdc6750f3618f235dc3e5074d07361a38fe0835f04446444013835e004c35d81cca35f18a428b51ad977e21025b1c46521f92ca627985129627041c58a4a2f96522c4a39ec73d0bf5288651085850afa28ba510cb190afe288258ac16f01ae026a589cb15094a126c5894b15962a127c5b14c138bbe13cc6094ae195c212945754bbf8c2a2efa4c8c9910d8a0adc2d985af108146ae2d982b6a2ff45fc33a51a1a34246728d4cb790afe28c28d3c6170c2a2d928d2c5872271468e2c3801b012242e28d0c45f08c62c0a5b8cb7108d6233a8cfc28f0621467647888ab08b623328cdc0230241403e072900e82ab09bc09a8154a32f12d42598b84a32b04cc1694a3d89064062519d0190c5228ca43fc87f08a628f2473c8e708a62e1a233c46b08a2119c4515193816202e40d3518da31a11642368af2a31b229422a88d2a31701ec03c816ea00f161c27a900700f242e28c4c45108d623628c3c16f01ae069a5dec6170c2a2ef24c8c783132142e685c83c8a30b036c2054a29a30a15f42bf8a28a30b29642c28b4aa3072fa42bf8a5ca30311ac46e515da2ba15f42bf8a24a2ff2eec2bf8a42944f45fc2be857f144d45fe52b8585169145f62aa8592a2f7103c2dc90a49a27344c31f50078baa13dc27a9007087145e60e882b6a2ef103c80c51758a7645ce1f5835ca2db161c65950a5a14a10e28b5c1bb03c1124620a8490977f184c30b8bbea2d319d437983149a7b111c69e516789e614f428951618b0e14528afc4b5202145765a3858514a9456e25384a5129d45665ec858314a9411e82385a90b66325a8abd10f1a933e3c3bc85b71a91454e2d78d2ca2a3011404b514f894a126c597514d991a300a8a5c4a702b5264e0eb81d51325450e2f984fb0bb545060eb81d5133925ee25c84b3171d25c64b88bb1094225ea4b8c49b094e25c289ec05b027944e604883ca966b44e424d84a5166944e659f849f176544b677b82031bb12e262f185e71711))) (q (q (ReplayFast.packedGroup 6 0x34341498eb9051a34341498eb91b490be64c689ae85273434105820d040236da146c2051b41073e06f806c821f12ac2568b168213179c46b40bd82264a1a041c0831ade1ef2041c0bd017202c4041819f0f4a041c8c582f50fce1f4403f807900fa1e8440487bb1076205c40087eb0dea043c084849f037a0a341498723045a08cc0e782f9072638ea3d2c83b102e1eec24f884f017a15f482384591055020e3d2819b01061eec08587c6863711cc21d4083802a00743d2819b023602c403c807d003e019c0418327065631b40f08da31cca396c7078d7b041e08cc3e7408381620054033801d0f4a066c08d8d7f0fb20c6c1918c6d1cd6083c04147d980fe39c403e8e6700f6395c73682e50ff61fcc1cb87fc8f4b1e943dec7d910911e9605c80b1034e1ef40d082f300fe01e403e858904b20cbc093928510021eec41d88450f4a207a3dec7e70f5202f405c80b10342069c3de88448fa3185c30c87fa8f7b1eec179801500f611ac58990468f531ea4408849b101d1ea624f84a5105d1e961578c888deb0c548b486f50ef61ea2041c015003a046c03c87bd0fa21e943e7810b0106384a3d4c7a91026127c7c0880a90273e0441247e790261f9c51247d98fb202f2385c4b10e1502f6429853d1a6602f48c95217846208bc72e40bd817a0084429835d23c60d927cdc58b1f35428e15790a29d73081c107820d1d7135be2c392169adb13cc92a4d6b9ada4a4c6b5822d1add4a4e11782311b494a4670585011c2d4a3605e80b90999368e3f5884f042a20026b6cd6d1b4608cc6e052798552094a90dc47708753e1e7c39160a3cf18542be84ad0ce9477e30e914f8a96486a5d9cbb3094212744924bb3925212ac542497392e6129c5d9492b894a12b44954bada29e477c5d6504d8b124132889c25b01b3036404c507b89ee07748b04d1985f6479c9034c0d894e19d2460c5df11812fd61a68cda96eb03740a04b6f86da350a546c5810b55291606880cf1a0d27ae8a2853a93ab2dd40ea89d49327264c4f58a449183091c0f146718b6e0ada065c5df0bba158a042c8d9251a0214232846b019619c446688c101ba01b42ee819b05c20e1469348cd8bbe17845b481d5139d19c606e927900d9032e46c928d010a1194235813b0bba178460482e11182066c5aa4085827604dc2ee85e1119a34640888b6f021e444c18785e10bba177c5ba89d503aa49e46048bf9063e0cac606808502c63e245fa8a8d1801021660282650bbe17842ee8b7513aa07545fc81e30456055c5f680cb010a41ec338527991ea0e1465e51138bba0b8463c9253181134662ef85dd0bc2066c68c82e1085230244ea8b7511ea444a466c111119934662ee819b05c234624b0c58324f123062f088c112c211940858956a51f0df46a14b5f81a248a24b0c5dd0bc22d7c0898968919b17742f088cd02162582946c9dd0bba2e8c2ef854b172523a623288d49183178442f81131181237e46f88e911e54a2e2f982dca5130754819528789563fca942c5e11f354a0e0e98d62a5030d041d5527b820e49ea93fc5e124fb0b5416c818d240604ca93dd0ff088a1e7293cc1d70b55486e0ea85aa9ddf03740d04ebf87da486a686cebf1a1a36ca75fcebf040607fc7684ebf9d7e082477751578bc6160c8ab4fe58bce12c47f24cf1866a0e7c6788350a4ef011c5f752758b0e145a90ec07d050248728e4c5cb239149ce19580549a7300cc19a83b91a7249c60648060a4df0a041144a8d85ca2a32936c3dd06c549ae9358ed91e4207f477e526ba4d6082c1008eeaa4d73b1c1028ebaa4d30d24282526781ca13a2932c4ab0ce9498e32284750b7d41465659051174949863a4925f803601aa29fc53f24be280229fd26113e214fc4fb52618a8a152c5eb516b808645aa92fcbdb0a822f820edc54d17b500de01b823303b60222096c1fb05960702077c0ef025915c60dd8570a4bb3e941cd525b805a017a92cc4752001495e87f8a10a4ab16242874fb18b7e18a43158fb10551494e06e8181034d144627985550a21461e0c09186a4a303740d3515387c60cec1b24fa98a3633e435886930aa1352613d848b1f51265e4cb89bb0a2916ae6a485ab22a535266a485f8a49f044c255908c956312c4558524d879e0fd231ec5e50b1e18f2516ca2d10f2117443a4a2d88d61194516524b894219d2924c4ad202d491e32284790b7d49162be89c6a10305fc03d80e5210118de0268636a48701f413e80c4a01b03f48064115805e045291bd2370de5490687f8c7798ee2ffa91fc0cf00c148f62c48cb2a4771bfc1a852399a1e481a91bca9505d70abc17552358da21864157917b0ca1319663285f6a4671624918cf870a2948be29b919c98df05d4637522d812a1e5a2b9c57b0ae548ae2c5904c99b715ec66d40898196022261dc37d18750e4e03b8392a26f09cc89b507f809e41fa3c5c0db0f1534a60ff8d28a4530db4019805ea44f0a8414f80c4a44b127c32a4c7d99060abc63e52238af21952910c04100d5487e08990fe839b12a40e6521d81ca43227dccfb91fdb3fb487f4c97855e042c64b521b84f63102851d0a3240d48665f3857d1699417612e825b053e08a2045c08b20b9485e03c807f0791284e2518a1295cb0abc17d86568f6313d428747a98f52127c3d84ae195c2128c2548ae4a02b) (ReplayFast.packedGroup 6 0x8ec70d836d1c2d002611d8e1b00120f4466a40eba452385a004c23b1c36094400484b71c1a05c4097818102fe060c6b48e071c1203ac70a807304de466483f82031c261c0c70890091c4509460688cfc801333f428c823b1c3612dc706805102e20304326828906be2fc41998e191c2e01dc61680330012426431b86ff040e0d447098e2109fa0942326c4b71c4a3832144c5190512385c004c72f0476386c25b8e0d00a205c4914865d20d21b7403980091c1243a40c38e06851312dc70681710702388470b8207006618dc03b8bc8847733f46db88d70512388406080b30476165c397423b8c9a12dc70680bf0d12085c11d820313a2384211dc4b71c1a05c405f8d551f7a15a40678e0b1c1e384411d8790851312dc7068207030205fc0c18e071c123854714864d05123f3c0028663131538a606080b322921cba712c26f1b6d36fe89d8e169b6f060c70a4da3838a08a255bc377156d363e1bd926c9af7033c67ec0f31ad131be133829c93172124031464d830205fc703864d1c1112de3cf80f3096d1a4e29781fa896f12dc7118e070d2635a225bd22f036e06fc70784b7016605fc0c18e091c2a384c1729273131530261bb80d1156f0f4431b498b9c1e382c7088253045a262a4edc6a500d512de0798d69096e1c0c71189db036e48ba25bc171017e35a425b902118aa382c4ed8e0f04122adc711807504da38447038c6f0efa386c60480d102fe03ac83f44b7896e14bc7104cd5830a387a637cd691c2608241958e10840309cc10044b79ad202cc05f820f096e384a4edce0b041a44d471047038e061cbe0c08c268e07276c3978e21009a02fc0bf81850306382470f8e151c261c0c06780d11c2238ac70d470384e618ec0398171018219fc34a859b0a321c0a397c181184e1cbc70949db87b2278470f818f184d1cbe4f0872f1c1a1a4c4ed49e187a60f5c70d8e1906f6147a397c51b040e1cba46bc1811c0d1cbe138817102fe06140c18e091c3e385403981f10df61ab40679131226e3842349ce13009e02cc05f8693019e12da349c1831c2a09cc0c28e1f0c760f640bf8e0900e605c421a867f22621a542cd851918aa31bc7074597870e320225bcfab1c2109fe11d82a684af020c062868104be0a0c13c8e0f1c1a384403a81b104ae07bc0678cfd0d6209fc34a83770b2e386c2b7872f1c310b2e1388207079a0fa41ee83e30b36387c70d8e1906ee034446b84b707ed08063498e1481e704bc6448e2101ba03cc70988f500da382c1c1820b1c220cac1658fb105c103ce079879f025d03ce6448e21025e03740798e1f030a020c1f491451c22490c6c740f3840204bc079922e8403388c09786931c2a18ec7038d7b1c3a10f44f0412f9c1a322471080dd025e388c6d18e1100a601b47058367040233526d1cc891c42081406e806d11ea0d9c6d0ce0b19ab4a447d4412f9c1a32247108cd51c2208140978d8f9c1e23d47058253045a266a6bdc0dd1a1b0e0c0364cd584f603744d782a899130e147c8484986e6385a097c3eb01ba01f466a82811c2a03140a4826f030a05fc7038e1f01d604bc3448217109206b40f681fd1c264024708412f825e38741c18fd1003645ca12bc0830a36095c7114c6d81fe4802604c3cf1793454c70c4b698d26383258bc0a501560f3c1e883d31c32387c711807f22a63afc1fc8e1096270cec7d04ab783fe290670982c91c1928960198e1693b70b2470349959c0e070e8708e0881e706dc70580f3038606fc70781cb016e037c7088253045a275c1c28e210a264a44105899493af009c1ae49d584ee274689489af8656384a4d0c0d100c10a561168294923305e4703879f8592384a3a0c3e525011a4e1628e128b2b01d46df427f8142146c1028d910d621a5413f856f066f3f6c70c427f85ee146c04182630b2e16541e983d91c36387c34981b11c1e09fc19b46938a36081413181ef0d621a4c2a9900b0f3e1b6432986cb06260a72397c3e30a3608143408e0f036236443a0905b045a19747058e170f321cbc6b448cd9efa28023c7c2c71c25002e70d851904c600048cc83d307a2388c1fc8e1e80030004005878e87f314640c283e90a6e149c7068e2104c6081404183f9066e031470d80dd1ad20ddc46b8e19119a147a46bc077079e4662466c0dd0a4e0fa40d9838e87f3149c71085371c1a081413185190502383c03a81b11b221bf4358868707f2181c70d83cf10af147c70c43f9830a0fa41b384cd09a2138470d83cf07f23864429c3ad1fb9213e7038c271f810b4670a82d11c0d212647a8e0a908b2114710820100a6382a422c385039d20ee8cf8c0b22f120be232846b16d120ae4eb82fb134120966bd81371b1d207e40f8231045a38a240fce25045e3a2a40bc867119d204e409810b02222462409c8750226215a408cc2d1cf9203e4078e830772386a407c3bb075e386239bc0d10e6e1f3a405d0790c9911fe23f8d1e901317742f0847e8ff7032452047eb8bba4272091c04502451f9e1d787cf0ade1f663878cb1073d1f3e1d7924c8f8f177c2ee87c7119a112c5e481d513dd1f1e2ef85dd0bc2111c22889d48f7b27444f9844b13b51eee1f583648f4b449c1fa47a18bba0b8460446f58dea3b6477e81ff1bbd1bd637a82070402369a37acebb041a36e21c9cab723fd0a4e90981e2851b)) (q (ReplayFast.packedGroup 6 0x94401383330676385c70c83cf18aa467470787e71c4508061f482010ebe385c1b29153070200cc0108e191c420a24708820f0e6d0a26004805884030d9c1bb8e210a5e1d7a0f6c2630cc2194c0f6400b87de080c6bd800a83e3381c0bc884e81fb04bc7088e2107c2002407980e51ad203f41018e0d050a14a439440fd851238746bd83e101fa0804707865d03e238341429132851303941f08596840303cc6b480050012111410080650266309a100c3711c2d07c682d856881fb002490e40039ad2000c050c005096d000e6bd8e1104a2386c0048e071c260cac00190d3184d000e6bd8e1104ee3834103827b1c46146c13a8e0f1b22416c32e86ad1f9e02848748003131503c651c8e0881d3039c144406b800a007c00a802101063884293837d19dd013e81c81f2803b040c0828538800b03c4703804f0402009400283cd07d20f8c1ee8e1f1c32386c0bd807704a219fc343801d06c20d9c3e78e16803b00141f48e1f01e2381c1e6817b07ba386c12880e904020f8c70c807721be10f470e804f0cfe1a1c882868507d6388c05b80170a320d640358d691c2600747108605090203ae20e8438803b0ddc1fb84b50b350016012835d01e207c47e7866301e635a40028e0d003a38446bd80a51c3603ac613838101fa385a075cd7b01d502961bd837d184e36fc710401d8046002400e8277066d00160798d6903e23f3c3318689042e0d9c10081ed000a3844052801c800b0d9c0788201000a081c710838106fa309c0758e1a800b001403041ed84060d7c002c00503d907c61b380f11c0e00940048c2b18520f9c70a83ed014202ac0bd8173003a387c7048e1101e6040c0828d6906723834101836503e214c470d8c231c460df412b8e2083e30804012800906ca14640f886b10d0e0fdc26884cc86730a0c19c43ed87ce38541b380f11c0e0804074802521d203cc1b28d690a32309c1bd83811c26386c7108251162e05dc1628e0c87cf0d9c0788e07040203a40bc90e901e635a4613837b0702385c70d8e21162e00cc128801d1c22083c3eb863682ef081c00086fa803b03c4703804f040203a4012801d04f609dc13c82751c46383470a8e0f02f201d40bb909904a2386c1ae837b06fa388428d81f3042e0dfc3448d69184e1e5200ec01d001234aa19cc01d001203140788e07004630ac614817b02e6387c70484c7020614e40fd43378aca388c29b81fa82ef194c8aa81f281fb1e6471040f1804a03c471187bb01e2388c08080ff185630a429840f181e2040407f8c2b185205dc708827504ee383c70680fd0d520cdc28c8d91108a35a41038fcb1c410cde07880c303cb00941b240fd81fa382407881771c2209e470a82751c1e0b9413b8e0d0362030c1008025215208842b7833882ef290407880b5002e05dc10182051ad21f2c71041d3944a18da0bbcd7b0402009400b802302ee0f4c1eb81e51c36386428c8749162619341b38e171ad238843cc8da10cca1b3433e8299090e15420bbcd7b19fa05dc07e8e0900e6080407880c3004a0d941ae851906ce46620bbc0f1018602d407e8e09020203fc012801d015605dc0ba8e1f1c2a1d940798c4b0506388c6b48e111c1a080c0048c2b1852095c7108fcb06c9053670c851922a503c6078878f1c2903c607e8e0901d2008c07883370d2e074c1f683e7029a387a0e9c0f1020203fc6158c290a62074a19cc3ab1c31074e2d380f0829b38640a682e503a50cde078833701fa38240ba879f1c1a0144039810101fe08046158c29086a0ce41e78e190a62454a19cc0f101fa38240ba807304021e7c7068051066e10d400e8009079a03142ca8e1f0d5a008c70d833901c238446b482030b4214646c881d28b2b0f446114337803a00240638251018a0f8470d40f1803a002407880c704a2031410cc3dd1c35074e1148e0e81e3388c0e980fd1c1201cc10081750f3e383402881e50cfe03c48828217004a086470f83370a3638848a9864d1c32386c2468702866f1e7c7068023045207cc7074219804a1d9a0f2c3d71791074e2f985191c4603f470481750f3e3834028810101fe08040128017004630ac61485db09e608a470781b105ca0cdc37c8221045615bc70c870f0b2a0794705821903a6387c31d8aaa8e1f009400e8009079a0f4c1d38e1b1f0a1d2219bc073040242a464f83d7066d14e629985390bb50806387872f0402388a397c3eb0e1e097c89f470f9c1a09a4707825f004608a2381cfb31c2d0b1e0be82c71c291a560bd817713290d4602684d307a2094436e870d0de2214c1a842d187a60fbc70c880f06a215bc19a87d88597009c1b291530f760d841e683e91c32388c70f8077059638340df8e0f0ade0b441c083851c3a35a470b8c2d09a60cd43ec86f085a306fc707826d036e382c70f82511c4203cc6b4820d00622adc0bd817d05a10b2e1f48e1f079a06ac3818e2119fa07be28d8271040e07bc35886870d2a0b2a381c36707020e1470e8d691c2e30b4269833500661bc4679870f03fe32c4705839f037215bc707464d86fa1d222b2c3d307ae386c2b28e1884e70f4c1399098838738540bc8e0702ea070a25bc00902650d7e101923e86a309441f78e19101e0f3c1f9428984f6432211dc2c9184d05c6136920c825f40247094009825e35a40048367018202cc4ed412f8012) (ReplayFast.packedGroup 6 0xd92002c0051c3603cc6b48003001a383410180211c2d002e0028e1b0016000c0068e0d04c603cc6b482031af6000670b803306da18dc000807702990086019836d134100160058003001a383413180f31ad235ec026800907ba001407e8083018a0a0470780750042013c84c4021800a0f7400480fd0106031414381c2800b00840328fdb1c32388c1ee80090042017401586811c1e15bc0068e0d0362002c001826301e635a410180051b221aa48548cb10442101c1d683a1028a03c202ecfdb1c3201dc02e802100cb1464936405d8016000c0068e0d04c603cc6b482031af61bea015ce1502fa181c70f40219fb6386403b8e2307ba002c001800d1c1a098c0798d69040635ec004836706fa07b40e98e210d961d8c28d825718de166c17e8e148017000c0068e0d04c603cc6b482031af600241e680a1001607c46138e150d02383c0108e1b0056019471183d71c2e38640198bf100ba0df432e8e2120b6146c6c840218042387c001800d1c1a098c6bd80f31ad2080c050800b03e238541e983cf1c46386403f876480cb00240158e2307ae38641e68003001a38341318d7b01e635a410180a1001607c470a86811c1e14646c8851f20b61974052402b8042387c001800d1c1a098c6bd80f31ad2080c050800b03e2385403587648043000c0068e0d04c635ec0798d690406028400581f11c2a00241e883d907aa386c7118e19050e420a005c3cd0016387c1e891491c35002e4f08e230156000c6bd8e170016386c1bd83f9187d002e0798d690156000c0068e0d079e0db470c800b22a50036015800d1c36008413e8e0f050a388c0798d6900ca14bc70b8bf1025e3862032c02b0006003470d80f31ad238841078377137100ae01082851c46000c0068e1b04fa383c03a82831c2a097c032836707a635ec0798d6907da00aa032c0f31ad2000c010825f04fa383c0068e1b00ea083c71080f31ad214bc05482011c3d0036010800301e635a40b8800d041e0df4710400d84be09f470782831c2a0d9c0618d7b01e635a4004800d015e19743638065053a384c18790d3047502be03a8d7b01e635a402680090dba05f470f84e10995003612f82851c4609f470782831c2a05dc0798d691af60f5c1ec8e191c3e0df47108e170f32197433286cd053a0c3c27080af02ae00342cf8e0882ef03cc6b48d7b06ce385c01980610cca1b3414c8215134d013e330804e82e3000c3258e2101e635a41078e1706e626e2027c7991c2d00ae48c8636804300ac70d800907ba031401080831c4214bc1be87868057000c14580090056388404180c5066e03cc6b48e2106ee000c1078359137100ae29782ca800703cc6b48e11000638840b88e1b0056383413b852f066500ae0b88e1b1c2200240d6802b07a60f3c7118e1904f64742015c1ef02ee383c134807501e635a40b88e1b04a23844015804d009d07be7098e110ed6070a0d6c1771c1e06c413480f31ad2384c0b88e1b04a2384402680c3079a0fa41f183eb1c3e386471181ad058e05ec70341ad80ea441435f835e82ef03cc6b4817703fe0f9a0bbc1711c360944708802b0012384c0f7919102ee0f341f483e307d6382c70f8e191c4606b403b8cf904e2085c13986fc83df384c0b88e1b04a2384401580031c4203cc6b4804d0012383c03a82691b22194c10b821903de03141e683e9220a387c139c2c719ce381a0f7ce0f00fe1f4c0f78e188433383c03a825101e635a4026827b04f2388c70a81c304e507be2938e230ade1f520bbc27f1c210156019805482e3384400480031c420f740f78e0d02ee464470781b106fa03f4711802b054a08ac0f986a9215205c442b41ef84ee14bc3944177800638841ee80fd1c4600248c88e0f18760eb40158177077a386470b83d70ade0cd41cf87070ca607ca0bbcc2b18521dd4709405586da1cda015c519000638844d7802b17e2015470d8c3b0f2e0a9202ac9af207e000c71089af00aa388c28c802b17e238640798d691c1e385c097c56f07de0f5c019836d101e33c427e855e80570d9c0158e0d000638844d780551c4609c41be8e1b1c2e04bc00491911c1e14648a98e1b00120b4426881a6825f0fa41f18e1f1c3201dc054ce17070238741b380f31ad21a541a8402b8a32002413b80a90e51000e04180030a3200ac7068289015309dc0798d6906660862015c0030106002428d8e2304f602a2001c0f31ad2000c10389d51c19000e0978e23010603cc6b480090056383413881ef23220314707800304f2364470a905b0cba0c0403280a11c0e309c0bc89e102ed0c0607988491ad100ae1808083001245141e6800507d20d6c1ac8e1f075200ac0fb8fc8875303cc6b48277010600241d48e1b06ee09444d086650cce19f4343855307ee17d426884d309063872180c08301e635a400483011c1a09dc1d483331c3507060e081fa860304bc711808301e600240f79191018a383c0018d9120b619740798d69109203cc6b48a2500c107be0798d6903de06c47078301035a382a1f6c0f3144a35a21f3ce111c1609fe13a827e86bf0a9c115817086730e142978c0f06c50cde7088d7b07d60f8c7118e1903f606dc0df8e0b1c1e082c38d43339376382c018833307c638641658e2106ee083439b8e1685970b2c349433381c60024394420187d20d941008e1d06ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c66349ff8b162fda4f0c58b012a096a397cf691ebe123475a47298e5e1ca24edc615161127567ff84dc93a3185c7ca49c380f242f409149bb82ce26de08d811f01f640624dac0e3207d26ce0fb91ea935f31b4099427184e235c24d0c1071d3126560888c94931707f45fe49598bbe162467149379cc235f40ff8e5c923311e480048e79b1a07f46c542579ad638cc09c825691af162494248d18c2e4892462c2f5012a162c12e48ab85ea162485048a5841236f2451c45913fd21de53783f114f921762c38f8c90af431c15c85b30b722bea429c55b08ee28cc2df484f8b9611dc7f1475d8eba15ca424c56f1e35211603d90448a9331ec90541db83b61524582854f13e1076e58681db1401207e52e828f15bd205e1478a5a8fd301d403880771c751f9e7bd84388fb325e48cb8988847732b411d8e2d07763a8a3ebc44b08ba27623eac9830afa25421fbc3d307ed1df602181e681cf1df406180e68fa7061427447cb808e079a3dac4a522391e7e236845511b11e665548ad51a9a2f723cacf7d17a22e8c2238b7a84d32f1c5c984b517b906c60d8826904391e3e25581131e2d1e1e8388bce8c87183c32182d48f0b19ac4a88775894e2cea171c07d05c51dae21e80ee8ecb02cc060840a8ec712cc2588af88e9f408c2fb474b825e044c432414b87a6052a39cd21700011cde1528f1c81cf039c205472f88ce2c0c22988aa86670ccc5f5472988ce236c57b8469171d062e0c583e50e3742dc51c45cd8b9a175c29d470f812a162c85c470783aa351c2a0914c8e07107408d46fda03217548b046ad827e1ab237dc5bf088a19fa37cc10b21fe3f84234913c88b7117c22d885c8dcb155c6af469785f61a5a366cb790afa2c6a363ced71e3e07f477c46b189e600aa356d23706251aa66c081391ca91a5e18987b5221d1a5643388170216258a349caaf0afa29f2344c1810d011a160a191bd21fd056e250814302163fb40ad4681a4ce067a33fcd09190d19f653a84a7124503ce07989008cd7129425689788ccb3e0c626464b8bae0a0a31cc2af03aa132a31bc1130216220a306ca8b0b77044c49845a785e20b822d0c8f70af623f2137c22904a509ae137826b1dd1167e17d8c308b37175c2e685d30bb2071420c926f0a75110e20a84b90885165e5c38bc48b2b17ac87a42358afe08d22b4c54b251115961e991d681170bcc04545538b0e0f2a2a8c47323e1057e255815e8a63080c62741ed8b8207b2053d055014d14a603c91648a13032492d4505805a49c2203c5f5080d07be0b381ee83e305840f844f9856a480a266c2f120b9132e2bd8c8a898f15ec3a544b78bce1d3a243c5ef209d0b6e0ba82da886b15fc696440d91a2239a203c5e315710fe61988aee87eb0acc8a143ed81ae30620b9c0491ff903be0b980ee87d7012485e8c1c85030a0448a43e788ea191427441ed8b92175c2e781ec87b3046408b84f887170e2c6a743d788d6103480843bd8ab232fa0d4c18503510ea67eb86e5082d07260fb81c8874317ac17d81eb1a1e1b4a1cfc475086d0d7e09980f5020210da1adc4f322c10d4e0868c6486a3177c69843378aaa34ca199cbe10b1e2f9a198c33108aa21da198c33108b2119457443319142112c4514327a376229457588c508ae2d52180c169064e068a12bc257103e389a17ec0e3034d0b668788c0285070b5c16c828303810b4623a860c82ef13b40bb42cb83aa0a76335861f0d321b1414e42c78b06075c3a286d1053b19c42834299a04627fa14ac4a323990a26005853a850f1144750428585f618e213fd1d515da0d2458d427d8216044449b427389da17b42dd42719bce0ed46f2423b995a3a7a118c2310476270a12bc081103e3a241198e9284a30cfc1ae41a5816a069211dc9b504620d1c4db4231936626d2110c20d0a02018c69a8352822b03b408a421987aa307a10bc049008e05ba100c50f09ea42e20f8c0f702a507be06b8099808a02620f6c33f06c1074e0ea854b191d070e2598738835b2e1c5ea414d83aa053415e417d9332144a0bbc34d0a0905c627985570a2505366468508828b009400d811a825f0444085895e81fb044408589588007000c7238e35045a38fa079c10b130d03c63148631066102be20083ca8157019421c40a99d2e39cc09a8dd8814b12cc5c640a1975e465c5e1406b82fe3bba032c5cb0bb20b5a02ecdfd1c0218ec6f1404f8b16101a010c3e9004100ae2c4851480430644266400d81b6025a005c5d70b920b52004c3d102fa1b72002c0410f09000e0018f0d04623b42001c233045e3b12000c00301c6384400082651c2a098c5b4400180022c5c00440018002384c18f91f90005000670a80011c1a385c001800501c63842002c00500ee386403a8e0f0006308c00180c701e635a41b6800b0cca199c3668687001a388410783f505320eb411587e8801b06fc00180b50d25002e00180b501e6002c6b440058142381c0bc8003018e02d40798d69009a1b7432e8009000a384470b800b80421e641048e2119da382a004cc23000500160718002800302847038e1502f2000c06380f31ad2308c0718e1104060002001c00b00060fa434a8e1e800703cc6b48003001a3834101800b0142381c0bc8e1500121a0470782631af6001432e866520b61b346c88299052a14641158e0b204a) (ReplayFast.packedGroup 6 0x99e12e856b04b500fe00b8fa50c4a00fc0208aee844300c411041c38936070a0a5c267029508062c38200822b04ec08a488386ee2dba0dec6190379131e25484c68aeb27842ba922c88cb220c22584651109220e441845915052d5e2e58ab896a7006c5fb4b398a3e003a457c34b069222ba3d4c7a9202d2c6649e84ad15852c5e048804a92fb239424d88ee86a716c430a91a7130a0d4c47f497392e6126c250897c95f72efc80b495792ae12845a949778936129c4b6495d8c2a469c2258ba0909b456c4bb84ad1671211e314862b04a9151624e8544855721345368846848f091c155494d9662252e2be8bba91f7126c4a5410f91f6043c4a6494f95f62574254894e95f712ac2568b1895c312b44bf4abd93da11444ee4a9da3c22f1a507cb250afa2e724e0cfc3163612b44af4963809210ea4adcb7108ba440247dc10f12b520be5e6846b11f5070641781c0926b24d44b184a912a924d625584ad1639241e55e84ab095224d23dac7b51382129c4834889952611644444977a2b625da4fcc49f094a2eaa4eccafb1151273e2c5901292a3273c4a8849f12dd273e25684a11661272e30c8615141d217617a8350908331546114733a3f61b32357c60d057917ee5ef857d1689153e0e88a308a8749d45a743218c923e620b9c8fd0afe21f2096c53d025a0c840b9854308870c6c2398c93083623b4399417388860c8409689cb0b12188c29e81730636324c59485d920ca21720b9c4430642272c2c4858709e617cc8b386af204a1f742228173081e17ec2a78b0f15fa2bd458491f315cd17ee50189dd0bf6279a357c58909e614f48b38c19179117ee25c86ae8a8b12a459843218bf615141908b7717c6178c2a288f9213e2ee2190c443139615e42c3832111962d747c0877b10810c8619081cb23f647d4833811111b2240c45d86130211272e5ac844290832c6c36688d116cd17ee221853d1082274c4358465022227ec2039067039649d42fd4659983a144a2fdd2450cb217ea420c6591081217627985f30bbe14ec1ac8c0a9083110c279853d0a1e46d42bc85fa8cb3274c22589dc8bf7271c50189d309524072096c12d11ea110c29e85fb025a144c2ea88ed087117ee4ec89cb162e1962096c9d90a86110c0968445139614f414c89cf0e650a6668b8512825b276409681cb153a0a62141d1b501ea2172096c4430a7a276442085f50a2617542eb85c9087203d4170812d0bf64482096c51309ea173c2ea85df13f204b207ac5c90bae173c2ea85df050603d409980bf031a2d5a32cc9ed10d619644e9429994060a644d3484193b22c5c42046598cb22772420c9d913f6185457085430bea110c29e8841183e143a4fcc0c306c917ee17b831d051a17ea420c57913f221022fdca0322c617ea4e7c025003640942c489ce984707ec13b825493f3151480e8be29083407442085e513f12b86570854516ee128c5e5479184ee1e4260fc4f523852c5e2a288f916ee2c5c5e54ae193da128c4e94a9d8a8a2ab414c8be28a87150c4dc8545160d150e2a7854313ed2766221853d09e62764570851311ea0e3c2228ae1088614f42798513039632cc2bc916d177e307c59a82991539302e2f99147212626bc94547d78fae302a60fd1f510812b8622184f30a7a49542fa8483088613cc2f9853d15c2459c81291751833419421d4ae1888613cc29e83210396143c8da8ae108ce15e44c84321a2ce110a0b9c5df010614f4287862302e50c5e18b832095c32b842a78b6b9832274a4ecc44307ba27648b6840981ca10225acc4f30a7a143a4ecc53d236e10124e7c0830a7a266428749cb93b2272c22889ce93b311742258b8b0a8a27625abc4f703f6002a4e7cb6b0a8a273a4e5cb590a8a272a543ca8308a22a1a474d153078906260c4872685130a244748b56929b12a44a648eb99f61f9a0e0c8eb08ba231a032c0650381306625184a913810b5605991b0815b17cc16a82d703f204c40564c0f871e010421d4c0b939611444e74bf7812642e25f8c5d507b210da5e4c5f322ea2f1620d90188e7b09543e582588e3f178c24d84b30e7905ce0b984388d0b1a148c08b908d0b11448ee454b87ba09420c8c1910189110e342854b13ba21ac7c0845923ea279c50187770e3e110a5b4ca31042a2de2558cab113cd2d562ec89a32341228e8c48fb717190996132902c850f1054143468582862f72249c19d01890a1e250868482872e4c14388f712fe2edc25084150972228c3bc910b0926050c554428988b2112c46342798be609e413d828883d743dc60581ea8f33106c3b3428797260a1c0cd8bdd11ee3e043bb8f83176e12e43cc4287978e2e4c22882870f021af45588bb6962f128c87e4ae385f617ea4a0c30b018924fe571893f12812c4e58484ef00ae26e21a9c46506a526562328994960709640dd87ca838b071411344978bc23e620aec15d092d2bee22c8af495f30abc74c4ae3894212b4571493f893e24fa57bc0b70182067a1dacaf715f20ed41d78e4895f33ce41dd8e4a84e309c46ba83af077635ca57bce4d1e860ee479d4aef97ca05ba575c49b1fc9278617a89e0813b027412a4ae9a1c2461a55cc5d904a1196667f8659050d2ade2f3911894eb40ec641489f869a227a520c10b1a8928ce04a8d4f245a42040b74a258af62c22188c3110426)) (q (ReplayFast.packedGroup 6 0x5c408d812d0cfa1de42fc910f0bca20ba192c12d039205c408d85fd0ef219f43c283250f3a16242428516864b04b42fe87790cfa0c9419687b50056173c1a847b5825a046c3c2879c8cfb0d4c08d812d0bbe124c2c482f104ba095401585d50b9e17246d180b5013248ca249cbbf0926445c33e87b519e6245a242c58910f600aa1a9c11b1efa0d4a112c2250b521212249d15d0ce9046e0e4849319261754015915d02360c6c0838171025a2efc203911915f22162249cb5b0235089e20c82290046465208dc1c90bbe0d4c239831b14a6324c0b885cb0baa176420e8227023600644a2831f24f9089e0e48353192617540158227091245c4631849304ee0cac8e4422783920d4c64985d500561074239831b03de05c4096811b0032089c48e46e5a0de005c632435386a616240e486e5025a2efc4e085e50bf612124e0c9c1177e27144904a29805613dc9074353839205c4203915d025a08964e08485199a0d4a0e4c42b0bea33e42fa822514522ae451e81c896d7005c08c8aee947b0cac8b8848918c6065c1919145239228f255cc5f519f22ae2510ca210d992ae68ae812d145228bc57d4a29833608924e2c6cd165e2d8c43247a992a224823cecafb1452178c3ce87a890f7265c00547a9938a21ea242c9c1202d072666a84f30056089466a8485033617d4279812d0bbe1ea48598623038a07244d5c4830876046485e47a9a2ba1ea2242c2250bea33540cd8b2922ba04b424289ab032e01b429788a493572dac4d5422599aa13cc01582248f531f443d44225977e45740968951202d072615981c8838b17cc11281c501862ae248ec4071c662efc48b911910f7247453d8c9710f5271653d857f0b0a48144e24cfda422003a66ac5f503da335267cc589216533ce0e8903299e3161452e4cef894a41da673cab5197e41da5e4c02b143248ca4a6c6cd082625325a5c57d17d12cbe0898a218b5a422c2fb49498b62405a48ec949123927663c29016935741dc80b861913551dd659787750ce91e7e33a8ccd0c2a2d2a215c79f13b107d62158a21199a2df204ecc5503ea02724f1c0b5045126b64f18ac6905720ac4d6487b979221ea66ac5610a2511862308412946f114c8af492b869a28da33ec92b0cf929ee53d8a10998711645d24c95840e3bb2618c21715de011c64a4817902e280243ccc3113f502ee03e8079016202ec93c43a390f20e8a029c06f00a60962658d0ab03612c5655e886d13be114c4f74817902e2b7210bc2171629091e0238246939b27344f84ae3872e2cea444c3450025114622888889527041c06d44c78822111c26348858b0229f2228c46b08a222124e6c581138d21e68ed887908b228d2484c909094212ac4e6497790fa161445d497592ee25d246dccb1178d0d0e5e385811675025e46d88a8801b42e4022800d012e0f0c05b8342950f1ce472d49e396fa322c5718a8a9237278c255849d12dd221e8a983c290b3246c22c88870942216222eca87089611745494cbf94fa12a45454c5ba366474a50dc5810c3d203e2548c5a8477203c1388135047522865ad8a1a8b2f165c52d489f9142227c4534cb18b06291a3e9c7d3033d32b624e84ab12c9327e86083c8992b2bbc04d80b31471323e67581b299172df4638d06d16f131b66368bda98df02d405b85a48f37184c3cd4c6d8b022d32632d11304a931863228590989f22ec2c088f6989b185c6304b87989a21f22cbc58317b506b65c381ad0b2e12c45d34b2188b211ac5904c4d8b0623da424c849198520462468df4901f203c4088e7a987735dc0fe8d78986315ec4f84c2d93da0fc44e34c2b89e603d246dc8db11dd1ca62798c130c46143a233c4670e51308e6118b0891b70fc445d446788ce236a60ccef902723a42452c8a51a5e36bc1018ecc914b3bb44528ebc8a5749b4295864c909321241018c1890933c244248f22985345bc0d0452b8a560cfa3aec75d1ac52e3e6e38e010ade37ca511cdc51bde15bc6f248f1944623c41bb836b1ba923c66ef836d1e81236e4788469089e236a478c8f108ae2e3a596c5872025028659680a0984f155465f4c23a0e62c3a59bc3f1169902865c68bd309720282596d197239e0282548c6b50421288e7a78dd906e63cea4fcc6b30421278e5b384a112bd15162a291e8924f2c7c250894681b7036c7c348d593f22cb424d8b3681b735bc2c38ec32172011c3f3907b012e02dc06d83ab1fcd1d1e3e9874688db11b422a88d49237249c2508a90922f245c256849f1235245e48b84a11445248e49184ad093e24a2491ca730942248a486c5e71712128424f89469213243424e8908921f243c25089e28ae715cc9194b6f80fa01e463849db8b6a10ba41ac34713b515ce0ef87e684db13bc5b78d62802729b42b9883504da004a5d4c631246125d65d484a112e9307e507845515cd30666eb8de10ade370a605c57d24912fde30a84ef22ee19425efc587179b356493a4bc98afe15f44394bab851e28ea5d0c8c5136a278244acddf1d3604d473b427da0c209f444a4a198232045c4cc474b8afe2862097c74b025e232a5b8c57d11752dbe0e585748f9b1004649862b0f9a1d047ef49498afa245a47dc8fb12912bae5e2836084f309dc13c43f781a60fda2cdc5c50b3526ce2288aea89f713ec4d9456b89ea46d201fc03f2135) (ReplayFast.packedGroup 6 0x23467348dc7026a3a52463c9dd116f2eac565448b8186122a354ce790d5204ec09b8d9285fb0bfc17e48af840a373a453cceb20f9227e1b18361016e497a445c5f118c121ee315816f02fe4942015cf87005509ce15790ff0d8a09ca35fc5cb0d7d1bb609686ec90db18ec26048698aaa166242cc9f1051e292a3cac19b0f29214e2ce84c28f031e04942484f88ee4002426c55b1a6513de2c484f703ba1452420c5d5209a3dea41acacf1ff6321a417c5f10c8a16623ebd15324da0f0a3cfc5f10f3d1f562f385e517151ed60f6850e8e971d2c56c47a990da27bc5028913146e277a3cfc6451fb11e760ea8fc68f0b2ffc7fd8a368f0313142604227832602544ff88c513c20a7c82b82268eeb41bc813902105ae02fc099476f8bb240623a1cc9f08091ce62c1899a80cb17c42ee806505a500060008739046639923a0c61321891cce0eb81d510d11cae3828ae88e07051476146e997a212945a646e58c32185444546bf8baa176493e46b18c2629221e4c51f07911a161f88a128cfb33ec80c466b97a22cdc58646098c120f12332c08f16d5192e80c8703087518f61c38d4e8bf7009c82f41b18d7e06c22fbc4011fbe324c18d87410baf40ac1e24569a3be242228bc1d71395140e17886491f16324a253c90f094e44aa230c461093612844bc4461975e129c4b7442f8696118218ccc030cca1d0a0fac0f503ea2d040fa80f515c2140c0968319156e10ba281c1f501ea2ed2217c12d063241dc0fa80f5172d0c761a6842e83eb07d418e812d12aa2a041578b611d32042c45f41f5825a07d2266c95120ed132608982bd0a0640a21a4cb89185d004e1588012863b04b411284c9099a0c7425689230692145c4b58c2e8a2f04b434b8984899b0894264812d099a12b458c8939123e178c1a48c2e899b2efc2c0812d20ee2b3488c44c9825a132418e84ad095224d434b892489931604483907714d624f45648adb17ea323490f4349869219ac157893f121a268418d431d8b02453c0969077177e0c7225bc6130ca9124e45b88c7068e229a242c8af113d11760888a7488a30bd451942b5909e214a053cfa7001e049c05390ed099102b615a80ac886f185c374415d89420572212c0451385101e02289ba84430dcc11043a38872012c4754353842a314a112c12d04490c765789118844b0c741128331229e280a198c581169d0c7611280f517b9089607a8353063a0cc46778225138d0cc61a98331154e15a44f6435381ea2d041a984a5221e1e0435e80f520ee313c2358acf176d0d4e19880f5178d0cc60cd81f4863b160411289cc863303d47e241f581ea3f140fa8319229e271a18cd14f20ee12b448841f596822b840fa42258ad229f20fac5e30c263f1488c411b9986240a07ac02b0d6200ac08d80f50bea0b841128445203217442ec81f4844b00ac07a85f502360b84279812d0bfa1de436885150c4607d42ec82ad214907d62f984f3182649fc20e81f91736336416b4131985a26e207ac02b02e204b4198854522ba0c642fe87790e2e25240fa40bb83a23b1a015c11b005603d409880bb179104c609684070bf21dfc34d877b22ba0d4c21288d1177243cc5dd402b96b603d408d85df0bea0c742c482f50056175c2e484f7013a0b84112800b20de04c41d1409d813a210218ec11b025a26b42038437177e457418e9016886f45746734425969e2d1c8798b4486a72f0c5a78cf111a10cb653e849f1545043e1708f5281eb043c0968353084a101c2fc877901ea2efc88c866b065903d6222811b0bea15e428a85d5086e0b8407a442586a6043c0968407084a2efc4a89118884b15e42128bb11925109660f857d141e11545844353821e04b42fe877906a61144212811b0bea15e48ae851505c230ac919445186a604b42fe87810d7a101c228845d0c2a276222ec84d235911462be8b4b141e1f548af8bce884b1e143cf4353825a043c1a98c930baa101c5df802b22ba1ea21a9c353169e10944a8901c884b0d4c2fd8b4709e2163c50784b715cd0d4e09685fd0ef20d4c5f491e713110d4e20385f5025a17f43bf869b06a64074256898321e626021a9c57921650cb63ba88fa844b0b84192410f825a101c2fc87790efe1a6c11283530d9a0cb44a7810f21e624d21a9c225080e04b42fc877908961ccc19684a90956251a112c12d06a608921d1d20f0e5609521a9c61d13890cb633a907712b90c6680b85a90bee1de4490879f106a469a0e4c0c32035046e0e4817102350a860fb82dc8237046c15083190b122f2400f807909990c6608d819b025a17d418c83a30d0a11446798abc8633046c203819b025a0c642fb87771f062cd45d688d5014218f2190c5d5143210e2150c11b05420c847be811b05420cb4190c5890bbe0c842e7802a865b04b42fe87790e2e28bc5df90170d9a17ec510894d0d2643f415784250ede23f218ec4a9132a22ea150c11b03360a8218cd15d15f50a8609684070542256c22e8a2d19e61f5a150cbbf22ba28bc490411b839205c415083090bbe0cb418e8319023616240158517132e17542e785d70b92368c372411b823604b4242432d8542046c09684850b120bc45148254864b17542e7864a85430cb40e48353064a11140b8811b025a12142c4802b0542175427b843701321332242c4930ef22b12196c1c9064a))) (q (q (ReplayFast.packedGroup 6 0x3bac1c98264816742bc11e86f504d63022056d02b052207ba03dcdb91de60db406881351d22336487080251d5201ec3b391530f763bec77a8eff091a0ebc7d991e50e4101ee6dc81351d22060409d8ef91de6336403d83811dfa04b4004807901620d64056814918960c2471e8393105e280203dd0e11d520db428f876915ea3bd41f48efb091a2bfc25a891680130024779406b80b6089a01bc377044d004677c8c19027643bc7314009816200241b3836d00da36e2004ce3707760fbc00880370012412c035400981fe36e402683bb2096002411587930ce61a1c37884d105fa0ca4197822b0f2619a477880ff1992332c03d826b047e18ca03dcef1019a01c436e817902ea0902004d04b1de203fc6dc804d019a01c4058800902ae1d4c33482a722e2097c36e817902ea3a448188ea88013412c77880ff1b7201341dd80cd00e202c403d870d054e097c36e800902f205d477d8e91201a3aa203dc6f109a230a2035cef100f601f403f8ea91dd20f1417287f2806f00446dc8eeb1c6e00dc1dd866d0e220c1c0448565045608bc75d82811dfd00de7758db9077601c433083fd006e398c877804d1d2230641c0806b0296244c77f406b82522bd201bccc9199604ec09a8ef91d220e040598cd9004a04047e58360802338dc1dd803901ba005402180411d76398c1778efd0a02031c0358eeb24d6022401b866d002248ea035c3bb007203fc03586ff07060d542148ef880d70eec066866d0e221d4c1f9815702b213440358ea885df02c41c2806c83671a3409e40ff87a60f4477f8ebf1df503760588066818f02c403640b381fe3362058c3e301ba36e40d98ef901660bbc21f80b1016e031c05a8c411dd603746dc839507b61fea177cc1902760bba0d9c0c7016e06ca063c0b3016a02dc0728ef71df61f9471b83bf016602d405b87e51c6e038c77583db016602d405b80e51dee1f9471b80dd1b720f441ca80c70f4a0c1a21fc0e5077e3bda1fec5310a090f8e06b8e3687b708ac119822f1d76245477443bf87763bca1cac0e51dee0d9c05b8ef306ba0db400d8fd11b710d063fd8089045608bc75d828185023ba2177c7051cc5090675490e11d2108d66358c690c65086611a83950d8507a60b7821305dd077e28381cb1741071e0f182a51da106c62f785be813f173c2c4850f013e071c12081de813f173c9158625024e16240d8809f04b506c60d881df9fb61e5a0d8c127075a08ac85781df077e133c7d3800f091e497421f84bb0982435c63d8335043207a41ff87090ade06c20efc5891fb60f0a093c09505ea049c0ef80250036353c91684e5068233d457741df824e025417a85890bbe353c1fe84e720ae482a093c12719d648b41d58127245a02542c48025003615ac1a08d4f201e1d0c0d3863d017e33d42284127812a0bd409383e303be48b46a783db0336064c38d816f0e1e00941a08cf50c7a41f22e3d09114710f8e46285890bbe1e340e3c5d10b8e173c2e9898c824f049c03f922c824f177c2c48193038e331c3c6922707c6049a0e3c56b0b12071c06183ab24591ab617086be86231ab408390ff0d9e1b4486a86f306221d5a356c09505ea1ab40b742eb85f6025490386f30da22a5487f909705d50aee15d90db0dae142c4cac6ab13b526362ef85150c46176a4b5cc6f00d916567828f29040637da26bc45720050f7e25a84d70b2906461ef819080030004543495d933246d24adc1e3197a1a6e8a089f303a22932275c5ef22f9089e1138b0d025a2c3c1138b0d12ba089c586910f0ef21b4427581cb21ee29ba275c227161a443c3bf869b0bc6256c27584f3160e308c290495b844e2c344a1d16101e922a630f8f79223121a67fa90fe8f03072c5ef4437882a12e421b4227844e22a2265c5ef10d1089e537896b1602089c576811109951996368871712b5132e9208af4844f2c3c1138a1d055e25ac58085f109962aec16f8cbb0a7a199458284351611199657a84b5066e2c1c4dc91790d9e3e0c8818b08844f25ac5808943044e2c3c332864713191996587858905ea2c0457e866509663f443c0422792860abc4b58b01161e089c4c6cabb0997261457a4227961e2c142f882df197640045848a250a7a111457a8741099612940e5822715cd250e4a1810b1f722bf24c2d239050925ae57a898515da49644b5498591520444226867f15f925ae55d8b0f137211d457a88a90c8a0bec7858a41143a250c17a8b0915fa105425c8f9715ce3e2c80c495d961e178c5828a251625132638b86d124ca12ac26443198b1e15ec18c495b857216e48884955825a455a4a6d0e706290c0e0e882350606481242cc85915a90a862ec85cb0541152e4a68559083617642e885cb0bc2152c1ae83e907ce33aa399c73311ed253e521828f13cd253621d85cb24c633ac2ec85d10bc211dc12849498be20b821d0c4b50741251e1d787cf066a279249fc629079524e62f885928a37146c10289f685f3263417c81d1142924d63158629054a0bfc8c8825a87b30f6421c49219bae37742468d96923f04b4820491d888e12d42518bfb0b29245e48791e51f65244e2938c3e921f0f3c1d786f092131b6c7d948fb91f6242443745a599d631bc82c85a4921b04ec69481391ca52426147887c920f28c41478ac691f70a3c44e48eb88a6277246ac2490549) (ReplayFast.packedGroup 6 0x130c0c5886c844346dc14141e98ba22d5a0efc5c1064906d627b857282f721ac092891102f626c40b4c10b036904960bd89b1140627742f581250e2a3e0c4f384b90da60bec4d34125824a28040b481df13a621ac44584450222321c4f3412583be274c4358a03022204944f341df83d228040ef89e683d305a43cf41df93ba280c25c817b1362280c43584590b3e269a0d8cf9713f505a60bd89b102d2274c0d8899b10d6044450189fb134e0abc87f82fb06a61b3a0d8c2f502d2274c0bd89b110d627ec08881b113e221e40ef89c7134e0bac50141df822212a41a688568363185409392450a8a07a20b4c169048217c40d88127044106c60b4824113f617c4931853d08ea19144f881df138e091c21d89dd081e13bc30a8107036249a4113863513ee09cc4d341b18e9a1b140d8424788ea40620efc9fb13e213bc43c864505ea05ec0ef8f8b0e9a0e7c4d386c5215909060bd82e082d305ec4cd82e102d227c42f892630a7a269c157822f886a27ea0b4c5f124c621ac23a855b044e3e444ee822108ae161c25f843b02d24282110d2630aaa156c110875f07cd08861ee816482f7066c435817b034107c61a3822683d33fcc15789a6836b269c8518a02836343fc4d341a194022444085812d140632644d341858216452a0bdc91124b2274c4d384ab18fa27720bac57b04d905ae096910e82b310042fb902b127d04a640f8a0282471394453412191f621aa08ecdc90c0a3742080c1d5051e0b1c4fc40ff96da316c22e40fb8b160f2a07cc555036103de18d8473009226da077c401110d03b62e585d9083a1dd206ec0490dd503362f48d12819317a42f68ba6818f267c4fa81d1149d02ee2558b2e816746d46b783208163111c3a04087825a30ba03dc2f5012a07a44f040638ace013e17d86ec808b300c3a686c5056e16cc14e403b83c600ec52582e1008900ee027803b21f245642d5404f825a00ea022c2a510b202ec4f8403b854a205c0f1869b05c23b1a017c02f007638141048ee68077083c1058db4805f3cbc6e9820d1da5000e041807900fa318c00187ec802336f44578dfe801302d413d89ea800b3bcc0228ef900220d9c0028e63007636e40178fdb1dea00246648ccb066a10a40668ef707ba0df477e82211d76013c32f850900c6068471b839302d61e2c12382971829013e0028e63008a3be42148009007636e47ed8ef5066a00440178367019a3bdc1be8efd04423aec0588679131e0d3c1d683b91c6e43740ab816301921cfa022c01106ce00ec6dc8fdb1dea00241bd8ef701663bca008c0111dee01140278086808b004477b80451de600ec6dc80b106e2320477c404f80223bdc022835d00360014731803b1b7200240588cc9199601ec8c68509019e38dc775804f0f16092c87d407b95ea3f6c77a83d500f63bcc19a80090cba1b6c1ce84b9115901ee0088ef701620372008cfdb1dea3bcc01d8db900120db45af80110cba134436d84c51f661d8c77d40459de600ec6dc8fdb1dea00241ee83e91dee3bec1b68b5f00222bd432e84b1121100ee0768ef900f63bdc7ed8ef5000a398c0048ef300760cd41b483af08520d3c380867b018e0e1477e812d08e2134402240ed81623432059cb5f01a202ca027c3c1009e2fba06ec3dd203d03260768ea88167199c34387ce810f181c77d407f86e2089a01cc3f1044d00465af81b5121d001601c8ef3010e3be400280b300123324665807f004a03e407d80f71d5203240778db90066004477b80dd03421974834876b045d03761ee837d1f9900460778db900fe3bcc6648ccb00220f4c29a8efe819303ec07c80251de6021c77c8cc919960d9c1b4836f01b901fe77980871df202c403f836706e204a203fcef3010e001405980b11992332c0648efb09c606142708ef702ea23b46dc807f002238dc1e991511dfe093c17181210cfa1092064c1f11d52021c77c80b309a20024058843d0ed61a2c7e786910cc611bc210811d000a002428481231c6d01fe00480871df20dd428486670d0e197c85a80c9016613441f983d3079e3bfc77a807f068203fc77540dd9dee3bf41ee8fcc810f3bcc0598087020202cc0028473023d004600280b309a200240ba8b5f036a1bc2002c17b1de600140648158800b02cc05880111df200140ab800901b908f61ee910881bb36e43b9808789ca3bda008c011007343bc7484011802210f477d8161010202cc01c84e123dd00e6754803902ae002406e8087101619b2008c03902ae00443378087075a03761dc80dc80230024008422f89c23bea008c1611f9e004210dc50901921dc20d0cdb90012018c28483930dea42bc71b417b82ce38da0bac0b1075a0eec04c8e3682b323b46dc41018202089a094d2211b7101162698044823b1c4c6dc410181620db40028db881df02c438940dd9fba3bd2066cb5f075e0cd468a865e8167002426288df1df500460778ea8801302cc6dc801100123bdc27280b1019a0f7420540cd80120dec77b40b380123bdc03dc37f018d01162628efa80130024037800907de01ec73180450a3e02b2022c00900f6398c815804502ce07bc05880b303023ebc08e8503034102ce004807b1cc607bc815858b0456059c6dc8ef30066034402680b11992332c7488c1904360e0477d8efd07a205ec7cf817f03063aa477880730166)) (q (ReplayFast.packedGroup 6 0x42c42e341858bba42847cd8237103a12a440a415f830a21448008475103a4004222815f035e066c3d141afa00211140af81110782066c3df415f8956057c34f8feb0e32044c81a415f80e601c40af41859086214403983bf030a1eac32087310d92223c3d34185835e126c11b807700e606147bb849510590616039872d0e621b9c35186c9030a223c1e7884b07a21fdc20a84b109ae1fc21e8d00108ee1fd21e7c3cf0ab234ca1e7d00108fa191c3df84971f2209ca0d7c07700e620143968719035e1ee21dfc3bf10450f0650f888e877f1ebc323807300ea0efc40d87f9111e414c36f86e10dc6072c7f586a70d4243fc0c281070f860f047c3883314da20c21e0c80d046e125c2e88438877f128c63e87f8875b04b44b04309861225021cfcb0304a90e762c58b528733447c12e4395a22a079a05cc0b912a50dde47882268053464c014436f83f60a321aad1a916c605ca1a9cc5d18be18ca1a7c1b70f950d2647c854111ed0d1e1be88e8868311342298b6c866f06f44464335823e30743ee8fd5013e3e6a197c51f0e920f12194c0b50d050b660e881d514950aee2318226856307542a082d8850b12a40ea8581069a0aea141cf91097d0a060508e7484db112411341d39faa307208dd01918b5035e381835c817322f4599815b14fd0266178862b0c62189494281a3013211cc57b835d0c6218ac31292850e05026621d862b0c4a18c494282830c5618c4312928505e22bdc0d1809901ae11cc08d86a501c6067c05c81a308e62bdc4eb87e7028a0d7208dc1a308e62bdc0d2825313ae08a206bc0d7013218ac3188625250a0bc40d281a30fa6192c071801904dd035e04c862b0c62189494282f1034a068c27284e10c961a0400c822905fe094a055c94924c5026631586310c4a4a1417881a515ee068c03c80d70fca05240c1811b0b4e02643e6870301260eac0e9409981ae026405541d385e218ac3188625250a0f0c091864a82370bc431586310c4a4a140d184750876192c5a981ee807b228c08d844516b600f412581cb025a443c3bc86d108563fa418d403d807a23dc22c8b92807b00f40e9826d08b22e72136c4fd025a23fc2d0907683a715ec30a803d02db04b48fa9118810f43fc446403d82da021c01e849f066a111430e826d08b22c8c277843b020e074c4de426d917213bc21d810703a605a20b6c087066a11141948285025a15445e2870f12c221c2043c335088a0ca414280870aa20cbc2f085f51ade092c8d1816d203242f40db86210c921ab2043c03d093e0cd4222812d010e092c21d81cb020e0af43628783221e2d842fc4087807a127c5a0403d86520cd4142803d0aa20cdc0968b890bf21de43ad87450c3a0d04136828110e100f619b812d17120cd41a080870bf21de43a28d63007a11143bb8bf709de1d6c1a38459163e20844b082b0868f1d146b1803d09de1d6c14087ad11660ac691a82b1076e22221a0cb8308b2238a19bc335025a0cdc5c0845911c10cde5c485f90ef21b44222824b0396476219ac8c3093e127458d8335065217d414483f901df161c8b680ee866b23240968335084e12741a443358a8a13bc142861d025a0cd45ae85e70bf23e3c3bc81cb0eb615d219ac12d12c228c2142c2850ad20a141948445025a0cd422c85e708aa17e43bc8745066e218c6b181cb03ea089c21d840102b23f6c1484337894211644724335866a12845c24335850a477c4854285888a0cd419b834112ca259c24f8285124d0d0619b84ad09422c7c1428b80866f32b44ab4335888a112c19a84a116ce12844a88285176d0cd64af8951050a25fa197c46d044d0ca623085f508ce316c1948445025a0cbc22c8b7f093e2c845e2843b0e1e041c51a8aa712c20abc54e8e9922da1f52197cc5b025a234c2f385f90ef210ec368810721fe2a9a194c5f509361032192c70300190c7618e88a502d10c760b48325121a0c7409b88e6864b24dc61d82090406396218ec90d1a350c1e146816885df058408f42e38d8a19c2163d0f7154d0a5e22786b0850b036c37e82838092192a0b6cbc50b0e406421d90b90ba205b41824281a50605a213dc27b0b42178c47b805789de015c0b4427b850209ec096887d111a40cc64c81cb020e03d47c38127025d0a062f1812d20e909ee26886e50afe25f433a427385be01a20a6c1d5057a05344ca86d684d73e740de861f0516072c3648e4504a909960ea816884bf15ec48f424b8dfa03d210dc581094a0b2a0d8cd0502d1068646b8589183a14520b4c86b13ba06840b48107134e43fc36b86bd02f62ac44f641a182f623ac4f6416993ce277420a817b13da12c40b481b1138d05a64d3821b02d22804096824b0bfa1de43688a9521ee072c7c389f121f201ec0d0424b82f62af20b4c21b134e0abc0bd89ed13ba05a40e582b70d9e3e0c12589b1050a280a125c2df0496078c19b822f81da10e20b4c21b134e0abc0bd8f8713e205a4699853d049608bc4cd424b85be27fc26280a11a4905a610d8f8713e226c41258ba1122205a4435424b82f627b44d3873921f206f424d89e68437280c4e9817b13da21ac088845f106a279a0d0c1a110d507a62e181e8805b00b410d4241868e1a120efc4a90639062e2e481de819317940644017a1da415c5f280171f6a0e64012920b018602dc0bf800f23da) (ReplayFast.packedGroup 6 0x1e5423f429f825a349a004c5dd01c6177c004869b053e0aa42ee89010b7a171431786270bc218b4195832316f604441a990ef05ad00262ee890101c6177c31786270bc218b4004829f05520cac6578b7b1faa0ff214fc5dd04ee0a7c17083f28013038c2ef85c10b7a17748b88489054e0f9c004853e881317745a643fd983a04441a943f38b7a171489743e78bbe17744ad43e597b2163c5ee42d185f61c8a086c10d0f0902ae05582d08167158405943e387ca3eea175c2f505d50f860ea91ab05950f6e0ae87790e2e04b41aa90170b62469c88886e487ab2efc8bf40d182ba1de4096867501a2145c5da43c18ef205721add0f70d25043e240810e864b05a404b912d1e3900ae2c3835b12860c9401543b98c2e492a185c993058d0ade1f08164850b316c78b41d79b12360431d8d84839b32c40f9419d8ab6491a0c2c6170ed905c630086031bfd04960eb83c08023061400841098a76451c4d740e98212161c279815d0ef21b44074908f21ed03a6084819d024e28440928171151605743bc86d101d106d6508857f155d04260ae87790da2042407a81cb21ee29f2084c15d0ef21b4407a81cb21ee05c4084871715162a5c0e68226833b05c40ae87790da206d407a81cb0339027e04f895884f304bc87f41b58b0e13cc847817102ba1de4368819da1ee1aba0b8c4f302ba1de43688943039606d40b882bd020e036c0ae87790da2072c87b812d14f606720b8c15d0ef21b442798943039643dc0da8171025a35bc3e887fd0fe61f0401e8c0a82e313cc4a181dd036a072c0ae87790da221040b88611013e05743bc86d121ee248c3498219825a22a20dac109043213cc4a181dd02ba1de436881cb21ee1dfc35a812d100221040b88007036a0a2c1088168836b06d482a8b38836b049c0f781b482e313cc2ef85f302e2176a10cc10902ba1de436884f31286072c10c81711fd213cc8da85df087217447ed852b1fcd086601e815d0ef21b442798943039643dc53d832d132105c62ec82ad22450426279815d0ef21b44096916d128648f40848cb30af208640b885d90566268c0f04171996618c4311855722da1ca420e8c31023205c210cc943039643dc0cec92301a1042691e819d09e6250c8b6815d0ef21b440e590f70212119410c4109a1ee281c5308a5f14c60adc2c285b3021108660ae87790da2072c87b82b7111a16bc88681cb056e16cc87b8a0b150629c42c282bd202a18dc5b6819b124906761878ca700b105c68128c750aae13cc2ef85f303c2471c27d8359228e424c4d782a082972dd428a40f182ba1de4096867520ee2a92074d0f7057a044444640d1915216a42d990cc80e301c40a540c580e240ba05cc877154d01660b884f30aae495490a850f0c52132c068812d010645b407481f703f20d647ee853720d6086402c830b018a065c0ce8409076a02e202cc0f122e2016210cc81711aa3c647848f1b1e4639041dc856f169103a62ab84f301a2143c31484cb0c4649540b881cb025a177c2f9853b06b2424c2d191c904f245ac0788393102e27f44ce8219135103462ab80d1050a45b47ee8f4701d23d3c29b835909e60f541c1850f1e8218a41d784cb13920e4c13c85a287ab155c30580d1050a45b47ee8f4701d23d3c7a083af169903a629b855722da0d9c27984fd06f60dfc3058ddf165249547a092771c9e34e41dc8393103245c4074428581a2155c8b684f30be614ec7ee828506f6182c59492550f2249dc3078cb71e26295a142c5571e9e13cc29d916d1fba155c7a3916d09e649542878f410c1e18a41d78f1309962d22068c55722da0d641ab82851e9e00f41b384fd1ea60e0c7a08ddf074e00cc06889471e8d0a161bd803d1ea5077e1a681d50b020a142db85b90a1642540ef43d38b12027c67e43d1860a157a1e7c4cb0c5214421e0c58305390efe4a78ad0873302644e74339857a187436a869900f50bb65c18b6511c631f455042ab8bf21de436882ab057a2a4c17642ab8bf21de436890f712520aac54242ed825a17e43bc86d121ee24a455091e714e50aae08982bd1712432a08ec11d1b9d06be07a91a3200e250a0d0c1110cc906160c28203041e3c1a0c2cc951e5505ae1cc877c82bf31dc15e407b8a82436203bc10700f501ce0d0902480e301c4039807710aa05ac3bc910b02be20e20aec12d007a17f2092c1d102d101d6147816880e301d409287c9107e01cc03b807102b901d60d780751085057e24c882880eb01d40af876080eb2144322807300ee01d40c282ed0aee0aac42580f9107211d4402881c85db01cc03b88330932209a0c2c73102bf1b240af8184835f06bc039807700e20bb441f815d82ba105441642ed80e601dc41e869d1fe2125441c41af824a1f120c2c07300ea1ffc5338806824b21440af812500e601d40c28855100e1ffc17685eb105106164218855096a20a2092c07300ee01d409282f5035e428419c8245030a058c75543398bba19140d78f9b06723f743f4433980e201dc0c282f5035e42841218e31047e390c0b4807700e207f4104820b1c7235cc19c8e50830b0bd40d785dd0c8a3e6c8e091bf07ce06120d7c07700e201d480283bf186e06bc62143bfa1da401211bc0f910b10496092807300ee1f843ef888f0dc61ae43f184990fdd04963ff807300ea414c0e88124835f)))) (q (q (q (ReplayFast.packedGroup 6 0x4441424085970a02145e18985154502160428bae81a711a4113408581a6089c04281690a9a2eec31c8aa281a72f0c06982fb1545034e0428bc3002617c4923853d23c62eec0bd8bb903aa0c62067c2fb04d502160428a4300262edc067802b115617441238bb70056049c5e18b8501a62a8c093858905ea184c17d854504d5034e30e86cd0d260bb463e8b70819f2edc5d780131786033c11382b511ca2d9c64d8b84819f00ac0428a43024e2cc44a5802b010a290c0938baf16620fc42528bc3052e2e12042cbc304560c3c1df816903a207ac5514013819e00ac042822b1782034c0ae87790eb61b443a28777025a2f0c5df85e315a220dc5dd8bb70af616ac2778cdb03b2097c0ba8b310a8a45ec34b8345076e004c32840d39782034c0ae87790e8a04b407e82250396358c5dd40fd810a2f04069815d0ef21d6c3a2812d005605d45dd40d3976e033e067808597822f0c096910f0ef21b4404240cf97822f0c015812d024e03d40e590331545032e2c086130e4a0b8c50d40898696089a015c02b11c901f62ad85f1248d00ae4b7810b178600ac56890a31545016e096824b24f63e1a015c07d00b62f040ae8779011200ac48d83d4811301f402d8bc11786290c4aa8bb6810b290c0b49205154501f6042807d00b62f045e1812d153e25b464c810b11c1021602d8bc11786178c309815d0eee1de44b78aa317761324277923516cd01f602d8bc100fa027c0fa81cb1786178c09682aa80fb2ebc042807d1775021626880a080fb016c5e0812d178609ec1eb896e8057016c5e08bc30bc604b415581cb005607d2038c1a10e75016e02d8071023e0b7c26288e501fa0a02038c8e512de213c113805b175e2a8c37c816880b72464113900108ea34cc16f816911ca047c02d80fd191235fa018c159063500262f080090bba2282004c5df0bba01c4004803103b6356a018c0cb001300c41c280710012342c6ad803111ea32e4105816880e301c426f880880e300c403880e106fe4982038c07d00e20e0c018407d8c4e13a40508d5680e317742f0848080bf0da41134035920600ce0888b7c806305a40428071006a00c403e803300be305c5fe8c0104c6034c2ef81e3045614643d0830f03e6194c365829a80bf18b4004862f0bbe078c39e81ab0bba1784107820319a63374660856300be074c628813b0702335a02fc36704c2337411585df0bba17846678b5f0cba199c35b8687043a149c1c08ce119ae15941fb803d16f62f6c2638ba28067021400485df006a01f403880310bba30146728cc5148a081468885631a0200cc1b3851900120e04685808900be197482d81f2811300242ef85e10276074c62b4085806a00c400485df010a078c0dc8f8904561ecc02481690112341c6028cc51872340462b820507760db468882270ff604ec1c08d0a811305a404281b90f6601242ef81e304563e24038803500621774044820f0406334c6198ccf18a233743c983bb06da158c33987fb0d0e04ec2b2852707023572044c031010a3e240b485df03c608ac03880350bba305c5fe8bed182208143c983bb184219cc2b1868706ce15942938c24810b00d40b4807d80fa02145fc820319450216104898a80fb00246028ca903fe3312038c0350012177c2ee855d0a7e30846888cdd00c3080c0b440358012177c31785dd0c5a00d42ae853f18aa3084688806100e232f412a8209133501c600485df0c5e18b40db82a680c3177c11581e30012344465e822d19ed013616c8168806b018401a80310bbe14bc29b8c211aa6359402681690412349c65e8883069e0b141648d43189234dc64283bb02f201c2030c035001214bc6884035806200242ef862d00c2341c03e834f1a020f2c01a8c3880fb00240308c05195208340b44061802a00c460b85df0c5a05a41058bf9069e0f2c5f68c11006b0eec09684088063002414f803100c201f46028c1b17f200d4105808480fb0184018829f001201f46858ca91a02083428080858bbe17742f087bc80fb005401840618062177c2ee837b03b500d65fc8501182100c6018837b006217742f084e508f500c614f80310bbe17741be85628063308465e8d5b00fa4a3c0e08cbd0062002468880cf04120d9c03086630cf6197c85a862f0c4e18b42688401010a022411a8429027611c40fa8157006a045462481631939022627090ef1ac210f464240858c5e189c3168085046a07bc65e80091a22177c31785e10c5a09746248233011224ac515407d80fa089a102c009040e0814602429f859a0c8c14f837b1836002400a8d0a86470a7c1be837b1ab60b362ee85e111410a9e39e81e2853f177c1ee801f8bf60d7200ac20f02d1002600a801f0012177c2ee81cf03b6308200fc015003d01f61bc83711a85007e00482270bba17841fc84811a7e0dcc6ad401581960026004801500fa007c03c8c7318c50a260de8aa68383177c2ee85e1119a1f1c0ea81c11729002631786270bc218b4004811f005a0cac0978352805b038c166400980120a7c1c281570bba0b843d0802d187a23043f582890702347a144c5df0bba1784153890102d20754144402d8bba0b8429e83670bbe17841c08d1f054e24040b4802d0dde0a240e88a8c854f18bc313862d027204ec63c90ef06a50a7e2ee85e106560a9a004c5dd19220a7c00442a78336) (ReplayFast.packedGroup 6 0x2cc0cd810e8093018c02d80570bea022c078800d01b635bc07480490fba15844ae408b809e018c8c18169011605743bc86d10cea16cc30a917914b1022e1e0861b230626249328b7c80c7016c0278057024e031401e8b7d249e262202dc05701ea072c0278b4f00262d2c5df849f0431013e027812d221e1de4368816900b60af40e8925680b7018c0458057020e04bc06d805a80c7013c0458057025a41dc8ae835501e2037406d405b8c3a04b4266404f80ae013c04f80f50396022c096910f0ef21b44309835b01ea072c4a888a8809f022c027861d00b6018c2dd8a17152d018e096910f0ef22a54368921f055e260c031893a80b7015c096910f0f061b643bc86d100b6015c34980c51515013e02b808b025a443c3bc86d1009e03bc1dc801280b7016c9038ac681df24c402d895e809f178c309812d2232443c3bc8a9524ca260c49d893119323ccc0278fef084615b4173408b8116015c07a81cb025a40cc88787790da2178c309835b0255022e02b80ef00ae049c00980b3011604b402b85f50f0240ca045c1b501162a2a095c32d2231015e09580570285056e8878c0d0ef104ae02b8bdc80a71cd44f1805280c7018c17440f18bea03c40fa405ba1ee072c02d40f18b0e00345e640c5801a161c07487d6816717d400680b280b7016c07a405780ae16048a7816880ef0f64020405780ee2d3c2f1807709fa3f1402b8b4680ef01dc0ae87790da2099487b40778256075403b80c502ba1de40788bbf02b626942bd816c82b7004c2508904825704b40ae87790e8a358c55740f18b1602540788ec3217103c604a82f50b16041c6a881cb04ce009c85c407782ba1de438b8077044e004c2178bbf0eb61d1409680c515122a3c2bd81751766247a03bc0c5001a04ac0ae8779152a1b4403b875b0e8a04b4446817501e235440888a8881e305743bc875b025a03140958a950da201dc3a2817501e104ae006812f02ba1de41328d5081e307544d240c5875a05743bc8745025a43e46b18a54811f17440ad408b893a03c2028c1e10c460bcc045825d00de078431182f30116095420c825d011e2314115844100d20ffc0288263219e0c3c18f83ed001e0e6c8c791c121a2193c1e680c48117188c0f0808b05e604ac1338019218504ae037812a83c323d4034831f1fb6003a0ecc5d30c8633a20e1c1c3002507162b087b48383162c04841bf8a4a14b402041bb9e7e3ce42468eac835b02d400c82228357044474041a79b3212346f240b381d202ca03bd0f721fe072c03b417b801a02ca004c009066905e6004839e82b7002435f4159801207120a8c0091f95045600489ae821300246d140ed80120b0a075c00904a10076004801c81a3002429c40b7801215c2050c0091f35026e00484f8812700241fa40918012338a046c009067d01e6004824e80cf00240dd4047801218ca020c0090bb500ee49991031259003601d800d008210040d1403b808200ec15a82e1011900ee009861700f2003402082a50802100c1f7803b03c6486c66f8477022e046420d8067098a05e420390ef034e00a40c18d4b037e456412b8047018e264c0a8849b09b5011e26281e3014236c477081391d1d010603c800d08020fbc4278047008210ec4768013020e078c262809112021a6c0d68db11dc204e48778e8e812304b40ae87790da20c2c04389b308d61c7c5858a9a808f00340498091008e258c1c3820081271bf41c392748123003420183fb1ade0c2403c81e10fba06dc4ae83872032352c0c0835e811b45b40068221070e406407686fc80f300341bd8079178a1c3a03cc39d0c9501061bd800c806325a40ad8a98801b00342c583cb01260a446a787030c9611cc7e983aa801b002405b817b006245b42c385531fce0eac06180c1010a0034810902b0872174435f8d4b062e0b82006c5871ade45847c38321001900c67ed817b00620f1408a80410a7a03ac1ac841d00f200ec04d808d01220c247bd82a1032604ca04dd1590026185c04d80d10d360a745ed4041822a0f14020817b02120e3c075844509f601e48ac80310026185c7bd80910136195406886771fd606b435e84d9061504568ac80b702f600c4009855d0a7e1d9c0f1815902ba06b434d8ee481d740ac21c40b7822a3b0a020c17b006201bc1e58553078a15e43188391008201bc1e283ab11da3b0a020c06f002602dc03380410872103c5b5809b01d505ee90d8cdf083605ec020806f00ce42fc1e2417b88ee486c1c7855920560d1a0bcc1e3054a237c39981211d9d042608485270b3905663bc877b0da206141854109821204567ed85d68213002421c8ec30b9617442ea87bb06b214dc84981091a9503ae07881ad13a1026e253897123be25d2042c70501d604ca01fc3c907ba4612015c5f10b31004e08a80130056021417986471a660b7c01f81590a3205e4182819b080a05ec24b88d71f2214341b0915306c6009c00d80c3016e12240fd809b1a0a0ed44df417b8056004c08a8085007e0bcc3238179060a066c5988baf022a089c5e18b6704822e120bcc1590a32004c08a80850abe34ca0acc013010a34cc29e815917762edc551863902d105660098555177100fe139803f1fa1045608a801308f24004042c08515a104564728b85010a2b44009884f18b62d9c63e8aa2821711e444540fd8842)) (q (ReplayFast.packedGroup 6 0xc600182b5080900be0b481d51551000e07880c5000605b40b582fb0bd648e436984b90025000e009800301e605b40cd80f10972050a001c1690062000c2c3858903fe05ec2bc8056800700c42bc800303fe00ea001c0310116188c00180530126003401780831355014e045801301ba1314029800d0b16158c0ed804d03c63b92029c01301ba103c2bc815b00ee02ba01dc03b012100c604f8053010206d400980dd02b602bc018840f00ef3e5c096403b82ea05a2018c08100a606d4009815b015e131406e80311a8213041dd806f188d00c60408053036a004c0ad80af01e207bc100803b000617cc045812d010613bc1cb8357006201dc07a403181160ab45aa82190061027e0298081002606d40bd815b013e05d4048409f813e04ac58a81e88103000c6598081216502ce2628f4c8103000c65984f30296072c0298003196607bc20282010906119c6fb801300d6056c04080b280a7022c006824e805f043c0ed8248800702ec001805301de16240fa8185005e1ec4045812d09e20034040817b019214f41c0852102361d42017c003011602ec02980ef030a167400681f5019200bc009411b8116106c08d8674805f020401740ef8b120712001c08b04d2000c29e844303ea000c05d808b04d214f40c2859d001a0784064817d0a2613d40774003830a1674001808b04d200340f0837d070207cc5e2815d03e907ce649879914c905f60fa9025011609a400681e102bb0324077c013005f04b41d280dd098a056c7b7879b072e03ba001c2690176022c0c2859d1ed607d409684f1001a03247ee85211ee21d5435e8003204a0d941ee8f75075e0572001c08b030a167400182990a2605f423983830642122401781f284d302ec2b0826903da144a134d02506c1092601d81690f3a04b205dc53f007605a405d80c4816706f405940bf817e3fe2045c08b018a081c124816c84bf184c20885eb0ca1015e30f86c500ae4814062424d8c260b42124cc7d040108fe1138e7e83d313440ad870a83270bcc02340ad8ab2496405680d787ba41f2056c5590aaa09447c890010c0a4964323852f015a1edc0f4851f01ae0bcc24b8193010a098c8c580a904be0c94126823f04920e8a131c16104c303dc00941e98ab23e4480086050f6e147c92c81e90026035c0b081ba81af3f4c06b41e98ab24964056855504a23e4480086050f6e14bc28f89130c8e10e420e81e919b209847e981e300f2125c1da8243049205a44248b46815b156480086050a3e14bc1e280ad011e10e2130c097180e09a41328da71d1a04d472f425f83c602a43998ed484af03dc0ddc1bb044e2482128c55904a209567c8806884a317443029018836f1cf40db8846849f147c1e1803f807e1012125ceb71ee612347b642399d2e3d2c09c90bb1bb107766f8848d1bf107062be8ad881b71b6418a40af815e036c0ba81bc835f01ac0b440f784723d0a07ac10f0c2e0e5c7c980f4812306f406240538c9206bc02982f106a20f4c0c28cd080a703cc0d7819b038203dc08f81dd0b120bc402983b1012107060fa856101d206bc2c481850b3a359c04841af849e157429f81af038206142ce8d66835f14fc0fa803b01e606bc125424f807606d40b481f501e60ac2125c4ed049505f61b28025003605f2125d1f700ad050e0a180c5050e05b2123c4a9057607c4218420d841a124a079c19b01e604ba120ce031022367a079d259033603ca11ccf4d091a3aba07ac0f51eee05b20bac1d5007502ae92c80aa81d308d40b440dd82ea037425880e882b7126c24f815a844f0db411342358a8e089a119c54d044d08b61b58226844b0dcc113422386ea089a110c457044d08762278226843317ac21b40b1894602c2106c4fd0909082e22383de840f1274009410f802612840a140bb8c7204b2041c083017604b4087803a840b2a9c4c981bc80cf019c1ca410f8c72043a01dc03b17b500c601d8030840300ec48041ff80761ba2001c03b000507d601d8be083e700ec3d441ef807619aa0f0c03b144d06d601d8c6c835f00ec2cb40f3807603ca0c2c03b066505ee01d8bbc82eb00ec4bd416d80762e8a0b5c03b15b9057601d8b4c82b700ec59e41438076261a096c03b17cd04ae01d89ee821f00ec3ed40f580762f42078c03b17d503be01d8b5081d300ec5d340dd80762f5206dc03b14fd031601d8ab2817700ec40140b3807626a2057c03b1391027e01d89de811700ec5bd40818076486202dc11118cd015e01d8a5a809f0f945eb404981aa14740b5403d94a20a3c56b403b80ae03a4009805700b600ec0d781cb009217d40bd815d0ef21b44163877b06b6061201dc03b177e01244b9815d0ef21b4402d8057025a03c401e90170396013a01dc03b177e05743bc86d100b6012402b812d01e2072c163815b009f013c54982bc8077178c0ae87771f06016c0248057025a03c401e87d903961d3c01d892e80b7016c01e808080b705743bc805b0da209e454540818092016c09680bb131225e4024805b18b642345b1827b2235016e02b804918b600f41ed8bbf00b5018e87b888c80b705743bc86d118b6049c07a81cb06b619d2027c0f503960d6a024c05700b6161c04580af01020124031804f02d205743bc86c1013e066c094409fa30629740e88238811717d4096805701d2016c2b0803d0092) (ReplayFast.packedGroup 6 0x44a208dc00705f902960528ba48153000c0038236805b001c016407980f2046c5b680a90af62de203cc07902362db4054c003000e2dcc0b488cb00fa01ac07480a9120e0a945188dcd03a22dd476540a980061914092885c80f303a4003800302362db42f881690256075446584fd0c8a2b1c096806b1f2202a408084bd1b5a111451880a10bf601e42748b1b0d7609c2096c00323c62ddc3838a8a8257000c29e9247046504967c884bc8237001c08d84d118b62b1c4ea82fb1515046e465845316b9042e0038c8e81ef001c5654053800e014a071cf591e523c147428df71d4a16540aa40a9800600546fd86051bed0276003809c802b001c05480e31c7a005479840e38216000a00ac015111a240c17d8007002a2272024c04903c502ce0278089191502a60548f4b1f22376403f8f3a815302cc054801501c502ce23e80a9800611d40098015007602ca00ac0150a3e000c00a80f7023602a411c812508ea137c1778260824b001c07b811b0152068c6758fbb04c5034e15d80d316d903de00380030302046c6ec801521c243bc0998e73004a04ec7a580f708ea33ac1ae40f7802a11f426f80130a3e03da00ac003000e049408d8dd921de39cc09d8014824b000c003811b1bb23a5c09c80159e9611e417e8f1d070200547a7411b800634747c8810b000e000c7c888ed00de068c7fb925124a621ec0c1802b0ab20192078c88b0005038e001811b01e239cc071888a8237001c090873681e3000c08f90a70c8a347442e80a11e76083423c91e30ece13a2071c003000e11e43228d1d02363c7415281cf05fe03c407180a1033d046e0b48f911bb244b408d820f0412030c7a78ced1da9046e6ec912d041e0ecc7a740f18006191425e812f10ba03c2087c00700d602046ef4067800e000c2f780670866152a07ac00703c6031c09482a5195503ce00381e3018e04a41528ecc81df03bc46e821d11e503be11080d3172103761ae801b1fa2037400940e9800e2b1c0978b7d013f428c545408b800e241a043c1a3000f000c16f8007013e04bc0b48003200203a4003809f023e021c079808a810f000c07780f508224004222809f021e316c216871d0d8a021a087c003000e027c08f80e92002246444f8d7f1b1e39bc1138e7281eb027c4658003013e03a4003811f0116246407a809f16f903d604f8b6d01de001c08f84b5035239d2077c00301de4004079c3811a65022e44f808a81df000c0b4809f000e047c074900108fa03cc44f8d7f00d62362074c00302d2309c1de8007013e047c09780e901de23da074c00301d2027c003812f023e0ef40448e6e81d3000c04f8007025e047c0b483bd01de232a05dc0890299022e0358d7e80a317a42f58b98800f027c0cd8c5b000e02ec0458a8b000e043c05d8003013e066c62d808b0c2634cc29e8051163603a45b9821b02d103a60018d33032e4004426838d01d101460018d330a7a17c404f819b18b60bcc323805116f228c4092821501ea2dca05dc003021e001c3098d330a7a17c404f819b18b60bcc323888d0176014447e887d024a085447b80f583b20c1205dc0030a7a027c62d80bb0ab6313c07a40bb800622ec04f88cb18b64004222809703e2137439d87170175001e4818ab50336027c62d8b7d0006186480084450c8e044405790ff000e064c7f59222821f027c0cd8c5b16da2a9c157810f11e6438c5c8410f833623bc001809f16da316c80084450c8e044405790ff000e064c7f58579096d022e0018613200211143238111015e4214003808a81d306bc00180e9013e066c62d9001088a37640578b6d23722c6a07ac1690c260b2c47b40e98006400407483871a6503c61068f3a81df01ac7c88d7e81d3000c04f9001033611f2028c0030c8e014405040e18b0e1f5a05dc003200211142098012815b188c0348d1d01aa03843a1409f8006400423b8f910006004c04f80ad2002181405d847724b21314074851f06c60d840608025029e095a074c0032002027c30280e9015a08bc0019001013e181423b806924b203a405686470abe10145d48b2c81d3000c800809f08ee02b405d814506c1037628f835d018a00940a940bb800602ec69940c98712123c11684bc818b031406480dd01d208940ee8d9a81d33d6c2468eb281bb00dc11681a68193032401b822d1bd503266fc82251ec10316120872f044e092a05dc00305e6400423b92590c8e181405680bb018a0f4420240c58006400423b8f910c0a02b43af836100263b0c00184770a3e05840dd82628177000c800847704a9027e6998002811715e40c94081800614f4040862900550206001853d0102022c04f80830a82024428785c90b3218ac615818b15d2068a057c111034206ca04fc0030a7a182c0458c5b010211f402c8091000614f4305844503aa024c5d28b5d0c26044414a84ff2079024e0498ac718fa29a2049c45d16fa2614545409196e62e4c64d8bdc8117000c040853d0116020c2f7860b0b3211dc314823301222e4c56a8bdd130a2aa2048cf7f0005022e001853d01d211dc49c408397c62b5c5cc898515590206040808318b502060408b6d0107000c29e85f10056164c3148477046603a45e38b59179502065c6807798fa2a9a01dc03b23fa23ca01dc4b90075015e00185ef011a107c0a8405382c2068a01dc4b311a5))) (q (q (ReplayFast.packedGroup 6 0xac315802100ca020c04290eb0b9a062406d4085831a0a02041c2cf01a10196018806903b217640ff80ea8077008c01d852f011d00ee01d8005087211f201dc023006214bc047800502b614bc09c801500d2076405b81b1014204c408d8d048063008c0438f9102aa010c015402781860724032402383b20ac401d810500620a6c0ff8005036a062c08d81fb0046009c1598549083e010201dc1ff03ca336201cc03b111a3ac479a82e51e2100c601884fd0072157c7c883768073001423e83ef015a0ca43b2808503260192018c08301ce00c407080a4806303bc0788005010611f407380e10062005401c819b130a21da041c0f101de039c00281b518b6021c04180932112232c48188fd041602c41f781731a9e2dc2049cbbf02a200140da80f316fa2fa404990e5039615f42a140f381e6068c0ae858f123903ce25a8005088a261426c873b0e2e33fc54540f181de039c078859d0f0e2f3c28f926d1e923f9c571801281e323bc00281b502a203fc01581cb235d03be5c68ba5173203bc2c78b9c81df014400284450385039e5e380df000a06d4048c09111ed037e0ff836281b7147c06cc0c5002502fe4bb8336814b2f4c20291250029027662785810121026e1618127234a421a02acd4f03c5010e03788ed0521001e0038168807f33fc22e80af0e3a082406d403d83c61ccc0908ec6803700f40b44005800a07140f78155017e052a002c03f01e207fc0ec814d02a214f4078801b000a0204009915900a2010c3098c5b0f3619548b1804f1fd60f82021c4b90149006e00d81c903b2052c00d829f0186053401f81510c5618843148055239204240bc401b83b2053401f804306fa006a021c03f03b20e140a6401b803600fc021805501360d9200dc1d9029a00fc0a88043029618ac314805501e20a5c8a983650786009c00d85fb04ce412406c828105a500fe078803e813705a41c98d0502a217ea02ac05501360a5c14f85288137026c0ec814b0c5618a40a680f1013a06da04dc1d9029a03c462a8155007d01560ec814b029a18a431580550a5e315202ac25b04b209dc676400585c6037c0218be301be03c40a8853d000a05a45ee8bd3174a07542238b7d001a026c19880550089037e06f800581e2001206fc0f101dd02fe0ed803e813b054401f409b802a10141be82e280ab1354002404981364652021c15503dd00fe01f80050086101406a851f076a2c9410e8b3a808700fc06a851f0c1100fe01f926d044e005201fc1c5029618a4113803e800b00140218048807f00fc00a4049838a052c315862903de055414a8169009214bc90440499e3e03540248ed704ba43e41534043800a07bc0aa81c502960a7c0738015044e037c28e80d50559001602a8f5105aa02fc0be82e11eaa348c0798169000a3c3c00a8d2107c63d143c3856f05ce07647a9814b008618a41e18b46808700e410d8151009d001678f8c55000a027490486c70a36010c0dc8f5302a2079a0a0c58f02b903ce16a80bf251a3e8c0c8818f00c9027690481410d8d01562ce82e71ea612bc8a981d9029618a431582e906c60d9402a8151004e17ec4a2809d1d3a03ca174cf3d1e8a0f7400a83c3075e2cec59284b5169d015679e91531e8a0d8c1b2815106fa0e142fd80151bb62e7c02a42e78a7a0b8e0ec814c85c302fc5f94227844e017c1118dd4844f3cf41138dda820b09a41694103820a040c02042df80be088c511401182d20c9c00842d191b608120d8c15303610b368928bd2837f0b040df407380e60e52165c2c101a10b1e2ec80ea84fb01ac0698df681032f141b24007800e0202049c0070125020e003808284a3001c13e400384a2000a0e0c007038101f603e8002807b001c01e42c5800e1d1a015c02b000506760ce8002815702ac001417182e2000a08ec11d00050b0e1e780028393001c0e44189800e062215ac007118d087e003821e8563001c7fb4029800e00a207cc0f90005048e00381228253001c0944121800e0482156c00712690aae00180070a950aa60038948854f001c42c42a5800e38f2150c0072389071e00381c6853f001c245429d800e22da14dc0070b490a6600388fa852f001c17f429589d6000a148c00710f5039e00380e6850f20bc00142858996000a140c0070e550196032800284f7001c3a54279800e2dba139c007105509c60038ba084d7001c57b4269800e2e6a131c0071369098615a800284af22ac00142558df6000a127c0070d11069600381a48497001c17c4249800e3522120d263000508e60039050846f001c929422f800e4942112d247000508660038890842b001c8c9420f890e000a106c00713d10806850800283ff001c67541f5800e1c9a0f9c635000507be305800283d311e400141e18b7e000a0eec6010005076e322800283b317c400141c58bde000a0dac477000506ce0038ac28353001c52f41a7800e24f20d1c007158d067e0038abe8337001c5604197800e24ea0c9c007061906160038ad482fb001c154417b800e224a0bac00710b505b6003889c82d7001c44c4161800e226a0aec00715b1056e2aa800282ab15640014153800e0a920a8c55b0005053e3028002829b164c001414b8b22000a0a2c00710dd050e0038ad28277001c56f41398bfe000a099c603000504b623a80028257001c5344125800e) (ReplayFast.packedGroup 6 0x4a40118168807f068c02c9168805307dc008801d004a021c0038445007e00a408c800518b6041c31185790596103c02080438c2603d2020c67514121bcc025403f820e15e408b8c5b177e0b446528013189a12c46338a82804b004400e81ff0562001c01281b51f22032408d85a300ce3eec27d822904a643b406d4025803a021c6a7801d000e00945be81a316da05a4048803795160754572402580220074003844518b6009401f861300822a9c1a18036808305a4048809d101e0d340ea85b50e4900fe0b489030222077c5ee4025804a05a459f8b27117e00fc0d940259f8a184c8428111116a02c4458401d800e00440e2822509be3e4428f80d902fe147c06c80c9147205a40128fd5003a0d7414f828c8077014c85d80c4806f016c126816a800f00ec00884f30082001c15081b518b607fc01b8cb30a2649542bc86310396409447a87dd177e02fc14483a70cb2336410b81630476010c8e581a28087472c02c8b1d14e20e845884041800a004401d81ff056200dc279813302463e4402080c90b460d7427d8513004a106c0398ec28083004423e803b802207141128f91038a02ac1128d6d088a2efc0b4803b00822234090817322d20c548db86f30da2481443984a910e901065df8153088a01ac02091a900ae11048b48159236e37045b48cbe808301ac088813d0d1a1a3c36886f7082e495a01dc1a301ee00ec0358111027a1a34368871721fe320c25491b7035100ee4468121028a0c0c0b0403780220714043821f04d6089426f80dc802300dc0e281e103b618ac3148279010e0ac401d8011008209c409380951a9e074c0b7817f1f09010600881c503c2076c043804305420e3a008c1c503c2076c0ff8621058e00140e281e103b600ec08d8087008618841658010807707140f081db03fe00ec0e281e10c4240640e282c6807700dc0e281e10c5618a413c81db010e2fc40ff82b10c4200343b782a10082303c7bd85a309f500de0e281e103b600dc01d800d054210ec476838e807700dc0e281e1009200ea02cc1a300af01d4518404983b6021c06a90bb052100f603c88ce806f07140f081db02a6021c021804901ae0c9c01b8121007a05a201bcdcf1e5200dc795404b834628c403a8314809307140f081db03fe3eec0438043042a055c158815318b618a41c78cb301ca078c0a48845009205a414c8b870e6606f47668e8b1d9e3a9c21e80a2809307140f086291966076c021838f07de316c1689159177e28341a0845f16b900f60ec81e103b6035c035803b01a609f46ff822d1bd100ee0ec81e103b607fc7dd80d70876014c06d403180d6360c6be82bb011500ae0ad802b03c6054c297831c805710ec002815503ba00c4015826b02ca14bc0d2802d04d203a435482bb0076038c11f8d82806300c4050858b010e0694100826901321aa401c803b035e360a01dc6950c1a0bec1284039857603a2018c4bf220e0f1a015c02b0876149c018819905ea08ac01d8039000a056c0fc81f7037e0494311873c80733f7411e80388077065417a81d904c6083420c82dd0ba60804121831c807305540d781550a3200e415d882516fa01e402f82df039a36ea01cc8d1171e07346de403185ea00c40b785d503b2174408185d90876015a018c00500560bd42e8820102b6077421d819502ae05548768245002600c415b81651f4e0724354803902d2225c03588d11b060b6c6ce40398d5200e425c823880731aa401c806b03ae017409b8d94807308c413982bb1ec900c651f84e88057055406b8d4f0876055429780d318b6035c08d82a501c61aa41668131017201ac17d80af0345009e6d48edb00fe3b72011c00502420aa403a8027148e008c0ce81db005628c409680f915d500ae08890a2804f261414e4023855e0bec16c8656804301d4508400b97ba428c5544001800a047c154822b025e002c010808702a601d40b4800103c60b6472e4001845606740358d7d01aa3f440368b75035a0002010c22b025e05a4005828f023e054c62c886501d2074411581730f1d002e005816c802b057c07b400b82d204bc0e882bd0dae1aac0d180f7196a065a003c15123690016003800503d23e44002800703d20a1c0b4800b0abe01a40ec852f0a46149c00a820f0bf6341414b9049009100560ec80c103920122005c069000e00140f481db03b20a14005836301820454013400b83b60a1400281e903d9001e0438021006201a40118007001600543b2803900761494015862b0501005600a803d030e063c009851f037500f603480390a6600ee0ec81148073076401d400b800e0084011800505a6048c00a8039012e026c6a7800a8073008c003803100420b4c297810f02d1002e0a9803c800f002c01080310046076402c815509f6085401c90e105ae0d5c8d0813f005618ac314811b21da014c02581cb05261cf4109800720a62232003c007112900e60118155005618ac01c8181050100e60028021036a008c0aa802b0216046c005806503b218ac10a862900b2316c22282d305ae004c30b8357234244e42cd8fc5007206dc1028007194a3c847ab8f370c7604a2032c37b0009002e01081d900ca002c169803100d2451c08a40658a6e008a01dc00b02290086011802102aa00ac31581830502064c0fa81f90b9a43aa010c005024600c403480230076)) (q (ReplayFast.packedGroup 6 0x4440978b5d004e2de40158b1b00521b3430987891fe21244009402b824e09c427280548053000c8f44027800605a400a80190222009c0d14025893e004a00ec0030032184c00a811118b600748d4803e803b000c00a812f0222068c62d80190c260bd400e8b730b12049c54586cd019d00760018169006e068a00cc003006600560018025002a07640d181db025609540094015800600940d1802902d200640c281d5002900660018025034600a422f8c5b003200ac00e81c10336049c0cb810d01ed00ae0018025034600a422f8c5b04f60062014c143004b00ac0148025171a000c62d807680570764112802a805b12ac057402b8052007401590a300520aec54b8aaf005a18742bd845d1552072c93a402d840e0062015c0030576428c3498cbf003100a6001809f0039009e02c8a3103a207ac5454025803a009400e845f106a004a012c003013d008e11980ba803b000c5be8ba5089a2ad433f8012803342142d885b318fd0036074800380460064130800d036a10ec0098fc5020e000c0b481d5155600745a140038032098400181f300460144012816903aa2f5a012c00502d200bc0ea8d190309008e00c8261000607cc00681b50876004c08381691f8a008c0de8aa90c2e221478b40238c3a127c15e86d50d32008c53c807b14ed008e011807b1681008e5f190a3033d00660ec80010032090406f40198002001c57540098002037a001c1db03fe000c0008080800b00142c78519001205440b4815d009e07545728aae8013418c2c78009000a001c29e851902ba05a452a806b051e074410886b30da20af408381110876322a004c519211200640b4806b001100667e8806d00de2dd40e78019016a09ba004c009000a001c28c858d00461d7c02e40238b1e08845ce40098012163c55740098b1e00140b482f7000e1464157815d11fa20ec5208a5513060c445a3800907ca05445758b79095207c415d8af2801316043834005800a05a40128235004605040048027025e00ac035811100522dcc13f810104e228c2015c8f7119607540448ede804f14640b48235113e009c8cd836301860a7c1b740299f2237b2013cd871d0201ac47b80891195002600280250046074c0b482350b1e14640598b79035623f2002c169004a08d4011858f16f223f4088806b0576009c0e58b75057a00146c386d700121aac1238b46804f05a447e806b046a146444f8db303a2340c52a4025804a008c28c8c70804b009403e8519211205040118c5b0a321e1c22f8027034218ec0a3402788be01c469d4025804605a40a0858f0a32013c5bc81d9044a23f40ea81110f0e354422f86f30e7634ec31d8312804702ac0a0858f0a322e743c38985155d007e2268a3a803b127c633400582e20012008c1dd0009001e0a78004800704cc0024001800a001c0a780012032106c0114001800a0004008800702aa3e4428c85270a5e000c0128027003e00a40a98fad04ea08ac7ee801d1b8a288c0e6401d84463d8c78a801d1eb500a66e582231e49009e78082231b75007e00280250006001c0a781551f2200440ee806102d207f46d5801f07d213a4193401f800e05540ad801e804b00140018007029e05547c8852f1bd23c0c012816904063c9a012c005000e00042938003029e3d9c2978f030a320a2c0a98fad186a08ac7ee8f5d003b15bc0e64003800e056c0aa801d00030014008800702aa3e440a78001097e12f402f848e800305a400280250006001c0aa8f91029e047c0168001004e204c018887c804f0014003814f004a009c0ee8011058a03ea013c087004b0014003815500220774050815b0a3e01541e2816702c600140038155029e3e440a9815b038a008c076808d00560afc0ac81210e6622347538ec105ca009a011c0050022001c0aa81dd029e1d641ae84e903fd000e002800702aa053c5e28003087640ac1974003800a001c00181dd073100460028011000e053c5e2864c8023001c00880e50479008603582bb1bd1007613f8b4103e22dca008c3dd004200740084021800a001c62281551f22056c0a780210046078c0268ecd00fe3692011c0050042001c622815b03c6008c764816903a2292a011c005000e056c01081e3188a43e4764402180b20014003815503ba053c05480890c0e04a400982b504da12e47b2401d800a001c0aa8f9102b6077405082710026029c2fd83aa80230014003815501ae181c7c8815b03ba053c127811f005603a42d0888d177e0abc05e8864800f0044003837b0245001e00e82a50562009400381ff038a008401182dd0b461732011c00503c60ac41518237060d00860028029003a00440108301056200941518625000e07fc22282c905960aac1ae91590706008a010c0050022007415881ff0266008402390431c5e0cec9054021804200a6008801d03fe3eec1ab833d067611f421c803b0025008600e8087005200840028025000e078c00e82b10546021c183802980de23b4117817f02dd008600282c90af2004400e82b1004a0a8c00384450042008e62d81e300860b4401f8655194a3fac0098c4d096604a40638da51d1604d4031402183ee007410a802100521f9a010c0050582188c008801d03fe071401081b501d5008601280290af20074043800718b6010c01f804303c62c5c010824b01fa02fa010d1690042) (q (ReplayFast.packedGroup 5 0x66001815701d2044c01180191206005e15d80168033008c00980070a32001400c801d8b3a3a1a00cc26d0576236200bc06b0059005600a8a5d001e00540b4812903a2000c009853d006a2f7448182bd00461b540358a90802b05a400b80050a3200740128013004614f40038015019a0bec44682bb005d00560098007004614641478299002a007c0358018804b007400b800f054e00ac08880248057003c47b402585b2253200ec01d002e0014012811102d900960018013000e14f40a980230a3200940e581d1028a0aec035802b002a00c470088a523364672012c16d0006004c003853d02a6008c28c82bb00d600ac00a80311b5e466c3ee8c7507d500760078184802f05a400b80030a9d005e00181a3000a17a443f8a8a801f000c00b800f02d215040ea8b1b0b020094022400f82d2004400180170346007400285e90a82075443f8033001a028454483190eba0bdc1c8800e8067000c00b81a3003a00142f481d510fe000c0d183a91415007600b800316f9005e27e81690066041c088801710ce00ec44082f5006e22fc00e809504e205bc7ea8195147100de0b481d50a8212a401b403b8b061c1c4464017802e00142f48033022205a40ea888d00c621fc36a8ca10289005e008803b0066041c17a803f0142025400b816e807f00142f48033022205a40ea8541111a018c43f86d502f61a640bb40118022004a01dc0330226044443240378b020112019c169006e15040ea8d5109da00cc481403782d200ec2a081d51aa213b401b844d174a00ce2f480328077075419c40378a8207546a884ed0b5a0af436b86ab19062e94019c751000a1482017c06b005700ac12481cf1c0100ae796896b023900a62af8012804f0554009402382a2004a00cc59d1c01005647a8f9102520004090801302a2005400d8169053a000c02c800502d2004c003844d05b23b8a00ac0010b39004e00180150046240c46588d90bd6223415782fb00260ae443486cf1f06097c31f856d11f9004e0018023002a240c00c88d9004e223417d81db03b20784097802b1176004c47e857d0cb5009e00a887d1206009c011401980460054481801910fa009e0b4812103a207ac44640198006006400a890311de232c47e8027024e2dc405888d8804f000c00a88ef1196240c0978d3d11b1008e00a816c8033000c00a8903119623dc132801911763efc25480ca8033005447b826502d2006409081c700020d2200cc0150032240c0b682eb111900762c5809505ea05bc15881ff201e211200cc015001a0064255811311ee00340ec816900460894043401990ca005600181d9003a076c0f08019002a) (ReplayFast.packedGroup 4 0x2009c002800311f20444003800b0012428c0028aac801300145f1400780460006000801302b6001447c80090002004c0ad80070a7a05a4002806b00060aec00b898105063e4412b801b02a60472001c00316ed00060008028801706140b480130a7a04ac31c815c800b003c00581850006002c0d18169004600540028127033607c4009800702da3e440104005800a003c0058184800b0034001800b0346044c00980070046146408f8011003a001409d401180060862006c00302d2004c00380230016068c28c817504a2047c0d3806b057600146c1896b1d0d002e006800b002a003c4bf8519002600a42ce804f002200645ee4011802202841c584c280333f1400c8b2b00062dca00cc24d15510036001800b002a008c00c801f004a00340938097080a00f481b88ee801b003422d8860804b008c7c88025001a09b442f40258a32095c2ce90890985007e0018019002a008c28c82bb01a63e4400f82571916214a00fc003004600e200cc00302d2004c00380150046002c00c806b003e3e4425f8257023e360c088800c803f05a40118015001600640358519003e00140118013000e3e4461f8e00803f000c62d802300d602bc5be40198022004c003802310ca0a0c42e400b8006003c0b48157023e006407481130015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30210 : (runProg 6 (evenMask 217) (s30210,get4 s30210 0) p30210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h109 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s30210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,(R (R (R Z5190 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨Z2067,Z5982,Z2067,Z2067⟩,⟨Z3115,Z6880,Z3115,Z3115⟩⟩,⟨⟨Z247,(R (R Z4783 u76 76) u127 127),Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R Z5541 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6216,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3413,(R Z7150 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1569,(R (R Z5690 u56 56) u120 120),Z1569,Z1569⟩,⟨Z2576,(R Z6502 u98 98),Z2576,Z2576⟩,⟨Z3637,(R Z7607 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5048 u56 56) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u99 Z1852 99),(R (R Z5790 u107 107) u109 109),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u62 Z2789 62),Z6739,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4589 u107 107) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,Z5258,Z1049,Z1049⟩,⟨Z2136,Z6022,Z2136,Z2136⟩,⟨(R u126 Z3195 126),Z6899,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4839 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1222,Z1222⟩,⟨(R u62 Z2358 62),Z6292,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,(R Z7267 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4967 u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1639,(R Z5718 u107 107),Z1639,Z1639⟩,⟨(R Z2634 u35 35),(R Z6555 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3719,(R Z7695 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5105 u84 84) u93 93),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1895,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),Z6793,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z3962 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4648 u109 109) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z5288 u109 109) u117 117),Z1108,Z1108⟩,⟨Z2208,Z6068,Z2208,Z2208⟩,⟨(R Z3234 u64 64),(R Z6982 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4859 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1369 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2425,Z6402,Z2425,Z2425⟩,⟨Z3528,Z7501,Z3528,Z3528⟩⟩,⟨⟨Z606,(R Z4994 u109 109),Z606,Z606⟩,⟨(R u65 Z1703 65),(R (R Z5740 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,(R Z6620 u98 98),Z2670,Z2670⟩,⟨Z3763,(R (R Z7746 u28 28) u98 98),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R Z5141 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z6818,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨Z164,(R Z4744 u76 76),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5511 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2256,Z6136,Z2256,Z2256⟩,⟨Z3353,Z7096,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4877 u76 76) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5653,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2489 80),Z6446,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3594,Z7561,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z679 80),Z5019,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R Z5760 u107 107) u127 127),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6702,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3809,(R Z7809 u98 98),Z3809,Z3809⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5164 u84 84) u107 107) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R (R Z5866 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4460 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R Z5224 u93 93),Z982,Z982⟩,⟨(R Z2080 u120 120),(R Z5990 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3119,Z6885,Z3119,Z3119⟩⟩,⟨⟨Z270,(R (R Z4819 u76 76) u93 93),Z270,Z270⟩,⟨Z1177,(R (R Z5547 u93 93) u117 117),Z1177,Z1177⟩,⟨Z2304,Z6240,Z2304,Z2304⟩,⟨Z3428,Z7203,Z3428,Z3428⟩⟩,⟨⟨(R u26 Z443 26),(R Z4911 u84 84),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u91 Z1584 91),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2584 u58 58),Z6516,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3668,(R Z7633 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1862,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1862,Z1862⟩,⟨(R u126 Z2816 126),Z6747,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4611 u56 56) u107 107) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5267 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z6906,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5574 u56 56) u93 93) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2365 62),Z6358,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3500,(R Z7322 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z500,(R (R Z4971 u93 93) u109 109),Z500,Z500⟩,⟨(R u80 Z1646 80),(R Z5725 u109 109),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2646,(R Z6564 u28 28),Z2646,Z2646⟩,⟨Z3733,Z7723,Z3733,Z3733⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5113 u84 84) u93 93),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5817 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2938 57),Z6797,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4684 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,Z5296,Z1115,Z1115⟩,⟨Z2244,Z6094,Z2244,Z2244⟩,⟨(R u126 Z3306 126),(R (R Z6993 u28 28) u98 98),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4864 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1375 91),(R Z5616 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6410 u28 28),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3546,(R Z7514 u98 98),Z3546,Z3546⟩⟩,⟨⟨Z621,(R Z5004 u109 109),Z621,Z621⟩,⟨Z1724,(R Z5748 u117 117),Z1724,Z1724⟩,⟨Z2680,Z6660,Z2680,Z2680⟩,⟨Z3780,(R Z7758 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z859,(R Z5146 u84 84),Z859,Z859⟩,⟨(R (R Z1975 u98 98) u110 110),Z5841,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u121 Z2955 121),(R Z6829 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4751 u76 76) u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1141 7),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2260,Z6162,Z2260,Z2260⟩,⟨Z3372,Z7114,Z3372,Z3372⟩⟩,⟨⟨Z387,(R (R (R Z4882 u76 76) u109 109) u127 127),Z387,Z387⟩,⟨(R Z1469 u30 30),(R Z5663 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2501 u110 110),(R Z6456 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3609,(R Z7568 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u80 Z690 80),(R Z5027 u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1829,Z5768,Z1829,Z1829⟩,⟨Z2729,Z6713,Z2729,Z2729⟩,⟨Z3825,(R Z7815 u98 98),Z3825,Z3825⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3029 57),(R Z6859 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4528,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z996 u28 28),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),(R Z5998 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3124,Z6890,Z3124,Z3124⟩⟩,⟨⟨Z291,(R Z4826 u76 76),Z291,Z291⟩,⟨Z1194,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1194,Z1194⟩,⟨Z2316,(R Z6256 u28 28),Z2316,Z2316⟩,⟨Z3441,(R Z7217 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5708 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2608,Z6526,Z2608,Z2608⟩,⟨Z3691,(R Z7649 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5065 u84 84) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R (R Z5801 u107 107) u127 127),Z1871,Z1871⟩,⟨Z2837,Z6753,Z2837,Z2837⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4627 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R (R Z5274 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z2162 u58 58),Z6048,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3208 126),Z6953,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4850 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2402,(R Z6364 u28 28),Z2402,Z2402⟩,⟨Z3506,(R Z7359 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1654,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1654,Z1654⟩,⟨(R u99 Z2651 99),Z6584,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3741,(R Z7736 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1926,(R Z5821 u109 109),Z1926,Z1926⟩,⟨(R u57 Z2943 57),Z6803,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R (R Z5304 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨Z3321,Z7025,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1384 91),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3564,Z7520,Z3564,Z3564⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5009 u56 56) u120 120),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1735,(R Z5752 u127 127),Z1735,Z1735⟩,⟨(R Z2689 u56 56),Z6680,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3786,(R Z7763 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u26 Z875 26),(R Z5151 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1986 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),Z6837,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4772 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5532 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2268,Z6180,Z2268,Z2268⟩,⟨Z3378,(R Z7131 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z404 1),(R Z4887 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1541 126),(R Z5671 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),Z6476,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7588 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z705,(R Z5034 u109 109),Z705,Z705⟩,⟨Z1833,(R Z5773 u127 127),Z1833,Z1833⟩,⟨Z2738,(R Z6723 u98 98),Z2738,Z2738⟩,⟨Z3837,Z7842,Z3837,Z3837⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2041,Z5960,Z2041,Z2041⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6869,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4375 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,(R (R Z5244 u56 56) u120 120),Z1041,Z1041⟩,⟨(R u57 Z2102 57),Z6012,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6895,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z295,(R Z4831 u76 76),Z295,Z295⟩,⟨(R Z1205 u56 56),(R (R Z5557 u93 93) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2321,Z6280,Z2321,Z2321⟩,⟨Z3447,(R Z7254 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z484,Z4927,Z484,Z484⟩,⟨Z1634,(R Z5713 u117 117),Z1634,Z1634⟩,⟨Z2613,(R (R Z6538 u28 28) u98 98),Z2613,Z2613⟩,⟨Z3710,(R (R Z7689 u28 28) u98 98),Z3710,Z3710⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5069 u84 84) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1885,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1885,Z1885⟩,⟨(R Z2849 u56 56),(R Z6771 u98 98),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),(R Z5280 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2187 u98 98) u110 110),Z6058,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3230,Z6965,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4855 u76 76) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5589 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2413,Z6386,Z2413,Z2413⟩,⟨Z3519,Z7490,Z3519,Z3519⟩⟩,⟨⟨Z555,(R Z4987 u117 117),Z555,Z555⟩,⟨(R u1 Z1678 1),(R Z5734 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u99 Z2659 99),Z6596,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3758,(R (R Z7742 u28 28) u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z160,(R (R Z4737 u76 76) u93 93),Z160,Z160⟩,⟨Z1126,(R (R Z5309 u117 117) u127 127),Z1126,Z1126⟩,⟨Z2252,Z6127,Z2252,Z2252⟩,⟨Z3337,Z7082,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1391 91),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6436,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3570,(R Z7529 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z657,(R Z5013 u109 109),Z657,Z657⟩,⟨(R u99 Z1797 99),(R Z5756 u107 107),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2700,Z6692,Z2700,Z2700⟩,⟨Z3800,Z7787,Z3800,Z3800⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5158 u84 84) u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1997 7),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z6843 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5537 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2285,(R Z6194 u28 28),Z2285,Z2285⟩,⟨Z3385,Z7141,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1556,(R (R Z5679 u107 107) u127 127),Z1556,Z1556⟩,⟨(R u121 Z2547 121),Z6488,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7593 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5039 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1838,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1838,Z1838⟩,⟨Z2772,Z6735,Z2772,Z2772⟩,Z3859⟩,⟨⟨(R u91 Z961 91),(R (R Z5186 u84 84) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2056 u56 56),Z5974,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6875,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4416 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z976,Z976⟩,⟨Z2069,Z5984,Z2069,Z2069⟩,⟨Z3116,Z6881,Z3116,Z3116⟩⟩,⟨⟨Z267,(R (R Z4816 u76 76) u93 93),Z267,Z267⟩,⟨(R u71 Z1172 71),(R (R Z5542 u93 93) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6224,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u27 27),Z5691,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2579,(R Z6504 u98 98),Z2579,Z2579⟩,⟨Z3661,(R Z7608 u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u99 Z1853 99),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u62 Z2790 62),Z6744,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4591 u107 107) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),(R Z5260 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2143,Z6024,Z2143,Z2143⟩,⟨(R u126 Z3197 126),Z6900,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4840 u76 76) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2360 62),Z6350,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,Z7278,Z3458,Z3458⟩⟩,⟨⟨(R Z491 u90 90),(R Z4968 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u80 Z1640 80),(R (R Z5721 u107 107) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u99 Z2642 99),(R Z6556 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3722,(R Z7696 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1897,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6794,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4663 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1109,Z1109⟩,⟨(R Z2210 u35 35),Z6080,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3235 u64 64),Z6986,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4860 u76 76) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1370 91),(R Z5607 u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2427,Z6404,Z2427,Z2427⟩,⟨Z3530,Z7508,Z3530,Z3530⟩⟩,⟨⟨Z609,(R (R Z4999 u56 56) u120 120),Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z5742 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R Z6622 u98 98),Z2674,Z2674⟩,⟨Z3775,(R Z7754 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),(R Z5142 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u121 Z2952 121),(R Z6819 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨Z165,(R (R Z4747 u76 76) u117 117),Z165,Z165⟩,⟨(R u7 Z1135 7),(R (R Z5512 u93 93) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2257,Z6148,Z2257,Z2257⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1459,(R Z5655 u109 109),Z1459,Z1459⟩,⟨(R u80 Z2490 80),Z6448,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3595,Z7563,Z3595,Z3595⟩⟩,⟨⟨(R u80 Z680 80),(R Z5020 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5761 u109 109),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6708,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3821,(R Z7811 u98 98),Z3821,Z3821⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5165 u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3019 57),Z6852,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4520 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z983,(R Z5225 u93 93),Z983,Z983⟩,⟨(R Z2081 u120 120),(R Z5992 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3120,Z6887,Z3120,Z3120⟩⟩,⟨⟨Z287,(R (R (R Z4822 u76 76) u93 93) u117 117),Z287,Z287⟩,⟨Z1182,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1182,Z1182⟩,⟨Z2308,Z6244,Z2308,Z2308⟩,⟨Z3430,Z7204,Z3430,Z3430⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4912 u84 84) u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u91 Z1585 91),(R (R Z5704 u117 117) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2585 u58 58),Z6518,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3670,Z7639,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5059 u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1863,(R Z5797 u107 107),Z1863,Z1863⟩,⟨(R u126 Z2818 126),Z6750,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R (R (R Z4612 u56 56) u107 107) u120 120),Z35,Z35⟩,⟨Z1076,(R Z5268 u107 107),Z1076,Z1076⟩,⟨(R Z2157 u58 58),Z6032,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3203 126),(R Z6909 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4847 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5576 u93 93) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2367 62),Z6359,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3501,Z7337,Z3501,Z3501⟩⟩,⟨⟨(R Z514 u27 27),(R Z4972 u93 93),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u80 Z1649 80),(R Z5726 u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u99 Z2647 99),(R Z6568 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3735,Z7728,Z3735,Z3735⟩⟩,⟨⟨Z811,(R (R (R Z5114 u84 84) u93 93) u127 127),Z811,Z811⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5818 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),(R Z6798 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4699 u56 56) u120 120),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1116,(R (R Z5300 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2245,Z6100,Z2245,Z2245⟩,⟨Z3318,(R Z6995 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1376 91),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6412 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3547,Z7517,Z3547,Z3547⟩⟩,⟨⟨Z623,Z5005,Z623,Z623⟩,⟨Z1726,(R (R Z5749 u117 117) u127 127),Z1726,Z1726⟩,⟨Z2681,Z6664,Z2681,Z2681⟩,⟨Z3782,(R Z7759 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z864,(R (R Z5148 u84 84) u107 107),Z864,Z864⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R Z5844 u56 56) u120 120),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u121 Z2956 121),(R Z6831 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5520 u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2261,Z6164,Z2261,Z2261⟩,⟨Z3373,(R Z7118 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R Z4883 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),Z5665,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2507,Z6460,Z2507,Z2507⟩,⟨Z3610,(R Z7578 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z5028 u107 107) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1830,Z5769,Z1830,Z1830⟩,⟨Z2731,Z6717,Z2731,Z2731⟩,⟨Z3830,(R Z7817 u98 98),Z3830,Z3830⟩⟩,⟨⟨Z917,(R Z5172 u84 84),Z917,Z917⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3030 57),(R Z6860 u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4540 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5234 u93 93) u127 127),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6000 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z292,(R Z4827 u76 76),Z292,Z292⟩,⟨Z1196,(R (R Z5552 u93 93) u107 107),Z1196,Z1196⟩,⟨Z2318,Z6260,Z2318,Z2318⟩,⟨Z3443,Z7227,Z3443,Z3443⟩⟩,⟨⟨(R u26 Z459 26),(R Z4919 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5709 u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u98 98),Z6528,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3696,(R Z7650 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u80 Z787 80),(R Z5066 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1873,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1873,Z1873⟩,⟨Z2839,Z6755,Z2839,Z2839⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4635 u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z5277 u107 107) u109 109),Z1088,Z1088⟩,⟨Z2166,Z6050,Z2166,Z2166⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6955,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4851 u76 76) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2404,Z6368,Z2404,Z2404⟩,⟨Z3509,(R Z7372 u98 98),Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4978 u93 93) u127 127),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1659,(R Z5730 u109 109),Z1659,Z1659⟩,⟨(R u99 Z2655 99),Z6588,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3754,(R Z7737 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z828 1),(R Z5127 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1927,(R (R Z5822 u109 109) u127 127),Z1927,Z1927⟩,⟨(R u57 Z2944 57),Z6804,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4033 u76 76) u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z4724 u56 56) u120 120),Z141,Z141⟩,⟨Z1123,(R Z5306 u127 127),Z1123,Z1123⟩,⟨Z2249,Z6120,Z2249,Z2249⟩,⟨Z3322,Z7040,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4869 u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1388 91),(R (R Z5635 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2459,Z6430,Z2459,Z2459⟩,⟨Z3566,Z7521,Z3566,Z3566⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5010,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1736,(R (R Z5753 u107 107) u109 109),Z1736,Z1736⟩,⟨(R Z2691 u56 56),Z6682,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3789,(R Z7764 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z877,(R (R (R Z5154 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨(R u7 Z1987 7),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z6838,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5534 u93 93) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2279,Z6184,Z2279,Z2279⟩,⟨Z3380,(R Z7132 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4888 u76 76) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1542 126),(R Z5673 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),Z6480,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R (R Z7589 u28 28) u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5035 u109 109) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,(R (R Z5776 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2740,Z6725,Z2740,Z2740⟩,⟨Z3841,Z7846,Z3841,Z3841⟩⟩,⟨⟨(R Z943 u27 27),(R Z5181 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2052,Z5964,Z2052,Z2052⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6870,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4559 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R Z5249 u107 107),Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z6014,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3182 62),Z6896,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z296,(R (R Z4834 u76 76) u117 117),Z296,Z296⟩,⟨(R Z1206 u56 56),(R (R (R Z5558 u93 93) u107 107) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2351 62),Z6284,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3449,(R Z7255 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4929 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u80 Z1635 80),(R (R Z5714 u56 56) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2620,(R Z6548 u28 28),Z2620,Z2620⟩,⟨Z3713,(R Z7691 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1888,(R (R Z5810 u107 107) u127 127),Z1888,Z1888⟩,⟨(R Z2850 u56 56),Z6774,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1103,Z1103⟩,⟨(R (R Z2188 u98 98) u110 110),Z6060,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3231,Z6976,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5595 u56 56) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2415,Z6392,Z2415,Z2415⟩,⟨Z3521,(R Z7491 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z561,(R (R Z4988 u56 56) u120 120),Z561,Z561⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5735 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2661,Z6600,Z2661,Z2661⟩,⟨Z3759,(R (R Z7743 u28 28) u98 98),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),(R Z5138 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1937,Z1937⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6810 u98 98),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R (R Z4040 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z161,(R Z4738 u76 76),Z161,Z161⟩,⟨Z1127,(R (R Z5310 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2253,Z6128,Z2253,Z2253⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4874 u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1392 91),(R (R Z5649 u117 117) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6440,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3589,(R Z7531 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z5016,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u99 Z1803 99),(R (R Z5757 u107 107) u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2706,Z6694,Z2706,Z2706⟩,⟨Z3803,(R Z7803 u98 98),Z3803,Z3803⟩⟩,⟨⟨Z887,(R (R Z5159 u84 84) u107 107),Z887,Z887⟩,⟨(R u71 Z2007 71),(R (R Z5860 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),(R Z6844 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4780 u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5538 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2289 u107 107),(R Z6196 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3386,(R Z7146 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4897 u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,(R (R Z5683 u109 109) u117 117),Z1557,Z1557⟩,⟨(R u121 Z2548 121),Z6492,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7594 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),Z5040,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1849 99),(R (R Z5786 u56 56) u120 120),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u62 Z2777 62),Z6736,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3860⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2057,Z5976,Z2057,Z2057⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6876,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4420 u93 93) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z977,(R (R Z5192 u84 84) u127 127),Z977,Z977⟩,⟨(R Z2077 u120 120),Z5986,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3117,Z6883,Z3117,Z3117⟩⟩,⟨⟨Z268,(R (R (R Z4817 u76 76) u93 93) u107 107),Z268,Z268⟩,⟨(R u71 Z1174 71),(R (R Z5543 u93 93) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2294 u76 76),Z6226,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3425,Z7163,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4907 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1578 u27 27),(R (R Z5695 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2581 u58 58),Z6512,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3663,Z7623,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5053 u117 117) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u99 Z1854 99),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u62 Z2792 62),Z6745,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4592 u107 107) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5265 u56 56) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2145,Z6026,Z2145,Z2145⟩,⟨(R u126 Z3199 126),Z6903,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4842 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2362 62),Z6352,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3491,Z7283,Z3491,Z3491⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4969 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1643,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1643,Z1643⟩,⟨Z2643,(R Z6560 u28 28),Z2643,Z2643⟩,⟨Z3729,(R Z7707 u98 98),Z3729,Z3729⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1919 u109 109),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6795,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4664 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,Z5292,Z1112,Z1112⟩,⟨Z2242,Z6084,Z2242,Z2242⟩,⟨(R u126 Z3302 126),Z6988,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4861 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1372 91),(R Z5608 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6406,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3531,Z7510,Z3531,Z3531⟩⟩,⟨⟨Z615,(R Z5001 u127 127),Z615,Z615⟩,⟨Z1718,(R (R Z5744 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2675,(R Z6628 u98 98),Z2675,Z2675⟩,⟨Z3776,(R Z7755 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5144 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5837 u109 109) u127 127),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u121 Z2953 121),(R Z6821 u98 98),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨Z166,(R (R (R Z4748 u56 56) u76 76) u120 120),Z166,Z166⟩,⟨(R u7 Z1137 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2258,Z6152,Z2258,Z2258⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1461,Z5656,Z1461,Z1461⟩,⟨(R u80 Z2498 80),Z6450,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3596,Z7564,Z3596,Z3596⟩⟩,⟨⟨Z683,(R (R Z5021 u107 107) u109 109),Z683,Z683⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R Z5764 u109 109) u117 117),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨Z2722,Z6710,Z2722,Z2722⟩,⟨Z3823,(R Z7812 u98 98),Z3823,Z3823⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5868 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z6857 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4523 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,(R (R Z5227 u93 93) u109 109),Z986,Z986⟩,⟨(R Z2082 u120 120),Z5994,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3121,Z6888,Z3121,Z3121⟩⟩,⟨⟨Z288,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z288,Z288⟩,⟨Z1184,(R Z5549 u93 93),Z1184,Z1184⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,⟨Z3433,(R Z7205 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z453,(R (R Z4913 u84 84) u109 109),Z453,Z453⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5705 u56 56) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2599,Z6520,Z2599,Z2599⟩,⟨Z3689,Z7641,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z748 71),(R Z5060 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1864,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1864,Z1864⟩,⟨Z2825,Z6751,Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4619 u107 107) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z5270,Z1077,Z1077⟩,⟨(R Z2159 u58 58),Z6036,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3204 126),Z6911,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4848 u76 76) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1235,Z1235⟩,⟨(R u62 Z2368 62),Z6360,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3503,(R (R Z7354 u28 28) u98 98),Z3503,Z3503⟩⟩,⟨⟨Z515,(R Z4974 u93 93),Z515,Z515⟩,⟨Z1650,(R Z5727 u109 109),Z1650,Z1650⟩,⟨Z2648,(R Z6572 u98 98),Z2648,Z2648⟩,⟨Z3737,Z7729,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z814 1),(R Z5117 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R (R Z5819 u109 109) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z6801,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4017 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,Z5301,Z1118,Z1118⟩,⟨Z2246,Z6108,Z2246,Z2246⟩,⟨Z3319,(R Z6996 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z338 7),(R Z4866 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1377 91),(R (R Z5624 u107 107) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6416,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3550,Z7518,Z3550,Z3550⟩⟩,⟨⟨Z625,Z5007,Z625,Z625⟩,⟨Z1729,(R (R Z5750 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2682,Z6668,Z2682,Z2682⟩,⟨Z3783,(R Z7760 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z5149 u84 84) u109 109),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1977,(R Z5846 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6834,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4766 u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5524 u93 93) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2262,Z6168,Z2262,Z2262⟩,⟨Z3375,(R Z7128 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4885 u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),(R (R Z5669 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2509 57),(R Z6464 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z7584,Z3611,Z3611⟩⟩,⟨⟨Z695,(R Z5030 u109 109),Z695,Z695⟩,⟨Z1831,(R (R Z5771 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2732,Z6719,Z2732,Z2732⟩,⟨Z3833,Z7835,Z3833,Z3833⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2023 71),Z5954,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z6861 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4543 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5241,Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6008,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6892,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z293,(R Z4828 u76 76),Z293,Z293⟩,⟨Z1199,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1199,Z1199⟩,⟨Z2319,Z6272,Z2319,Z2319⟩,⟨Z3445,Z7234,Z3445,Z3445⟩⟩,⟨⟨Z462,(R Z4923 u93 93),Z462,Z462⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5710,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u98 98),Z6532,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3707,(R Z7662 u98 98),Z3707,Z3707⟩⟩,⟨⟨(R u80 Z788 80),(R Z5067 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1876,(R Z5805 u107 107),Z1876,Z1876⟩,⟨(R Z2847 u56 56),Z6761,(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4636 u109 109) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R Z5278 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2183 u98 98) u110 110),Z6052,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3228,Z6957,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z321 71),(R Z4852 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2407,Z6380,Z2407,Z2407⟩,⟨Z3512,(R Z7375 u98 98),Z3512,Z3512⟩⟩,⟨⟨Z548,Z4980,Z548,Z548⟩,⟨(R u1 Z1666 1),(R (R Z5731 u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2656 99),Z6592,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3756,(R Z7738 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z830 1),(R Z5128 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1928,(R (R Z5824 u109 109) u117 117),Z1928,Z1928⟩,⟨(R u57 Z2945 57),Z6805,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨Z155,(R (R (R Z4727 u56 56) u120 120) u127 127),Z155,Z155⟩,⟨Z1124,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1124,Z1124⟩,⟨Z2250,Z6124,Z2250,Z2250⟩,⟨Z3326,Z7044,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4870 u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1389 91),(R (R Z5640 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2465,Z6432,Z2465,Z2465⟩,⟨Z3568,(R Z7526 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5011 u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1738,(R Z5754 u107 107),Z1738,Z1738⟩,⟨Z2694,Z6688,Z2694,Z2694⟩,⟨Z3791,(R Z7765 u28 28),Z3791,Z3791⟩⟩,⟨⟨(R u26 Z879 26),(R Z5155 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1992 7),(R Z5852 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R (R Z6840 u28 28) u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4774 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5535 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2280,Z6188,Z2280,Z2280⟩,⟨Z3382,(R Z7134 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4890 u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z6484,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z7591 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),Z5036,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨Z2744,Z6726,Z2744,Z2744⟩,⟨Z3854,Z7848,Z3854,Z3854⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5182 u84 84) u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2053 u56 56),Z5966,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,Z6872,Z3071,Z3071⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4579 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R (R Z5255 u56 56) u120 120),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z6016,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),Z6897,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z297,(R (R (R Z4835 u56 56) u76 76) u120 120),Z297,Z297⟩,⟨(R Z1207 u56 56),(R (R Z5559 u93 93) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2354 62),Z6286,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3451,Z7261,Z3451,Z3451⟩⟩,⟨⟨(R Z488 u76 76),(R Z4933 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1637,(R Z5716 u127 127),Z1637,Z1637⟩,⟨Z2626,(R Z6552 u28 28),Z2626,Z2626⟩,⟨Z3715,(R Z7692 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u80 Z804 80),(R Z5071 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1893,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6775,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4645 u109 109) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R Z5283 u107 107),Z1105,Z1105⟩,⟨Z2196,(R Z6062 u28 28),Z2196,Z2196⟩,⟨(R Z3232 u64 64),Z6978,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4857 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5598,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2417,Z6394,Z2417,Z2417⟩,⟨Z3522,Z7497,Z3522,Z3522⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4990 u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5736,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2666,(R Z6608 u98 98),Z2666,Z2666⟩,⟨Z3760,(R (R Z7744 u28 28) u98 98),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5139 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1953,(R (R Z5833 u109 109) u117 117),Z1953,Z1953⟩,⟨(R u121 Z2949 121),Z6814,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z4739 u76 76),Z162,Z162⟩,⟨Z1128,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1128,Z1128⟩,⟨Z2254,(R Z6130 u28 28),Z2254,Z2254⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1393 91),(R (R Z5650 u56 56) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6442,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3591,Z7535,Z3591,Z3591⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5017 u117 117),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6698,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3805,(R Z7804 u98 98),Z3805,Z3805⟩⟩,⟨⟨Z897,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z897,Z897⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6200,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3388,(R Z7147 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1563,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1563,Z1563⟩,⟨Z2560,(R Z6496 u28 28),Z2560,Z2560⟩,⟨Z3633,(R Z7595 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z725 7),(R Z5041 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1850 99),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u62 Z2780 62),Z6737,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3861⟩,⟨⟨Z971,(R (R Z5188 u84 84) u117 117),Z971,Z971⟩,⟨Z2058,Z5978,Z2058,Z2058⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6878,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4459 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z980,(R Z5222 u93 93),Z980,Z980⟩,⟨(R Z2079 u120 120),Z5988,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3118,Z6884,Z3118,Z3118⟩⟩,⟨⟨Z269,(R (R (R Z4818 u76 76) u93 93) u109 109),Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z5544 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2299,Z6232,Z2299,Z2299⟩,⟨Z3427,Z7169,Z3427,Z3427⟩⟩,⟨⟨Z440,(R Z4910 u84 84),Z440,Z440⟩,⟨(R Z1579 u27 27),(R (R Z5699 u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2582 u58 58),Z6514,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3665,Z7628,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5054 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1861,(R (R Z5794 u107 107) u109 109),Z1861,Z1861⟩,⟨(R u126 Z2815 126),Z6746,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4607 u107 107) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5266,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2147,Z6028,Z2147,Z2147⟩,⟨(R u126 Z3200 126),Z6905,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4843 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),Z6356,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3498,Z7309,Z3498,Z3498⟩⟩,⟨⟨Z493,(R (R Z4970 u93 93) u107 107),Z493,Z493⟩,⟨(R u80 Z1644 80),(R (R Z5724 u107 107) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u99 Z2645 99),(R Z6562 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3732,(R Z7708 u98 98),Z3732,Z3732⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1920 u117 117),(R (R Z5816 u107 107) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6796 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4683 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5295 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2243,Z6092,Z2243,Z2243⟩,⟨(R u126 Z3303 126),Z6990,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,(R Z4862 u76 76),Z334,Z334⟩,⟨(R u91 Z1373 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6408,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3545,(R Z7512 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z620,(R Z5003 u107 107),Z620,Z620⟩,⟨Z1723,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1723,Z1723⟩,⟨Z2676,Z6656,Z2676,Z2676⟩,⟨Z3778,(R Z7757 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1974 u110 110),(R (R Z5840 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2954 121),Z6825,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4750 u76 76) u127 127),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2259,Z6160,Z2259,Z2259⟩,⟨Z3359,(R Z7108 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4881 u76 76) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,(R (R Z5660 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u80 Z2500 80),Z6452,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3608,Z7566,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z689 80),(R Z5023 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1818,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1818,Z1818⟩,⟨Z2723,Z6712,Z2723,Z2723⟩,⟨Z3824,(R Z7814 u98 98),Z3824,Z3824⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z6858 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4524 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,(R (R Z5231 u93 93) u117 117),Z989,Z989⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨Z3123,Z6889,Z3123,Z3123⟩⟩,⟨⟨Z290,(R (R (R Z4825 u76 76) u93 93) u127 127),Z290,Z290⟩,⟨Z1193,(R (R Z5550 u93 93) u127 127),Z1193,Z1193⟩,⟨Z2313,Z6252,Z2313,Z2313⟩,⟨Z3437,Z7212,Z3437,Z3437⟩⟩,⟨⟨(R u26 Z454 26),(R Z4914 u84 84),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1606,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1606,Z1606⟩,⟨(R Z2607 u98 98),Z6524,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3690,(R Z7648 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5064 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1870 u98 98),(R Z5800 u107 107),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2836,Z6752,Z2836,Z2836⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4624 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5273 u117 117),Z1079,Z1079⟩,⟨(R Z2161 u58 58),Z6040,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3206 126),Z6912,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4849 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2401,(R Z6362 u28 28),Z2401,Z2401⟩,⟨Z3505,(R Z7357 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4975 u93 93) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u80 Z1652 80),(R (R Z5728 u109 109) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u99 Z2649 99),Z6580,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3739,Z7732,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z817 1),(R Z5121 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z6802,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z5302 u127 127),Z1119,Z1119⟩,⟨Z2247,Z6116,Z2247,Z2247⟩,⟨Z3320,(R Z6999 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4867 u76 76) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1378 91),(R (R Z5628 u109 109) u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6418 u98 98),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3563,Z7519,Z3563,Z3563⟩⟩,⟨⟨(R Z647 u109 109),(R Z5008 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1734,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1734,Z1734⟩,⟨Z2686,Z6672,Z2686,Z2686⟩,⟨Z3784,(R Z7761 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u26 Z869 26),(R Z5150 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u7 Z1981 7),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z6835,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4771 u76 76),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2264,Z6172,Z2264,Z2264⟩,⟨Z3376,(R (R Z7129 u28 28) u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),Z5670,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2512 57),Z6472,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7586,Z3613,Z3613⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5033 u56 56) u109 109) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1832,Z5772,Z1832,Z1832⟩,⟨Z2735,Z6720,Z2735,Z2735⟩,⟨Z3835,Z7841,Z3835,Z3835⟩⟩,⟨⟨Z940,(R Z5176 u84 84),Z940,Z940⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R Z6862 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4544 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R Z5243 u117 117),Z1038,Z1038⟩,⟨(R u57 Z2100 57),Z6010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6893 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4829 u76 76) u107 107),Z294,Z294⟩,⟨Z1203,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z1203,Z1203⟩,⟨Z2320,Z6276,Z2320,Z2320⟩,⟨Z3446,(R Z7252 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z473,Z4926,Z473,Z473⟩,⟨Z1633,Z5712,Z1633,Z1633⟩,⟨(R Z2612 u98 98),(R Z6536 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3708,(R Z7663 u98 98),Z3708,Z3708⟩⟩,⟨⟨(R u80 Z798 80),(R Z5068 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1879,(R (R Z5806 u107 107) u127 127),Z1879,Z1879⟩,⟨(R Z2848 u56 56),(R Z6769 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5279 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2186 u98 98),Z6056,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3229,(R Z6961 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z322 71),(R Z4853 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5588,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2411,Z6384,Z2411,Z2411⟩,⟨Z3517,Z7390,Z3517,Z3517⟩⟩,⟨⟨Z550,Z4981,Z550,Z550⟩,⟨(R u1 Z1677 1),Z5733,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u99 Z2658 99),Z6594,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3757,(R Z7739 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z840 65),(R Z5132 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1929,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1929,Z1929⟩,⟨(R u57 Z2946 57),Z6807,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨Z158,(R Z4734 u76 76),Z158,Z158⟩,⟨Z1125,(R Z5308 u117 117),Z1125,Z1125⟩,⟨Z2251,Z6126,Z2251,Z2251⟩,⟨Z3333,(R Z7058 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u91 Z1390 91),(R (R Z5644 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2475 u64 64),Z6434,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,(R Z7527 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z652,(R Z5012 u107 107),Z652,Z652⟩,⟨(R u99 Z1794 99),(R Z5755 u107 107),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2695,Z6690,Z2695,Z2695⟩,⟨Z3799,(R Z7768 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5156 u84 84) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1993 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6842 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4775 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5536 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2282,Z6192,Z2282,Z2282⟩,⟨Z3384,(R Z7135 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z5678 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6486,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,(R Z7592 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z720 7),(R Z5038 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,(R (R Z5780 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2745,Z6734,Z2745,Z2745⟩,Z3858⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2055 u56 56),Z5968,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6874,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4387 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4580 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,(R Z5257 u127 127),Z1047,Z1047⟩,⟨(R (R Z2131 u107 107) u109 109),Z6020,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6898,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z298,(R Z4838 u76 76),Z298,Z298⟩,⟨Z1210,(R (R Z5560 u93 93) u109 109),Z1210,Z1210⟩,⟨(R u62 Z2356 62),Z6288,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3454,(R Z7266 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4966 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u80 Z1638 80),(R (R Z5717 u107 107) u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2631,(R Z6554 u28 28),Z2631,Z2631⟩,⟨Z3716,(R Z7693 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5072 u84 84) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1894,(R (R Z5812 u107 107) u117 117),Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6777,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4647 u109 109) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,(R (R Z5284 u107 107) u127 127),Z1106,Z1106⟩,⟨Z2202,(R Z6064 u28 28),Z2202,Z2202⟩,⟨(R Z3233 u64 64),Z6980,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4858 u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1368 91),Z5603,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2423,Z6400,Z2423,Z2423⟩,⟨Z3524,Z7499,Z3524,Z3524⟩⟩,⟨⟨Z599,Z4991,Z599,Z599⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5737 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2668,(R Z6614 u98 98),Z2668,Z2668⟩,⟨Z3762,(R (R Z7745 u28 28) u98 98),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5140 u84 84) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2950 121),Z6816,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z4742 u76 76) u107 107),Z163,Z163⟩,⟨Z1129,(R Z5510 u93 93),Z1129,Z1129⟩,⟨Z2255,(R Z6132 u28 28),Z2255,Z2255⟩,⟨Z3352,(R Z7085 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4876 u76 76) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1427 91),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u80 Z2487 80),Z6444,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3593,(R Z7544 u98 98),Z3593,Z3593⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5018 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5759 u107 107),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6700,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3806,(R Z7806 u98 98),Z3806,Z3806⟩⟩,⟨⟨Z909,(R (R Z5163 u84 84) u107 107),Z909,Z909⟩,⟨(R u71 Z2012 71),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6846 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5540 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6212,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3390,(R Z7148 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1568,(R (R Z5686 u109 109) u127 127),Z1568,Z1568⟩,⟨Z2572,Z6500,Z2572,Z2572⟩,⟨Z3635,(R Z7596 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5044 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u99 Z1851 99),(R (R Z5789 u107 107) u109 109),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u62 Z2781 62),(R Z6738 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3862⟩,⟨⟨Z973,(R (R (R Z5189 u84 84) u117 117) u127 127),Z973,Z973⟩,⟨Z2061,Z5980,Z2061,Z2061⟩,⟨Z3114,Z6879,Z3114,Z3114⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30210 ok30210)
