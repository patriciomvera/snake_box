import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s27818 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235803164) (lf 1044953871946678310) (lf 90117)) (node (lf 102816082649251) (lf 981870486714220572) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510190665) (lf 1144016568389894202) (lf 6510190665) (lf 6510190665)) (node (lf 141303956185273) (lf 118759067967536) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 79174032212100) (lf 9328820276) (lf 79174032212100) (lf 79174032212100)) (node (lf 3557187603) (lf 126456722931776) (lf 3557187603) (lf 3557187603)) (node (lf 123160269373646) (lf 9371954907919625748556) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326217) (lf 8559964864919107715080) (lf 3326217) (lf 3326217))) (node (node (lf 1450129) (lf 139647037456470) (lf 1450129) (lf 1450129)) (node (lf 12953559225) (lf 837764094328520748) (lf 12953559225) (lf 12953559225)) (node (lf 127008828350631) (lf 1117015860944126048) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 7453151215494289850380) (lf 3506497) (lf 3506497))) (node (node (lf 10537312397) (lf 7113965592) (lf 10537312397) (lf 10537312397)) (node (lf 128106595147973) (lf 105558753935412) (lf 128106595147973) (lf 128106595147973)) (node (lf 909421) (lf 1130488178931875862) (lf 909421) (lf 909421)) (node (lf 3375473) (lf 972886381095862292) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597573) (lf 12886040640) (lf 1071975470382039088) (lf 1597573)) (node (lf 11068532859376786243596) (lf 9150611967044938924060) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308434414017740820) (lf 1035933474257272896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105595) (lf 1130514570432561222) (lf 2105595) (lf 2105595))) (node (node (lf 42334217805837) (lf 102260353220619) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577405095) (lf 123158993305676) (lf 16577405095) (lf 16577405095)) (node (lf 6778806339) (lf 1008926169741606996) (lf 6778806339) (lf 6778806339)) (node (lf 3293463) (lf 7231871349203642138632) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122323) (lf 1144037459110920203) (lf 46732801122323) (lf 46732801122323)) (node (lf 14161600707) (lf 900814490588217388) (lf 14161600707) (lf 14161600707)) (node (lf 8121032805) (lf 1103472077786349576) (lf 8121032805) (lf 8121032805)) (node (lf 3293515) (lf 828753600296828940) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 139646433148952) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 112157300195380) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007715) (lf 1130525562596212762) (lf 1007715) (lf 1007715)) (node (lf 3375485) (lf 891813891356016662) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409392645) (lf 15436144742) (lf 972886384317087812) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 11543593004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12765696389844703002650) (lf 9371954901322555981888) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529118) (lf 5682227753418909384712) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7527046286980775231620) (lf 1117002667811340360) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824091) (lf 868438) (lf 12550824091) (lf 12550824091)) (node (lf 107598678076771388835266596) (lf 139646433312852) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 7305703361494888349704) (lf 3211559) (lf 3211559))) (node (node (lf 84023517438318590189256710) (lf 774704900767711256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125907840311429) (lf 981879282807259180) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288176133265261412394) (lf 1103509461182251016) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359067) (lf 7453376395475658784780) (lf 3359067) (lf 3359067))) (node (node (lf 55528894275619) (lf 125354795368476) (lf 55528894275619) (lf 55528894275619)) (node (lf 7315497029) (lf 136347495612468) (lf 7315497029) (lf 7315497029)) (node (lf 2056419) (lf 1130496976098770982) (lf 2056419) (lf 2056419)) (node (lf 94567060045835) (lf 891813891624452122) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 7231862348606289805445) (lf 94567328825388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 109963645616186) (lf 16040452263) (lf 16040452263)) (node (lf 15101304989) (lf 1008918473160163404) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 7231790284410349322248) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 123154362794068) (lf 1433735) (lf 1433735)) (node (lf 1532079) (lf 139653412798566) (lf 1532079) (lf 1532079)) (node (lf 61029942616135) (lf 136347495776342) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375413) (lf 8560181037701221892104) (lf 3375413) (lf 3375413))) (node (node (lf 120409073868947) (lf 14630469656) (lf 120409073868947) (lf 120409073868947)) (node (lf 927851487757353094) (lf 9371954890327439704108) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906480301) (lf 1044912087619141644) (lf 15906480301) (lf 15906480301)) (node (lf 3309923) (lf 828753600833699860) (lf 3309923) (lf 3309923))) (node (node (lf 1324114368627269638) (lf 1026906483658752028) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 647239) (lf 126450951569460) (lf 647239) (lf 647239)) (node (lf 8121147479) (lf 1103478677137915946) (lf 8121147479) (lf 8121147479)) (node (lf 5637341195) (lf 7305676356389798494246) (lf 5637341195) (lf 5637341195))))) (node (node (node (node (lf 548871) (lf 1144000075715018763) (lf 8191147095726255112234) (lf 548871)) (node (lf 837764100167843978) (lf 981870486714236956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 598033) (lf 1026922976736215098) (lf 598033) (lf 598033)) (node (lf 9445854497302812360888) (lf 134703329247300) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 109960827576454) (lf 123154362794036) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550824099) (lf 112163608428616) (lf 12550824099) (lf 12550824099)) (node (lf 139652943790286) (lf 1035940071595622476) (lf 139652943790286) (lf 139652943790286)) (node (lf 3326221) (lf 7305604282303086018568) (lf 3326221) (lf 3326221))) (node (node (lf 1812127763) (lf 1026940568519524363) (lf 1812127763) (lf 1812127763)) (node (lf 17248559289) (lf 837764095804915756) (lf 17248559289) (lf 17248559289)) (node (lf 135805189808295) (lf 1144039658134257764) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 8781316788803793485836) (lf 3195205) (lf 3195205))) (node (node (lf 8117414155484147122316) (lf 105558753935384) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128106595147913) (lf 1144019866924613684) (lf 128106595147913) (lf 128106595147913)) (node (lf 909361) (lf 1130514567211335702) (lf 909361) (lf 909361)) (node (lf 3359091) (lf 999917874464931860) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 13691347020) (lf 1044942878038360132) (lf 1204363)) (node (lf 95119232770189) (lf 1144000075715657756) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248672278) (lf 981890277923536960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105589) (lf 1130534361642156102) (lf 2105589) (lf 2105589))) (node (node (lf 81000834017453136196747268) (lf 102261695397899) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1368215) (lf 139651667968076) (lf 1368215) (lf 1368215)) (node (lf 15369789635) (lf 1117012562409111636) (lf 15369789635) (lf 15369789635)) (node (lf 3162395) (lf 8191102041038283653128) (lf 3162395) (lf 3162395))) (node (node (lf 46732801187861) (lf 1144039658738401380) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 8265060173910305767468) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 1103478674856214536) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211601) (lf 828755799320117260) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 125351439925272) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 119852807913524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 1130496975964553252) (lf 811059) (lf 811059)) (node (lf 3473789) (lf 1044936278686892054) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630683653) (lf 868363) (lf 8560199086184591867974) (lf 4630683653)) (node (lf 7449485359) (lf 13422362676) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066907) (lf 918844282260521032) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067247) (lf 6493884492663606050824) (lf 17249067247) (lf 17249067247))) (node (node (lf 253959) (lf 112155958018059) (lf 253959) (lf 253959)) (node (lf 12953559227) (lf 136354072559706) (lf 12953559227) (lf 12953559227)) (node (lf 130307497681093) (lf 119853881704534) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326247) (lf 909828288926007304) (lf 3326247) (lf 3326247))) (node (node (lf 13745439023113) (lf 1008892084880637976) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026930679425286276) (lf 1116987273641639980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 1103463281961631756) (lf 893035) (lf 893035)) (node (lf 3490139) (lf 8781559983183671934988) (lf 3490139) (lf 3490139))) (node (node (lf 10773348923200854310916) (lf 139648446742556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886871749) (lf 119853881704500) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 134702523793446) (lf 1859763) (lf 1859763)) (node (lf 85771235328024) (lf 828755800930730020) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 319495) (lf 1026915282369413164) (lf 319495) (lf 319495)) (node (lf 4362477613) (lf 125356808634426) (lf 4362477613) (lf 4362477613)) (node (lf 69825498701915) (lf 1117004865827668044) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 8191020976244990836744) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 136347495596043) (lf 1187857) (lf 1187857)) (node (lf 139650863153326) (lf 864785690750517292) (lf 139650863153326) (lf 139650863153326)) (node (lf 61029808136231) (lf 9150593986731289870426) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506485) (lf 1044953869933412360) (lf 3506485) (lf 3506485))) (node (node (lf 981886983751221386) (lf 868376) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1035941177349128326) (lf 1035922479409578028) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523735147) (lf 1130494775867523092) (lf 8523735147) (lf 8523735147)) (node (lf 3457381) (lf 972870987932844052) (lf 3457381) (lf 3457381))) (node (node (lf 15503581351) (lf 7527109337371195686940) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 139646433312820) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 1130514568553513002) (lf 17114800375) (lf 17114800375)) (node (lf 136348502523928) (lf 882806693175001126) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 286739) (lf 11543863340) (lf 882806693846089776) (lf 286739)) (node (lf 26941055131661) (lf 85769021210652) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1144016568390074426) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 16443441336) (lf 1007723) (lf 1007723))) (node (node (lf 221195) (lf 136347495333899) (lf 221195) (lf 221195)) (node (lf 11363716796102272647188) (lf 123158724870216) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321433) (lf 9372062994310682837068) (lf 15101321433) (lf 15101321433)) (node (lf 3260687) (lf 6125057697579801018376) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 1144034161180262490) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 864785692092792876) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 9372063008604333998182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 7231799293808627335180) (lf 3211591) (lf 3211591))) (node (node (lf 12953297041) (lf 1026930672914726936) (lf 12953297041) (lf 12953297041)) (node (lf 128107668906121) (lf 109958276907060) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657385143260479536) (lf 1130496975293464602) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3408249) (lf 6272631657866327261206) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 1138774) (lf 999907981276201030) (lf 1597587)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 16644833497) (lf 1144019866924793920) (lf 16644833497) (lf 16644833497)) (node (lf 2007277) (lf 1130534361910591562) (lf 2007277) (lf 2007277))) (node (node (lf 95118293049477) (lf 918839882200645643) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644571321) (lf 15301640276) (lf 16644571321) (lf 16644571321)) (node (lf 1035953273856082082) (lf 1144037459110920276) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375389) (lf 828755799051681800) (lf 3375389) (lf 3375389))) (node (node (lf 85771907383428) (lf 139647037456490) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042086981) (lf 9150503889449974857772) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080093924) (lf 1103489669972656136) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391829) (lf 828759097855049740) (lf 3391829) (lf 3391829))) (node (node (lf 15235063971) (lf 10469408796) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 7114227764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 1103490771363348516) (lf 2056437) (lf 2056437)) (node (lf 3383707) (lf 972886381230080022) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 16644137080) (lf 8560289158177139441734) (lf 11074084997)) (node (lf 11879702699) (lf 14630469684) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956933029675162) (lf 1144024264971288648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099734106334) (lf 7453115184498247565320) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 647215) (lf 1026932874555457612) (lf 647215) (lf 647215)) (node (lf 12953559197) (lf 15033253984) (lf 12953559197) (lf 12953559197)) (node (lf 128108474179749) (lf 123152416637014) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 1071957875511640072) (lf 3391789) (lf 3391789))) (node (node (lf 50031738724379) (lf 11543085080) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 8486484153190006341676) (lf 56630687899719) (lf 56630687899719)) (node (lf 893029) (lf 1130494775330652172) (lf 893029) (lf 893029)) (node (lf 3244383) (lf 7305586274501646270484) (lf 3244383) (lf 3244383))) (node (node (lf 125355869642914) (lf 774704903452196892) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472097464516) (lf 1035951066443415604) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958565) (lf 1103490771497566246) (lf 958565) (lf 958565)) (node (lf 94567328481304) (lf 972874287541518372) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1368199) (lf 102258474123275) (lf 1368199) (lf 1368199)) (node (lf 864788446912544912) (lf 139650460008506) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105785658228184424664186958) (lf 1117004865827684428) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3482023) (lf 6124994647185017716744) (lf 3482023) (lf 3482023))) (node (node (lf 3288473609) (lf 139647305891924) (lf 3288473609) (lf 3288473609)) (node (lf 21475369008) (lf 94563771777068) (lf 21475369008) (lf 21475369008)) (node (lf 128108608643239) (lf 1035947768177016922) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440955) (lf 5682263784414951669772) (lf 3440955) (lf 3440955))) (node (node (lf 156132597514252) (lf 900814488306286616) (lf 156132597514252) (lf 156132597514252)) (node (lf 40136939708425) (lf 102260353220660) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 134702523645972) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408231) (lf 882806691967041556) (lf 3408231) (lf 3408231))) (node (node (lf 58826892337187) (lf 9150422815860589019164) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 918836584202731578) (lf 7449862223) (lf 7449862223)) (node (lf 2089207) (lf 101166881873968) (lf 2089207) (lf 2089207)) (node (lf 774704900767711243) (lf 999900283486847014) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 1106053) (lf 12483354682) (lf 1071957878195994672) (lf 1106053)) (node (lf 59926403915789) (lf 8412697168098940895260) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860928987282) (lf 9371846814931498893376) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056411) (lf 138004682702958) (lf 2056411) (lf 2056411))) (node (node (lf 1269899) (lf 864793387331960843) (lf 1269899) (lf 1269899)) (node (lf 12416606359) (lf 136352864600136) (lf 12416606359) (lf 12416606359)) (node (lf 1153045214564942040) (lf 126450683002964) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162391) (lf 7231862342004387381256) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 123154362876000) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 9371810775139363586092) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 1103463281693196296) (lf 7047274597) (lf 7047274597)) (node (lf 3342663) (lf 6272586616372495335436) (lf 3342663) (lf 3342663))) (node (node (lf 15033663632) (lf 136347495596056) (lf 15033663632) (lf 15033663632)) (node (lf 1044953874296258696) (lf 981896874993221684) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1007735) (lf 1130512368456482842) (lf 1007735) (lf 1007735)) (node (lf 3506553) (lf 7305658333195195957270) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 15301640199) (lf 127557845844072) (lf 872488965)) (node (lf 8707709976289488486564) (lf 11543429164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794139) (lf 9371927879724791709760) (lf 1794139) (lf 1794139)) (node (lf 1941693) (lf 1103512766159634536) (lf 1941693) (lf 1941693))) (node (node (lf 6346382602072256233604) (lf 109960223162440) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1414197357163397146) (lf 17046683732) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 59930162274341) (lf 126450951569492) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195173) (lf 972870987127537672) (lf 3195173) (lf 3195173))) (node (node (lf 10470203524) (lf 1144050653854679160) (lf 10470203524) (lf 10470203524)) (node (lf 125907840311491) (lf 1026915279752036396) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030211084363) (lf 1130514566271811592) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539285) (lf 891813890684928012) (lf 3539285) (lf 3539285))) (node (node (lf 12013887651) (lf 10469670940) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 123151745466420) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 1103509463061299236) (lf 2056439) (lf 2056439)) (node (lf 3506559) (lf 999917874599149590) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221601413) (lf 837764092583575563) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 868404) (lf 11745452199) (lf 11745452199)) (node (lf 15101305051) (lf 1026930673317609544) (lf 15101305051) (lf 15101305051)) (node (lf 17249018081) (lf 6051198663690790535176) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433745) (lf 1144026463994478603) (lf 1433745) (lf 1433745)) (node (lf 12953542831) (lf 136354743648356) (lf 12953542831) (lf 12953542831)) (node (lf 9003056068993060733092) (lf 1117018059967332438) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178801) (lf 8560172030501967134728) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897410068490) (lf 13422362648) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768226848774) (lf 8412724198492798189612) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 1103490769752735756) (lf 7315693613) (lf 7315693613)) (node (lf 3408225) (lf 6493992585651732906004) (lf 3408225) (lf 3408225))) (node (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 1035953265466703924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 1130525563401519142) (lf 2007269) (lf 2007269)) (node (lf 105562444922904) (lf 972885282657959972) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 79791760533807327459983364) (lf 112155286732811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105564995944592) (lf 12885606464) (lf 105564995944592) (lf 105564995944592)) (node (lf 123710025195727) (lf 9150566957436944203852) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211529) (lf 7305586267904576503816) (lf 3211529) (lf 3211529))) (node (node (lf 1187981) (lf 125353386082390) (lf 1187981) (lf 1187981)) (node (lf 1581241) (lf 1035922479140732972) (lf 1581241) (lf 1581241)) (node (lf 135805324288199) (lf 1026943867457142880) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 6493920523659648335884) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 94565113888792) (lf 10537361549) (lf 10537361549)) (node (lf 7047028805) (lf 102261695397940) (lf 7047028805) (lf 7047028805)) (node (lf 139654017630382) (lf 1103509461987557396) (lf 139654017630382) (lf 139654017630382)) (node (lf 3441003) (lf 7305793440084505690132) (lf 3441003) (lf 3441003))) (node (node (lf 90068884478223274941366282) (lf 8412634117704157593628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 102260353433658) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 1103489672657010736) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 918820090991050763) (lf 972886382303821862) (lf 918820090991050763) (lf 918820090991050763)))))) (node (node (node (node (node (lf 155653) (lf 1008892084880637963) (lf 828759099868315690) (lf 155653)) (node (lf 6862972516324592599178) (lf 85769021194268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 630857) (lf 981886979388653626) (lf 630857) (lf 630857)) (node (lf 141303956054201) (lf 1130525564072607792) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 900799099506311300) (lf 9060401204) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1532083) (lf 12885770304) (lf 1532083) (lf 1532083)) (node (lf 139653010940122) (lf 8486529206778466173004) (lf 139653010940122) (lf 139653010940122)) (node (lf 3178765) (lf 6125012661583527231496) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 139646433148939) (lf 1204243) (lf 1204243)) (node (lf 12953559217) (lf 837764094462738476) (lf 12953559217) (lf 12953559217)) (node (lf 135805726941383) (lf 1144037459111002208) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522881) (lf 972858892767887372) (lf 3522881) (lf 3522881))) (node (node (lf 12684861589) (lf 136347495333912) (lf 12684861589) (lf 12684861589)) (node (lf 110514274869385) (lf 1008911876090232884) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976881) (lf 1130496975025029142) (lf 7449976881) (lf 7449976881)) (node (lf 3408241) (lf 8191246162823429537812) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204359) (lf 13422878792) (lf 891820490707484740) (lf 1204359)) (node (lf 97318390292645) (lf 1035913683316555804) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531287650685190164) (lf 105560230494272) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2056429) (lf 1130525565549002822) (lf 2056429) (lf 2056429))) (node (node (lf 80999653353768227677749252) (lf 981886979388424203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577405079) (lf 125358016593996) (lf 16577405079) (lf 16577405079)) (node (lf 7181492323) (lf 1026940568519524436) (lf 7181492323) (lf 7181492323)) (node (lf 3326231) (lf 7305658325498614562824) (lf 3326231) (lf 3326231))) (node (node (lf 29139004497941) (lf 125353386131556) (lf 29139004497941) (lf 29139004497941)) (node (lf 15235342531) (lf 9371846803936382615596) (lf 15235342531) (lf 15235342531)) (node (lf 7047258185) (lf 1103473177297993736) (lf 7047258185) (lf 7047258185)) (node (lf 3342667) (lf 7305658327697637818380) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 1008926169741606936) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1117004865827602484) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007699) (lf 1130534358689366042) (lf 1007699) (lf 1007699)) (node (lf 3391869) (lf 909828289865531414) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483134469) (lf 15435874315) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 12765696389844702937114) (lf 1144019866924957760) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1720444884832141422) (lf 6051162634893771505672) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 253969) (lf 1117002668079775816) (lf 253969) (lf 253969)) (node (lf 12550758555) (lf 16643981398) (lf 12550758555) (lf 12550758555)) (node (lf 107598678076773038304034852) (lf 1144050653250650196) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227943) (lf 972874285662470152) (lf 3227943) (lf 3227943))) (node (node (lf 10256777027746147745798) (lf 864776894657298456) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1026932878649893058) (lf 1008900880974135340) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 109412288167125515646877738) (lf 1130531058946473992) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391835) (lf 972886380558991372) (lf 3391835) (lf 3391835))) (node (node (lf 55528894341157) (lf 126454307012636) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167947789) (lf 139646433148980) (lf 5167947789) (lf 5167947789)) (node (lf 2056403) (lf 1103478676869480486) (lf 2056403) (lf 2056403)) (node (lf 112159246352395) (lf 999900282681540634) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1105927) (lf 981879282806915083) (lf 1105927) (lf 1105927)) (node (lf 1958063) (lf 12482936890) (lf 1958063) (lf 1958063)) (node (lf 14832738461) (lf 1026932871938080844) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 7305577260705321746440) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 125351037141003) (lf 1695879) (lf 1695879)) (node (lf 2089147) (lf 16643981418) (lf 2089147) (lf 2089147)) (node (lf 61029942616103) (lf 139646433312854) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391797) (lf 8781541966586139164680) (lf 3391797) (lf 3391797))) (node (node (lf 837755303000948874) (lf 15033171992) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8486430125394151096454) (lf 1026915280154820652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307430383788) (lf 1103512759985618956) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375461) (lf 7305658332095684329492) (lf 3375461) (lf 3375461))) (node (node (lf 10847144907794593103878) (lf 85769020932124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 778319) (lf 1117019159478976564) (lf 778319) (lf 778319)) (node (lf 8523800679) (lf 1130500274902138922) (lf 8523800679) (lf 8523800679)) (node (lf 9328820248) (lf 8781415882289246978086) (lf 9328820248) (lf 9328820248))))) (node (node (node (node (lf 155659) (lf 11543085063) (lf 8560081977201117233194) (lf 155659)) (node (lf 837765199679471754) (lf 1008892084881113116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396644405983100600336) (lf 1035930175990972474) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 9445854497302812229816) (lf 134703463465030) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 109960827576452) (lf 123154631229492) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550824083) (lf 13422461000) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 9150621000632472748108) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 7453178234893030866952) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 119853881704459) (lf 10134659219) (lf 10134659219)) (node (lf 17248559281) (lf 9150422824656682041388) (lf 17248559281) (lf 17248559281)) (node (lf 9076870068535266394310) (lf 9372063007504822370404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 6051207673089068548108) (lf 3227973) (lf 3227973))) (node (node (lf 2080595991) (lf 1116998268757737496) (lf 2080595991) (lf 2080595991)) (node (lf 128107668906181) (lf 109956800512052) (lf 128107668906181) (lf 128107668906181)) (node (lf 893033) (lf 1130525562327777302) (lf 893033) (lf 893033)) (node (lf 3391859) (lf 1044953870738718740) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 1106004) (lf 1071964475802632260) (lf 1335435)) (node (lf 130303739125925) (lf 9372062967922403770396) (lf 130303739125925) (lf 130303739125925)) (node (lf 136904298930377) (lf 1008911876090413120) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 1130525565817438282) (lf 2105581) (lf 2105581))) (node (node (lf 95118293082253) (lf 1116994970222805003) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023575) (lf 704596) (lf 2023575) (lf 2023575)) (node (lf 15369789603) (lf 1144034160575987796) (lf 15369789603) (lf 15369789603)) (node (lf 3195163) (lf 8560036922513145774088) (lf 3195163) (lf 3195163))) (node (node (lf 83417800140907063963435012) (lf 1144039658134208523) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 55530505150531) (lf 8412634126500250615852) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608659657) (lf 1130500272620437512) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244369) (lf 7453250294686092181516) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 1117018059967332376) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 123151745450036) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 1103478676735262756) (lf 679987) (lf 679987)) (node (lf 3506557) (lf 1071957876451164182) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630814725) (lf 1138794) (lf 8781560015069509140550) (lf 4630814725)) (node (lf 3154468903) (lf 13690830900) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 9371864833728054919240) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067231) (lf 828739306377019400) (lf 17249067231) (lf 17249067231))) (node (node (lf 385031) (lf 981896874993221643) (lf 385031) (lf 385031)) (node (lf 12685107373) (lf 139652607492186) (lf 12685107373) (lf 12685107373)) (node (lf 125909316706469) (lf 1117012562409111638) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162411) (lf 118759604944904) (lf 3162411) (lf 3162411))) (node (node (lf 153933305790472) (lf 85769020735512) (lf 153933305790472) (lf 153933305790472)) (node (lf 1026932878448541828) (lf 1144008871808516140) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742821) (lf 1130484879725854732) (lf 7315742821) (lf 7315742821)) (node (lf 3539291) (lf 1071975467966119948) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565667) (lf 774704901304713244) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 1117012562409111604) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 101166210834470) (lf 1728691) (lf 1728691)) (node (lf 1105944) (lf 972870989006585892) (lf 1105944) (lf 1105944)))) (node (node (node (lf 581639) (lf 1035922481624170540) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 126456320278586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701911) (lf 1144026463994544204) (lf 69825498701911) (lf 69825498701911)) (node (lf 3252619) (lf 8559955857719852957704) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 136348770959444) (lf 1140957193) (lf 1140957193)) (node (lf 1581121) (lf 900814488306352172) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 9371954915616207143002) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 8560289124092278980616) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 16643981336) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 1116987273641803820) (lf 1646665) (lf 1646665)) (node (lf 7449960527) (lf 1130496974890811412) (lf 7449960527) (lf 7449960527)) (node (lf 3506533) (lf 828759098391920660) (lf 3506533) (lf 3506533))) (node (node (lf 1035923583015338118) (lf 837755298369716252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 1144050653250650164) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 1130525563669954602) (lf 16712130791) (lf 16712130791)) (node (lf 136347495104523) (lf 891813892429758502) (lf 136347495104523) (lf 136347495104523))))) (node (node (node (node (lf 548883) (lf 1105972) (lf 891813893100847152) (lf 548883)) (node (lf 24741897609229) (lf 1116978477548617756) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 9372062984415078187066) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 14497022075) (lf 1007707) (lf 1007707))) (node (node (lf 352267) (lf 136348770959412) (lf 352267) (lf 352267)) (node (lf 1387172460461588500) (lf 125357748158536) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17248821471) (lf 119852807929940) (lf 17248821471) (lf 17248821471)) (node (lf 3293455) (lf 6272631650169745866760) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 1026943867054456843) (lf 10403111059) (lf 10403111059)) (node (lf 6644342851) (lf 864785692227010604) (lf 6644342851) (lf 6644342851)) (node (lf 9076870068535266164902) (lf 1144050653250650218) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 7305586270103599759372) (lf 3227975) (lf 3227975))) (node (node (lf 15100780689) (lf 1008918473160097816) (lf 15100780689) (lf 15100780689)) (node (lf 1044953874296258756) (lf 1144024264971190324) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974965) (lf 1130500273828397082) (lf 974965) (lf 974965)) (node (lf 3424633) (lf 6493992586751244533782) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 14630871130) (lf 1044943977549987910) (lf 1597603)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 16644776136) (lf 8265123235300205346880) (lf 16644776136) (lf 16644776136)) (node (lf 2007261) (lf 134706148081774) (lf 2007261) (lf 2007261))) (node (node (lf 112710479093893) (lf 105562445086784) (lf 112710479093893) (lf 112710479093893)) (node (lf 1531963) (lf 15435874388) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 125351439925332) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 7231889363602151653384) (lf 3440925) (lf 3440925))) (node (node (lf 10470203538) (lf 139646433312779) (lf 10470203538) (lf 10470203538)) (node (lf 97926090784102505085681668) (lf 94563772039212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541542600) (lf 1103490769484300296) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424597) (lf 972874285930905612) (lf 3424597) (lf 3424597))) (node (node (lf 11476983971) (lf 102265050841116) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 136347495596084) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 1130514568150859812) (lf 2007267) (lf 2007267)) (node (lf 3408255) (lf 8560181045397803286550) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 8781695123058330501190) (lf 13221568645)) (node (lf 11879702695) (lf 15033172020) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029609626) (lf 109958277021768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249067257) (lf 972854494452875272) (lf 17249067257) (lf 17249067257))) (node (node (lf 81605370723245044590002182) (lf 112157300195339) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12684992669) (lf 136354475212896) (lf 12684992669) (lf 12684992669)) (node (lf 130307497435301) (lf 1117015860944044118) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440941) (lf 7305793433487435923464) (lf 3440941) (lf 3440941))) (node (node (lf 50029859659795) (lf 426008) (lf 50029859659795) (lf 50029859659795)) (node (lf 56630687883331) (lf 981879283881033772) (lf 56630687883331) (lf 56630687883331)) (node (lf 893005) (lf 1130496974353940492) (lf 893005) (lf 893005)) (node (lf 3318163) (lf 8559964871516177481748) (lf 3318163) (lf 3318163))) (node (node (lf 125355399856260) (lf 774704903586414620) (lf 125355399856260) (lf 125355399856260)) (node (lf 990904631520952460) (lf 123152416636980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958549) (lf 1130512369261789222) (lf 958549) (lf 958549)) (node (lf 9328558104) (lf 8560081973902582349860) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 1630343) (lf 105557411659787) (lf 1630343) (lf 1630343)) (node (lf 105564995961004) (lf 109964048269376) (lf 105564995961004) (lf 105564995961004)) (node (lf 105785658228184424664121374) (lf 1144026463994560588) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 6272568599774962565128) (lf 3514795) (lf 3514795))) (node (node (lf 139273) (lf 119855827861590) (lf 139273) (lf 139273)) (node (lf 21475369008) (lf 981879282806980652) (lf 21475369008) (lf 21475369008)) (node (lf 135805726957799) (lf 9371981937213971415130) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473723) (lf 6051198665889813790732) (lf 3473723) (lf 3473723))) (node (node (lf 1279038238836817932) (lf 94563637493784) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7047028807) (lf 981886979388424244) (lf 7047028807) (lf 7047028807)) (node (lf 140203773452495) (lf 101165002874900) (lf 140203773452495) (lf 140203773452495)) (node (lf 3457383) (lf 891813891221798932) (lf 3457383) (lf 3457383))) (node (node (lf 58827831877675) (lf 864776895999770652) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 918836584336949306) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 134702523875376) (lf 2023655) (lf 2023655)) (node (lf 85765396856843) (lf 1044936279760633894) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 972885283463266352) (lf 1138821)) (node (lf 11068532859376786292772) (lf 9371927859933582409756) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 46734814781461) (lf 9150503900445091135552) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 1103490773510832196) (lf 2056379) (lf 2056379))) (node (node (lf 1400971) (lf 918836583665713163) (lf 1400971) (lf 1400971)) (node (lf 1515687) (lf 139651399532616) (lf 1515687) (lf 1515687)) (node (lf 1859683) (lf 7114244180) (lf 1859683) (lf 1859683)) (node (lf 3211543) (lf 7305649318299359805448) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 123152416636939) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 7527172396562072010796) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1130484879457419272) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162443) (lf 7453178237092054122508) (lf 3162443) (lf 3162443))) (node (node (lf 15033958556) (lf 139646433132568) (lf 15033958556) (lf 15033958556)) (node (lf 1044953874296242312) (lf 1008918473160097844) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974947) (lf 909811794976522266) (lf 974947) (lf 974947)) (node (lf 3539321) (lf 6494019608349008805910) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 15301927012) (lf 1044957171689521246) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 119858310889516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232909840411) (lf 8486511185782886891584) (lf 52232909840411) (lf 52232909840411)) (node (lf 1810621) (lf 1130534363923857512) (lf 1810621) (lf 1810621))) (node (node (lf 7526974222789667537028) (lf 109960223178824) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11585104749883086422042) (lf 14630469718) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280644) (lf 1117019159478976596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 8191120055436793167880) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 1144050653250650123) (lf 1237015) (lf 1237015)) (node (lf 125907840344261) (lf 94565114216492) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076604459) (lf 134704671031304) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359063) (lf 909828289194442764) (lf 3359063) (lf 3359063))) (node (node (lf 15235113123) (lf 10469687324) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 125351037157428) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 1103512761596231716) (lf 2023651) (lf 2023651)) (node (lf 3539327) (lf 828753601236353050) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074183301) (lf 864785690750451723) (lf 11074183301) (lf 11074183301)) (node (lf 1433771) (lf 16643981364) (lf 1433771) (lf 1433771)) (node (lf 14832853197) (lf 1035937872572366920) (lf 14832853197) (lf 14832853197)) (node (lf 17249018049) (lf 6124985639985762959368) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695889) (lf 9060401236) (lf 1695889) (lf 1695889)) (node (lf 17114341563) (lf 139653278580836) (lf 17114341563) (lf 17114341563)) (node (lf 9003074083391570215076) (lf 1144039658134208598) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 7453376393276635529224) (lf 3211569) (lf 3211569))) (node (node (lf 102814874558611) (lf 13690830872) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217821735768159698950) (lf 8486511174787770613804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 1130512367516958732) (lf 7315497005) (lf 7315497005)) (node (lf 3440993) (lf 828752501322055700) (lf 3440993) (lf 3440993))) (node (node (lf 1324083581831888902) (lf 9371720694350722990108) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1062970472097415308) (lf 125351439925300) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023543) (lf 1103509463195516966) (lf 2023543) (lf 2023543)) (node (lf 109960223064088) (lf 972886382169604132) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 9740205138888510980100) (lf 112159514787892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 119859653066816) (lf 1466419) (lf 1466419)) (node (lf 140202833862875) (lf 9371927886321861476428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 7453160220494521352200) (lf 3227913) (lf 3227913))) (node (node (lf 11879456909) (lf 9060565078) (lf 11879456909) (lf 11879456909)) (node (lf 1581233) (lf 94565113954348) (lf 1581233) (lf 1581233)) (node (lf 128108608413863) (lf 9150612004428334268512) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 828743704692031500) (lf 3408193) (lf 3408193))) (node (node (lf 12684861595) (lf 1116987273641295896) (lf 12684861595) (lf 12684861595)) (node (lf 4899512329) (lf 1116994970222805044) (lf 4899512329) (lf 4899512329)) (node (lf 131407076245678) (lf 1130531059751780372) (lf 131407076245678) (lf 131407076245678)) (node (lf 3457387) (lf 7453367392674450538516) (lf 3457387) (lf 3457387))) (node (node (lf 90068884532267570048622602) (lf 918820093004709916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 1026922976333430842) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161204) (lf 1130512369932877872) (lf 206716307161204) (lf 206716307161204)) (node (lf 85767544340491) (lf 8560181054193896308774) (lf 85767544340491) (lf 85767544340491)))))) (node (node (node (node (node (lf 286725) (lf 85769020735499) (lf 7305703380186586021930) (lf 286725)) (node (lf 783720904639398026) (lf 1116978477548601372) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 794701) (lf 1116994970223034426) (lf 794701) (lf 794701)) (node (lf 136904835801273) (lf 1103509463866605616) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 900799099506311300) (lf 5771788299) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466531) (lf 136352327729216) (lf 1466531) (lf 1466531)) (node (lf 1144037465621479630) (lf 1026932872340865100) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195149) (lf 6272586614173472079880) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 1008926172358901850) (lf 1543675923) (lf 1543675923)) (node (lf 12953526449) (lf 8043618180232095678508) (lf 12953526449) (lf 12953526449)) (node (lf 135805726941351) (lf 9372063005305799114848) (lf 135805726941351) (lf 135805726941351)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 12684861581) (lf 139646432870424) (lf 12684861581) (lf 12684861581)) (node (lf 128107668906183) (lf 105560230330420) (lf 128107668906183) (lf 128107668906183)) (node (lf 909417) (lf 1130500273559961622) (lf 909417) (lf 909417)) (node (lf 3457393) (lf 8560181044298291658772) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335431) (lf 13422911560) (lf 909834889216999492) (lf 1335431)) (node (lf 97318390292621) (lf 9371981903129110954012) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1116998268757901376) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056413) (lf 1103509465343000646) (lf 2056413) (lf 2056413))) (node (node (lf 81000833945388945089052676) (lf 981886982677020730) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466519) (lf 13691076684) (lf 1466519) (lf 1466519)) (node (lf 106993846205060452603936802) (lf 1035947767908483156) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3408153) (lf 7453232278088559411208) (lf 3408153) (lf 3408153))) (node (node (lf 46731190542357) (lf 125351439925259) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161633475) (lf 918828887621337132) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 1130494775062216712) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490125) (lf 7453232280287582666764) (lf 3490125) (lf 3490125))) (node (node (lf 3422855203) (lf 1144034160575987736) (lf 3422855203) (lf 3422855203)) (node (lf 99739700883462732043010058) (lf 1144026463994478644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007667) (lf 1103473179177041956) (lf 1007667) (lf 1007667)) (node (lf 3416479) (lf 118759605059606) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 15436177510) (lf 8560199085085080240196) (lf 4630618117)) (node (lf 3288719403) (lf 139649520484396) (lf 3288719403) (lf 3288719403)) (node (lf 12765696388194831515674) (lf 9372062987713613070400) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141406) (lf 6124949611188743929864) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 253963) (lf 112155823800331) (lf 253963) (lf 253963)) (node (lf 102816351084699) (lf 126458467762266) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474425541) (lf 1008926169741606998) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260711) (lf 882806691161735176) (lf 3260711) (lf 3260711))) (node (node (lf 10256777031044682629126) (lf 900805692213133336) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 918844288368394372) (lf 1026915279752052780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176132714901618730) (lf 1103512759717183496) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440987) (lf 8560181039900245147660) (lf 3440987) (lf 3440987))) (node (node (lf 55528357404677) (lf 10469851164) (lf 55528357404677) (lf 55528357404677)) (node (lf 12249124496039062568972) (lf 1008926169741606964) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056371) (lf 1130500274633703462) (lf 2056371) (lf 2056371)) (node (lf 9060401163) (lf 1044936278955327514) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 73735) (lf 1008900880973791243) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 1035940071327039564) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 7453151213295266594824) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 7114227723) (lf 1695919) (lf 1695919)) (node (lf 17114292399) (lf 17046683754) (lf 17114292399) (lf 17114292399)) (node (lf 57731273252903) (lf 1144050653250650198) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 8191264170624869285896) (lf 3424565) (lf 3424565))) (node (node (lf 981870491076804746) (lf 15301640216) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1035937878814244998) (lf 9150611975841031946284) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 1130534357749841932) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 6494019607249497178132) (lf 3391845) (lf 3391845))) (node (node (lf 11745419427) (lf 1116978477548339228) (lf 11745419427) (lf 11745419427)) (node (lf 909391) (lf 1144040757645852724) (lf 909391) (lf 909391)) (node (lf 8523800663) (lf 138001058709546) (lf 8523800663) (lf 8523800663)) (node (lf 9060401176) (lf 828759099599880230) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 286731) (lf 11543830572) (lf 1044936280029069354) (lf 286731)) (node (lf 1417261) (lf 1026906483659030556) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 9371981919621785370682) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 138001998348358) (lf 2056315) (lf 2056315))) (node (node (lf 1138699) (lf 125351036878859) (lf 1138699) (lf 1138699)) (node (lf 1387172460461703204) (lf 13422477384) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 23623114846) (lf 1117004865827848268) (lf 23623114846) (lf 23623114846)) (node (lf 3211535) (lf 972862191034384392) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 1117012562409111563) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 7379562415175108132908) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1117019159479009382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 6272568601973985820684) (lf 3342661) (lf 3342661))) (node (node (lf 6375596059) (lf 918844280247222296) (lf 6375596059) (lf 6375596059)) (node (lf 119310502109321) (lf 981894675969933364) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315726385) (lf 1130534358420930582) (lf 7315726385) (lf 7315726385)) (node (lf 3252619) (lf 8560289130689348747284) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 688139) (lf 909835988728627270) (lf 1597579)) (node (lf 130303739125901) (lf 11543150636) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007624) (lf 105560230510656) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105565) (lf 1103509465611436106) (lf 2105565) (lf 2105565))) (node (node (lf 112710479126669) (lf 1116994971498381370) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107986675349635222) (lf 14630469716) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15504007363) (lf 123152416637012) (lf 15504007363) (lf 15504007363)) (node (lf 3244315) (lf 8781397851398063046664) (lf 3244315) (lf 3244315))) (node (node (lf 83418980732527781374738436) (lf 136347495776267) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412161093) (lf 8486421102795223040044) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 134702523547656) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342673) (lf 972870987395973132) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 139646433312792) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 125351037141044) (lf 120410416455883) (lf 120410416455883)) (node (lf 111830139851395718072385586) (lf 1130500274499485732) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3539325) (lf 7453367393773962166294) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9463472261) (lf 16644104312) (lf 1044953874094161990) (lf 9463472261)) (node (lf 7449468971) (lf 688180) (lf 7449468971) (lf 7449468971)) (node (lf 120410684874907) (lf 109956934828104) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783967) (lf 7231754255613330292744) (lf 17114783967) (lf 17114783967))) (node (node (lf 385055) (lf 1008918473160097803) (lf 385055) (lf 385055)) (node (lf 12685107357) (lf 125359358771296) (lf 12685107357) (lf 12685107357)) (node (lf 130307766132933) (lf 1026943867054456918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309867) (lf 999900281473581064) (lf 3309867) (lf 3309867))) (node (node (lf 153933305774088) (lf 1116978477548142616) (lf 153933305774088) (lf 153933305774088)) (node (lf 1026932878649892996) (lf 8265123224305089069100) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315742797) (lf 1103472078054785036) (lf 7315742797) (lf 7315742797)) (node (lf 3162463) (lf 8560289126291302236172) (lf 3162463) (lf 3162463))) (node (node (lf 125905692565637) (lf 6862963500321660567580) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 1144034160575987764) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 138001058676774) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1138712) (lf 8560054952304818077732) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1122439) (lf 94567328989228) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 12483117114) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825364451415) (lf 1008918473160179788) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293443) (lf 8781316786604770230280) (lf 3293443) (lf 3293443))) (node (node (lf 3288473613) (lf 139647037456468) (lf 3288473613) (lf 3288473613)) (node (lf 21475369008) (lf 918828887084269612) (lf 21475369008) (lf 21475369008)) (node (lf 131407277777123) (lf 1026940568922259546) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359035) (lf 8781650052977196253192) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 17046683672) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 1144008871808679980) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 1103478675661520916) (lf 8523735143) (lf 8523735143)) (node (lf 3539301) (lf 7305703368091958116372) (lf 3539301) (lf 3539301))) (node (node (lf 1400875) (lf 8412553052910864777244) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 864793390150582330) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 1103509463463952426) (lf 2040055) (lf 2040055)) (node (lf 139647037456408) (lf 909828290939273254) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 548899) (lf 425995) (lf 118759605272624) (lf 548899)) (node (lf 26941055082509) (lf 1144000075715493916) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 7527172407557188288576) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 138003608961118) (lf 1007675) (lf 1007675))) (node (node (lf 614411) (lf 139647037456436) (lf 614411) (lf 614411)) (node (lf 1515699) (lf 126457259802696) (lf 1515699) (lf 1515699)) (node (lf 15101305049) (lf 123151745466452) (lf 15101305049) (lf 15101305049)) (node (lf 3326223) (lf 6493992579054663139336) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 1026943869671735392) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 8412580083304722071596) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 1103458883646619656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 7453160222693544607756) (lf 3260743) (lf 3260743))) (node (node (lf 15101075613) (lf 119852807913496) (lf 15101075613) (lf 15101075613)) (node (lf 972888033719779464) (lf 112155823800372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 958563) (lf 138001058578458) (lf 958563) (lf 958563)) (node (lf 3449251) (lf 7305649325995941199894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 15033491552) (lf 1071965575314260038) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354476007624) (lf 981890278997311552) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007229) (lf 138004682965102) (lf 2007229) (lf 2007229))) (node (node (lf 112711552835717) (lf 1026926274868150283) (lf 112711552835717) (lf 112711552835717)) (node (lf 1414197357163462698) (lf 868436) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 59930430971941) (lf 1117018059967332436) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490077) (lf 7305676339897124077576) (lf 3490077) (lf 3490077))) (node (node (lf 10000416900) (lf 139647305891946) (lf 10000416900) (lf 10000416900)) (node (lf 97926681079912863791333380) (lf 981879282807242796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093896) (lf 1130512367248523272) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473749) (lf 8560081960708442816524) (lf 3473749) (lf 3473749))) (node (node (lf 12013854883) (lf 109961632350236) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300426) (lf 139646433132596) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007251) (lf 134704671260708) (lf 2007251) (lf 2007251)) (node (lf 3441023) (lf 972888580253368342) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000375941) (lf 94561490010123) (lf 8560289160376162697290) (lf 10000375941)) (node (lf 1450159) (lf 15301640244) (lf 1450159) (lf 1450159)) (node (lf 9224362949183415074970) (lf 981894677043822664) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067233) (lf 8559919828922833928200) (lf 17249067233) (lf 17249067233))) (node (node (lf 1187979) (lf 112159515033676) (lf 1187979) (lf 1187979)) (node (lf 864795044787617948) (lf 126459138850916) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074085041039229124) (lf 1144037459110920278) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 7453367386077380771848) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 12482723864) (lf 50031738740763) (lf 50031738740763)) (node (lf 98530627489893313900199942) (lf 9150566939844758159404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892973) (lf 1103478675124649996) (lf 892973) (lf 892973)) (node (lf 3342687) (lf 7305604288900155785236) (lf 3342687) (lf 3342687))) (node (node (lf 1026915284114751620) (lf 8486276978811053899804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062962225558880396) (lf 1117015860944044084) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958517) (lf 1103492970520854566) (lf 958517) (lf 958517)) (node (lf 102258473893899) (lf 891813892295540772) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 40133852274697) (lf 109960223064116) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318457409680) (lf 112163071557696) (lf 97318457409680) (lf 97318457409680)) (node (lf 105785658228184424395685918) (lf 8486484170782192386124) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3383707) (lf 828744803935240200) (lf 3383707) (lf 3383707))) (node (node (lf 401425) (lf 119852807929867) (lf 401425) (lf 401425)) (node (lf 1581245) (lf 1008900880973856812) (lf 1581245) (lf 1581245)) (node (lf 131407277777095) (lf 1117012562409242714) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 6124985642184786214924) (lf 3506491) (lf 3506491))) (node (node (lf 156132597465100) (lf 1008900880973791256) (lf 156132597465100) (lf 156132597465100)) (node (lf 4899528713) (lf 1026922976333217844) (lf 4899528713) (lf 4899528713)) (node (lf 140203773452463) (lf 138001058529300) (lf 140203773452463) (lf 140203773452463)) (node (lf 3359083) (lf 118759605043220) (lf 3359083) (lf 3359083))) (node (node (lf 58827831894059) (lf 9150449837458353291292) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 918836585679126586) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 101166881923120) (lf 2039929) (lf 2039929)) (node (lf 85771235524636) (lf 1071957877524906022) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 972886382974910512) (lf 1204357)) (node (lf 11068532859376786292748) (lf 9371954881531346681884) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1531287650685304900) (lf 981890277923520576) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007725) (lf 1103509465208782916) (lf 1007725) (lf 1007725))) (node (node (lf 1663115) (lf 102260219002891) (lf 1663115) (lf 1663115)) (node (lf 1515671) (lf 13690896460) (lf 1515671) (lf 1515671)) (node (lf 6913040483) (lf 136347495612500) (lf 6913040483) (lf 6913040483)) (node (lf 3227927) (lf 972867688592605192) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 900814489246040108) (lf 15235326147) (lf 15235326147)) (node (lf 8121032807) (lf 1130485978969063432) (lf 8121032807) (lf 8121032807)) (node (lf 3195211) (lf 972867688861040652) (lf 3195211) (lf 3195211))) (node (node (lf 123158188490896) (lf 119852807929880) (lf 123158188490896) (lf 123158188490896)) (node (lf 1663051) (lf 1026932871938015284) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 909811795379175450) (lf 974931) (lf 974931)) (node (lf 3187075) (lf 828759098526138390) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 15301640203) (lf 1071978769453793374) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 125355869110316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 50033349713947) (lf 1008911876761583680) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445858999802391134396) (lf 5460866824533992112136) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 7527046280383705464964) (lf 1026930675263766600) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685107371) (lf 15301640278) (lf 12685107371) (lf 12685107371)) (node (lf 107598678076773038304280612) (lf 1144040757645852756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 8560054936911655288840) (lf 3309861) (lf 3309861))) (node (node (lf 47830836387863) (lf 1144050654123114616) (lf 47830836387863) (lf 47830836387863)) (node (lf 112713432342661) (lf 1116987273641623596) (lf 112713432342661) (lf 112713432342661)) (node (lf 109412288176133265261609034) (lf 138003205914632) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424599) (lf 1044936278015803404) (lf 3424599) (lf 3424599))) (node (node (lf 8338730055520019054755) (lf 119857237147676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996997) (lf 126450683002932) (lf 5167996997) (lf 5167996997)) (node (lf 2023635) (lf 1130534359360454692) (lf 2023635) (lf 2023635)) (node (lf 9059893259) (lf 7305658335394219212826) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 13221666949) (lf 918828887084204043) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 17046683700) (lf 16040452267) (lf 16040452267)) (node (lf 14832853149) (lf 9371981927318366765128) (lf 14832853149) (lf 14832853149)) (node (lf 17248821441) (lf 6493920521460625080328) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433739) (lf 5772050443) (lf 1433739) (lf 1433739)) (node (lf 2089153) (lf 15435907174) (lf 2089153) (lf 2089153)) (node (lf 9003074085041038983332) (lf 1117019159478976598) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244337) (lf 972886380290555912) (lf 3244337) (lf 3244337))) (node (node (lf 120407060603027) (lf 688152) (lf 120407060603027) (lf 120407060603027)) (node (lf 127007083520195) (lf 1008900881645305900) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676941) (lf 1130514566540247052) (lf 15906676941) (lf 15906676941)) (node (lf 3490145) (lf 972867689397911572) (lf 3490145) (lf 3490145))) (node (node (lf 10847144907794593103878) (lf 900805692213329948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1117018059967332404) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 1103512761730449446) (lf 8523817079) (lf 8523817079)) (node (lf 112155286503435) (lf 1044953871812460580) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 9740205143286557491204) (lf 9060384820) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959857203) (lf 123158187999296) (lf 3959857203) (lf 3959857203)) (node (lf 140202833862863) (lf 1008918473831350348) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260681) (lf 972859992011096072) (lf 3260681) (lf 3260681))) (node (node (lf 1187977) (lf 136348502523990) (lf 1187977) (lf 1187977)) (node (lf 2105537) (lf 1116987273641361452) (lf 2105537) (lf 2105537)) (node (lf 131407143526599) (lf 1035951066711900256) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440961) (lf 7231790286609372577804) (lf 3440961) (lf 3440961))) (node (node (lf 14832345243) (lf 109955995041816) (lf 14832345243) (lf 14832345243)) (node (lf 7047028745) (lf 900825483422728244) (lf 7047028745) (lf 7047028745)) (node (lf 139654017433774) (lf 1103512760522489876) (lf 139654017433774) (lf 139654017433774)) (node (lf 3539307) (lf 972885281584218132) (lf 3539307) (lf 3539307))) (node (node (lf 90068884532267569981440010) (lf 9150503880653881835548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 102261695610938) (lf 16040845519) (lf 16040845519)) (node (lf 206716307144808) (lf 1130514568956166192) (lf 206716307144808) (lf 206716307144808)) (node (lf 85771235786780) (lf 8781541983078813581350) (lf 85771235786780) (lf 85771235786780)))))) (node (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 972874287944171562) (lf 548869)) (node (lf 837765199746654346) (lf 1144000075715477532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 794697) (lf 981886980462428218) (lf 794697) (lf 794697)) (node (lf 9445854497302812360920) (lf 1130534360165761072) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 109960357789828) (lf 119852807651339) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466515) (lf 139650862661696) (lf 1466515) (lf 1466515)) (node (lf 139653010940110) (lf 9150611993433217990732) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244301) (lf 828747002958528520) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 1008926169741606923) (lf 1812111379) (lf 1812111379)) (node (lf 141300197695665) (lf 8412553061706957799468) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 1117018059967381604) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 8559955859918876213260) (lf 3178821) (lf 3178821))) (node (node (lf 14832345229) (lf 102261695397912) (lf 14832345229) (lf 14832345229)) (node (lf 119310502125705) (lf 1116998268757737524) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944113) (lf 138001058545686) (lf 7449944113) (lf 7449944113)) (node (lf 3482023) (lf 972888580119150612) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 13690830859) (lf 118760410644548) (lf 1597575)) (node (lf 103915460059301) (lf 1116978477548781596) (lf 103915460059301) (lf 103915460059301)) (node (lf 12618104422856248672326) (lf 1144019866924777536) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056381) (lf 1103512763877933126) (lf 2056381) (lf 2056381))) (node (node (lf 81000834017446539126980612) (lf 1026922976333217803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12013854871) (lf 136353133035596) (lf 12013854871) (lf 12013854871)) (node (lf 15504023779) (lf 119853881704532) (lf 15504023779) (lf 15504023779)) (node (lf 3490073) (lf 972868788104249352) (lf 3490073) (lf 3490073))) (node (node (lf 46732801155093) (lf 1117018061242564708) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235375299) (lf 8043699245025388494892) (lf 15235375299) (lf 15235375299)) (node (lf 8121032777) (lf 1130496974085505032) (lf 8121032777) (lf 8121032777)) (node (lf 3178833) (lf 972868788372684812) (lf 3178833) (lf 3178833))) (node (node (lf 6644080675) (lf 1144037459110920216) (lf 6644080675) (lf 6644080675)) (node (lf 99740291179273090748661770) (lf 5772050484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 1130494776941264932) (lf 811091) (lf 811091)) (node (lf 3441021) (lf 999900282413105174) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483200005) (lf 1106026) (lf 8560289157077627813956) (lf 2483200005)) (node (lf 3288719399) (lf 12885426228) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066955) (lf 8486421118188385828936) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720444884832075870) (lf 6272523563778688778248) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 385035) (lf 112159246434380) (lf 385035) (lf 385035)) (node (lf 9224218816401005428890) (lf 14630600794) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474425509) (lf 1026940568519524438) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309863) (lf 891813890416492552) (lf 3309863) (lf 3309863))) (node (node (lf 10134634630) (lf 981870486713761816) (lf 10134634630) (lf 10134634630)) (node (lf 8412634141899923931268) (lf 94565114232876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 1130534357481406472) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 972888579582279692) (lf 3473755) (lf 3473755))) (node (node (lf 10773132750418740527108) (lf 136349911810076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121509793849541) (lf 1026940568519524404) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 101166210785318) (lf 1859795) (lf 1859795)) (node (lf 85763786211339) (lf 828753601907441700) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 188423) (lf 1026915279751708683) (lf 188423) (lf 188423)) (node (lf 4362477615) (lf 123157785346106) (lf 4362477615) (lf 4362477615)) (node (lf 53332690034775) (lf 112157300260940) (lf 53332690034775) (lf 53332690034775)) (node (lf 3219847) (lf 972858892499451912) (lf 3219847) (lf 3219847))) (node (node (lf 927837190414745734) (lf 136348502523988) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 2089135) (lf 139654620758136) (lf 2089135) (lf 2089135)) (node (lf 65428391780423) (lf 1008926170412744794) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473717) (lf 999917873659625480) (lf 3473717) (lf 3473717))) (node (node (lf 981886983818403978) (lf 15435874328) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1035941177416278150) (lf 9371972904725949218860) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449960551) (lf 1103473178103300116) (lf 7449960551) (lf 7449960551)) (node (lf 3424613) (lf 7305676346494193844244) (lf 3424613) (lf 3424613))) (node (node (lf 15503515811) (lf 1144000075715215388) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 136347495776308) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 1130512369530224682) (lf 7986798679) (lf 7986798679)) (node (lf 119852807421963) (lf 7305703377987562766374) (lf 119852807421963) (lf 119852807421963))))) (node (node (node (node (lf 548875) (lf 11543085067) (lf 8781541985277836836906) (lf 548875)) (node (lf 26941055131685) (lf 1035913683047989276) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1116994970223198266) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 138002266783818) (lf 1040507) (lf 1040507))) (node (node (lf 106507) (lf 136348502523956) (lf 106507) (lf 106507)) (node (lf 1387172460461703188) (lf 119860189937736) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101321437) (lf 1144026463994724428) (lf 15101321437) (lf 15101321437)) (node (lf 3244303) (lf 8781343808202534502408) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 7527136367765052981292) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 1144040757645885542) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 6493929530858903093260) (lf 3162439) (lf 3162439))) (node (node (lf 6375596055) (lf 1008916274136809496) (lf 6375596055) (lf 6375596055)) (node (lf 128106595131529) (lf 1026930672914726964) (lf 128106595131529) (lf 128106595131529)) (node (lf 860209) (lf 1130494776270176282) (lf 860209) (lf 860209)) (node (lf 3375481) (lf 828747003898052630) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 1106006) (lf 118760544862278) (lf 1335443)) (node (lf 97318390243469) (lf 102266124582956) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034163400) (lf 1116998268757917760) (lf 15034163400) (lf 15034163400)) (node (lf 2105533) (lf 1103512764146368586) (lf 2105533) (lf 2105533))) (node (node (lf 112711552868493) (lf 1144016568389681163) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711688377) (lf 15033172052) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 1117015860944044116) (lf 15504007331) (lf 15504007331)) (node (lf 3326235) (lf 6494019600652427411464) (lf 3326235) (lf 3326235))) (node (node (lf 85771907383428) (lf 136348770959466) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042054213) (lf 918828889097732140) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 138001058430984) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375445) (lf 8560054939110678544396) (lf 3375445) (lf 3375445))) (node (node (lf 12013838499) (lf 94568469331996) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 126450682986548) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 1103489671851704356) (lf 2023669) (lf 2023669)) (node (lf 3359103) (lf 8560172038198548529174) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000343173) (lf 16643981323) (lf 1071975471858434118) (lf 10000343173)) (node (lf 7449468967) (lf 704564) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029675210) (lf 1026930672914825288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114718431) (lf 7305541231908302716936) (lf 17114718431) (lf 17114718431))) (node (node (lf 647199) (lf 1026932871938015243) (lf 647199) (lf 647199)) (node (lf 12953559213) (lf 126458870415456) (lf 12953559213) (lf 12953559213)) (node (lf 130307766132901) (lf 1035951066443415638) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375405) (lf 1044936277747367944) (lf 3375405) (lf 3375405))) (node (node (lf 1269787) (lf 1144000075715018776) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 8412697176895033917484) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 1130493675819008012) (lf 7315742765) (lf 7315742765)) (node (lf 3211615) (lf 828744804740546580) (lf 3211615) (lf 3211615))) (node (node (lf 94569074278532) (lf 7084324429206577840156) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886822541) (lf 1026943867054456884) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 1103489671985922086) (lf 991349) (lf 991349)) (node (lf 94560952975371) (lf 828759099465662500) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1237127) (lf 1144008871808172043) (lf 1237127) (lf 1237127)) (node (lf 106114751766673) (lf 136351925076026) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364451359) (lf 112157300277324) (lf 69825364451359) (lf 69825364451359)) (node (lf 3318163) (lf 5682272789415183171592) (lf 3318163) (lf 3318163))) (node (node (lf 139277) (lf 139646433132555) (lf 139277) (lf 139277)) (node (lf 2621505) (lf 94563637559340) (lf 2621505) (lf 2621505)) (node (lf 128108608643271) (lf 9371972930014716657754) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391803) (lf 5534689831825006821388) (lf 3391803) (lf 3391803))) (node (node (lf 156132597514260) (lf 94561490010136) (lf 156132597514260) (lf 156132597514260)) (node (lf 57729259987013) (lf 9372062976718496792620) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 1130500273425743892) (lf 7449927727) (lf 7449927727)) (node (lf 3359079) (lf 8560081965106489327636) (lf 3359079) (lf 3359079))) (node (node (lf 58827026571307) (lf 837755299711893532) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 7527172404258653405242) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 1130534359763107882) (lf 17114783975) (lf 17114783975)) (node (lf 10470121500) (lf 118759605190694) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138740) (lf 1044936280431722544) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 8265123215508996046876) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 900825484362317888) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 134705745166440) (lf 2089211) (lf 2089211))) (node (node (lf 1155211) (lf 139646432870411) (lf 1155211) (lf 1155211)) (node (lf 12416606375) (lf 13422641224) (lf 12416606375) (lf 12416606375)) (node (lf 17248821465) (lf 125351037157460) (lf 17248821465) (lf 17248821465)) (node (lf 3227925) (lf 828752500516749320) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 1035951068658057312) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 864785693569187884) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 1130480481410842632) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 8559964867118130970636) (lf 3293511) (lf 3293511))) (node (node (lf 12886179984) (lf 7114227736) (lf 12886179984) (lf 12886179984)) (node (lf 1044945627757707400) (lf 112155958018100) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 958547) (lf 1130511268944838682) (lf 958547) (lf 958547)) (node (lf 3473785) (lf 828753600967917590) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 15033524320) (lf 122060287705182) (lf 1089541)) (node (lf 6936768500368374268044) (lf 11543412780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136354476007624) (lf 9150566950839874437184) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941725) (lf 1130534363252768862) (lf 1941725) (lf 1941725))) (node (node (lf 112711552966797) (lf 105560230330379) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414197357163462682) (lf 16643981396) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 57731139018789) (lf 1144039658134208596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522845) (lf 7453250292487068925960) (lf 3522845) (lf 3522845))) (node (node (lf 85771907383428) (lf 1144050653250650119) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907571876035) (lf 1008900880974118956) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080077512) (lf 1103492968507588616) (lf 136355080077512) (lf 136355080077512)) (node (lf 3490133) (lf 882806691430170636) (lf 3490133) (lf 3490133))) (node (node (lf 15235080355) (lf 112160655638556) (lf 15235080355) (lf 15235080355)) (node (lf 981896882577490058) (lf 119852807929908) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007219) (lf 1130525563267301412) (lf 2007219) (lf 2007219)) (node (lf 3473791) (lf 8560199059796312801302) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074117765) (lf 94567328546860) (lf 1071978771601277022) (lf 11074117765)) (node (lf 16040468655) (lf 15435874356) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956382669815962) (lf 9371927884122838220872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249067201) (lf 5534689829625983565832) (lf 17249067201) (lf 17249067201))) (node (node (lf 1187975) (lf 1117004867103031372) (lf 1187975) (lf 1187975)) (node (lf 1581243) (lf 15301689444) (lf 1581243) (lf 1581243)) (node (lf 9003074085041039229092) (lf 125351439925334) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 972885280778911752) (lf 3522861) (lf 3522861))) (node (node (lf 85232590831888008332066826) (lf 12885426200) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 9371927868729675431980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 1130500272888872972) (lf 7315693645) (lf 7315693645)) (node (lf 3375457) (lf 6272631656766815633428) (lf 3375457) (lf 3375457))) (node (node (lf 125355869642884) (lf 774704904928591900) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062970472097464460) (lf 1144037459110920244) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2040053) (lf 1130514568285077542) (lf 2040053) (lf 2040053)) (node (lf 105557411430411) (lf 118759605174308) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 9739988966106397196292) (lf 109955995041803) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105564995960976) (lf 12885590080) (lf 105564995960976) (lf 105564995960976)) (node (lf 105785658223678075989245982) (lf 981896876067078220) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178761) (lf 7231799291609604079624) (lf 3178761) (lf 3178761))) (node (node (lf 9731940489) (lf 123151745466379) (lf 9731940489) (lf 9731940489)) (node (lf 12953526449) (lf 1026915279751774252) (lf 12953526449) (lf 12953526449)) (node (lf 131407277777063) (lf 1144034160576118874) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 6272559594774731063308) (lf 3522875) (lf 3522875))) (node (node (lf 10537361557) (lf 1026915279751708696) (lf 10537361557) (lf 10537361557)) (node (lf 57729259986953) (lf 1035930175722176564) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017630414) (lf 1103490770289606676) (lf 139654017630414) (lf 139654017630414)) (node (lf 3391851) (lf 999900282278887444) (lf 3391851) (lf 3391851))) (node (node (lf 58827831861283) (lf 918820091662532636) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 9150503897146556252218) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 138001058758704) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 837755296490422283) (lf 7453376409769309945894) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 8560181059691454447664) (lf 1335429)) (node (lf 11068532857727317475340) (lf 1026906484061798428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1531287650685304852) (lf 1008911876090396736) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 208915397509228) (lf 1103512763743715396) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1155085) (lf 102263641784378) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 13690912844) (lf 2023609) (lf 2023609)) (node (lf 7181475939) (lf 139646433149012) (lf 7181475939) (lf 7181475939)) (node (lf 3277079) (lf 828753600028393480) (lf 3277079) (lf 3277079))) (node (node (lf 29139004465171) (lf 1144037459715145824) (lf 29139004465171) (lf 29139004465171)) (node (lf 13624729795) (lf 8486403088396713525292) (lf 13624729795) (lf 13624729795)) (node (lf 7047274569) (lf 1130488177992351752) (lf 7047274569) (lf 7047274569)) (node (lf 3244363) (lf 8560027917512914272268) (lf 3244363) (lf 3244363))) (node (node (lf 15033958544) (lf 123151745466392) (lf 15033958544) (lf 15033958544)) (node (lf 58829979623499) (lf 1035940071326974004) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 1130514567479771162) (lf 974899) (lf 974899)) (node (lf 3219847) (lf 7305703369191469744150) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 15301959780) (lf 1071984267011932264) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12765696389844703002698) (lf 9150593972437638709312) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089087) (lf 5534653800828964536328) (lf 2089087) (lf 2089087))) (node (node (lf 7527046286980976582794) (lf 109960223342664) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824107) (lf 15435874390) (lf 12550824107) (lf 12550824107)) (node (lf 107598678058756990325784612) (lf 136347495776340) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162407) (lf 828759097586614280) (lf 3162407) (lf 3162407))) (node (node (lf 10256524826167014998022) (lf 10469212184) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907571875973) (lf 1144008871808499756) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609002) (lf 1130525561388253192) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490135) (lf 1071957875780075532) (lf 3490135) (lf 3490135))) (node (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 5167996941) (lf 7114244148) (lf 5167996941) (lf 5167996941)) (node (lf 2023603) (lf 1103475378334548006) (lf 2023603) (lf 2023603)) (node (lf 1105931) (lf 7453250302382673575962) (lf 1105931) (lf 1105931)))) (node (node (node (lf 13221798021) (lf 94567328809004) (lf 13221798021) (lf 13221798021)) (node (lf 1433767) (lf 105565599039546) (lf 1433767) (lf 1433767)) (node (lf 15101305037) (lf 1144024264971468872) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758855778496) (lf 828743704423596040) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1695883) (lf 119852807913483) (lf 1695883) (lf 1695883)) (node (lf 17114341551) (lf 136354877866086) (lf 17114341551) (lf 17114341551)) (node (lf 1892455) (lf 1144040757645852758) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 8191246156226359771144) (lf 3309873) (lf 3309873))) (node (node (lf 120409073885339) (lf 704536) (lf 120409073885339) (lf 120409073885339)) (node (lf 127007486189767) (lf 9150593961442522431532) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676909) (lf 1103509461450686476) (lf 15906676909) (lf 15906676909)) (node (lf 3514795) (lf 6494001592850987663380) (lf 3514795) (lf 3514795))) (node (node (lf 1324114368157466630) (lf 981870486713958428) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 647243) (lf 1144039658134208564) (lf 647243) (lf 647243)) (node (lf 8121147495) (lf 1130534359494672422) (lf 8121147495) (lf 8121147495)) (node (lf 112159514787864) (lf 828755801064947750) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 9740205143287027277830) (lf 5637570571) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (node (lf 140202699612367) (lf 9150593979034708475980) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293449) (lf 8191029983444245594120) (lf 3293449) (lf 3293449))) (node (node (lf 11879456905) (lf 136348770959446) (lf 11879456905) (lf 11879456905)) (node (lf 106115557171377) (lf 1144008871808237612) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526567) (lf 9371981940512506298464) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473729) (lf 7305577262904345001996) (lf 3473729) (lf 3473729))) (node (node (lf 121506572230797) (lf 119852807651352) (lf 121506572230797) (lf 121506572230797)) (node (lf 119310502125765) (lf 918839882200645684) (lf 119310502125765) (lf 119310502125765)) (node (lf 1144045712428351662) (lf 1130534358286712852) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3285391) (lf 8560172037099036901396) (lf 3285391) (lf 3285391))) (node (node (lf 102815948431523) (lf 85767679016988) (lf 102815948431523) (lf 102815948431523)) (node (lf 1071978770998051014) (lf 1116994970223018042) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956185305) (lf 134704671359024) (lf 141303956185305) (lf 141303956185305)) (node (lf 85770967367708) (lf 8781559997477323096102) (lf 85770967367708) (lf 85770967367708)))))))
set_option maxRecDepth 524288 in
private def p27818 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34a88fc69d223b1e3434746918d2242cc09f46df8cde1b7a6c0d11b1b42063c6c0511b831606346c55119800e0d5a88bc53b158d445604880931b2138a604b81811c511a663ce8698a22701dc71ac0d31c6a19da887c58903ad442621281449c330bac85f4ddf81a6363634786db8cd61b0c88141d783ae36f470341d78db6075c313862304ca08e412d86c51c3135fe123806907430e84069497792ee1afa406c18b027d1b6e36d81d7045e381c8878d4701e201941148def048a442430d8617101a0ba40cb825f0302377c6bf910300761afc331867700ee38640a4829d1b1944460bc8d64a21f1b6c02b9096a17f09ac85f81daa21b1e7435f46db83ae442c12a861b0c2e1b6c17446ab8f3e1aaa885c6270c46186c11e82410136096c882510983ae189c311861b0c2e035406c82e904de03e411e9107848244160d6820aa14b1e743874dbd8c36185c12a82fb05d1075e0eb8e1887430e843494d658c3618640b3c09902cd1dfe07086c483af075c362c61b0c2e0be4174408181ee02020ebc0d901ba199c6f781d704aa381c1078dbd0422359402b80b904be377c14e8d8d00ae073c01790ed0302429234fc69f0efe1b12852cda30212062c0348d7f212e351c0a4803b01e228be09f80770d3225de3ce8676901b0be470c480b8f621e2236dc2f71c31199e30d86218136199a2d8c09d21490e860ed81f78cde1b1a0ebca410c3628bc40886db1bde07d40fb85b112ee152c24f880b101a203c30c8a3b0c2e29140eb862105d2036412f82551bbe381c0ed86c30cd61a3c1d080d301da03c46b28d47009a02021d0c60d10d60e84323853d21f31ecc3bbc7a50eed188670c82eb1482186c51788110db637bc0fa880b101e075c17b86211c0d433e36380d30cde1a4a59cc61b0c32433a36dc61b0ccf096c10341d78cce368c0c58b3883a3074400f81d68ccf0314061861b0c3202640b3817702d605e46bf8d650082028c34286670db60334061861b0c2e43e417482eb05f609ac70340c9819a0324881c1a903b543e630c861701ba039487c84891c6d2ce659c8d8ca1f3186c30c818f031a36346d190cf822605a271dc26b01a61b6471ac79d0d15188630c80f504d61b64331868b01a60f7c1f086209c53015405c486b8c320fb41f486219c52430c718408780da021a2d8c6230b8216c471a86211a8e01b471d808707220e3426a462190d6188c31085c10b7216c486784d709aa182402f829d1b1a073c0178951029204d46bf50cf90d638d43028e1896a301c412f81ab03d51e162c886718ce21e12435c86b16a2290a71dc6230b8216c4028805309b52d4628b860d165a185c5224b2d8bba190c58fd0650bed21ae71a8a43220638ec2d886230b8213542dc851d10d6142c1bf90ce90d7186458f886b16d22d4419d833721f22cb2881c5271c754406039831706c943fe0108033039d43f62f190fb8c8619d63d786750f431e8430f50f9876e0e7c71850f781fa0202876c61b0c32438e04c8168969f0fe424c4b39853a38624bbc977167238dc2488e34967318645a7861716722d9a4bbc619169e185c5b38b5908d225dc71b4b3988da2d120dbd0e30dd906d60da81b70b9919ce3398798962b05440b74b078bba439257bc7910dc71e943714977968a43b4583861508ca2c5416e8b670bca19143d786750e5e25dc59c8af721e3174c207841e962b2d6423290f1162943d62f38351084d43ce2f685d70cb60abc30550f1891a1d7433987018e020bba57bc12715ed43be8548034a1db0b8c5b38b5908ca2d14875c5e521ca43a63d786750eae1232873c7310f4a1d62872c60f0c89438e3d886e0a1570a3c372c61f21561b922fdc5cf0bf5413e1a8904e8e671e5439946a78ce61a9a870c72f0e831ec43a050df884e1cbc39dc7b10e75437635990db8f2a1b9286cc02f006212c286bc1bb04ba081283fc5c10b6641fa86ac2d10c79434e12c82048eb71e4c3ca875aa1a3194c30450cf8a4e28ca866c5d3081e1072865c01d00620d120d7c1af035a42f2864d0bd013606b412d8204844f06b41138202a18f01b407f8080a18b043c0975087863e421a861c09d07e60c7c1dc4c83990614642908c8a9907321c28e8c82a1830dcc76e50bf8d7e1e7436c42c78c360b2c16350bd8c360b1a85dc0db090142e630b8657216f0b3c31e436180e60d8285ac71521671dfc34f50b189de13e42e650af81be038c01a50ad8c3e1d9c855c7950f4d42a60d781b10b99429e03983f306c142961fa83b8a14717a424150a180e6181c2f58368a13f181421b509d87fa039a84dc1110831426622f83d6826f00c409b509781fa42560368080810703f4036838d01051d363ce874ca127042c098509188be0f6a847c5d70bd2182a846c06d071e0212845c10121130c1413b5087813a0fcc1d850859a7210ec69f50838c3e0bb43d187a50df5420623182d30c7941fe168907d88c618f283dc613073e153421f90798c3e1d0483bc7b10f4141d612e8206a0e7184c2a6839f0a8141c62e785f9097a41be3c887658f4a1d92836c61f0daa1e1c3d4506b88be18f2834c613073e1112833c5cf0bba183c28885150a2e15942fc864320cb1e3c831c7b10f5d41862e785e10bf5417e08d8164a0bb173c2fd859f0519416e3098467082610fa82cc2690aaa086a2fbc5cf0bed) (q (ReplayFast.packedGroup 6 0x11bc536466b8c2e186c12a8ddf05d10fc603286170c36026c4c0825b0cce376410582e9041a093c0d082eb03b61afc3ce86d904d6468a0f1c153235203cc33581530c3228bc86183f1031a02446de8c0d07e202440c681d7049a0194069868f0f1a1b0c0f18d86981b374c6bf8dfa944b0ba417b8e0c8cd7054c8d4866b04b619ac0a981d7145e185c30d80f3144a092412782e91b8a0bdc6e64a258c32027430d820b00660edc1dd8207041a16e486185c10a2a0fc40c6809100ca034c345879d0d06356c6a883cb016e28942b4856d18160544511466b8c3228bc861815307e2063404880651bde370412780f30cd61a748848d83053a3792512c6250c2e188c30d83db016e303430b8a249c6316246f14c0d82a230442b38c0c9ab700e40534a259452159c5124d519aa2356c1ba84e9226d07860f080d29c1f036c13b4a2f82a610ec1f8818d012203cc5178e0f1bd2097c12a8dd71afe37f2707ce3104a2469a517c43b01e6054c71883f1031a02440328e0f145e37a412680d30d1e1e343619149235336f46fb51a78b1237f28a4c24d1b6746a46eb4a2f80ca186c04d89810416375c0128033034206b41278db301a600f434590cf0f3a137c51791489c1f10ec07981531c620fc40c6809100ca469c6f4824d01a61a3c3c686c32352375c14d8e0ea353019488151a781be054c21d8e3107e2063404880650c3626041058dd70342093c1d0415382a636de1fb915c82a7098c30b81530af9362e1ef8065062a0dd41ab41539b1638ac06f83fb1c460c541ba81531bd636dc899d13322354696881919f0cc536de30b83751b1638ac18a83df00ca36dc8d24ddf85ee38526dbce2b07be03cc04880650e261e3434780d3048a468a0a9c61b01e602440328981041637640d081ad1b6e00f403d86770f3a198400b81531bbd46961ab919f89be15e28ccc0f101d6355a6c5c2631b1538868cc80d29b17185c2be91a70876063404883dd07f60fdc710919f1b1603cc084842522a209148d251a78876063430b857d0122037c1ee83f71bd203cc4c08dd722b246966de8dfc9bbf02441ef91a51bd6092c6ef51a587be02448ac91a39b7a380a8d0c2630af9467e14e8e0ea33b186c04d825d041600cc30c83f70771466e12e857ca3331a3c33d807a8d2b1a540694d8b9b1610ec6c451978f1a19a28cac4251b11421630690851b45464e14d8e14a32319ec395513780ca44da892c42522a1448634580d2a22b44546c881a9219d447610581a103b544168928e2a945f19dc51750cfa19e0772517c36306d601ea3c5c7a50f1616b2435c05b025d1a8603286a08dbb19ec36e46a1807a01da008c0650d421d4c36381db0022001451746a180ca19fc350912087e30fc443541e1a23a0782366c7530d9936b630d8dad1bc6026c882410b80de042c0a3470b8f1a1c2a8c7c06f028d1c6637c8718a31b042c09a513ba276034a8c5c057045246260d681cea30f1a340695185813626028c1c06501d6460a6bac1491ae9460e0518079230319ec343517f8826119c220517d8c2e186c8bdc25505d145a62e79168a2f3095411c517784a2082a4c0c61b13011bbe3d286eea2eb01b402790f6a2e7040413b51718e5a1be4344514180b604d2117c09701f608bc8a0516f9b7a364a4f1c7930df926060d982590415252e4a58981176204944f1494b9296048c0938a029297265c094894a8bf317e48b6c61f0f221e943d146738ce61cda3adc75b091945ae4f7812917f945a62ee85f8a21f36f48769111005e007488581ce9b0f443c6e24b078f661d0e3d287428f271e543c946938d26034a560cd870c8b2ce46ca460d8c3629b430c8ac70c2e2b943068ac10bca11b432287b30f4a1bbc58347318f4a1cc28b3c5d504fa0a3a8b2c2f71b2915de89884df0aed458e2f2846b0c89458613e828ca2bf026430d820922ab00bc8764e2981f238a2583c2b704fa29623d7c7b10f5e2c1a362c6170d8a45540eb50859b2214ec6cf4da1a10a347a237c15508de3682362c2630d8a457c30b83fd0af9457e30c8a3b0c2e291451c846d1c29448e12282471b8144260338deb1bce448c0c79108a23303dc88c46c58d8a443a8aec2630c2e15f28adc10d21d91b1613186c49b530be407e81968d971e743654d4f9b52353c6a94d7f835235fa8acc09b04b6186c10581a11afd078e0d484e903c5455e3c686c2a2ab29142b48a409b5308541088da88cf71e3433d514d80d245328a9c067027d454603380d3223e0512376c7b10dd9453e2ea828d15ee17e26a7c20f1a9d453601d8076a29717142dc86c5055945266eb84e91c411a163cf8684a28f18646c78d9f09d2430c6cc50778b5a187c83b8788a28b19d432251438b9e19d4583480b897a16b44058762a283015c05c511da23a1b0a89fc069226144f61fc912ca2771a2c3ce8682a233025c02680b89817186c30b8c0d0ad2302a337c6270c4a013402781888cc71afc36386630cde19dc38b91188cd719ac89cc68f01a544de069868b0d1e198c33586770e26446688c807aa26b1e343895133853a3852898c1a903b944be18a842506b544b630c8617091144ae017820aa25301a430d81db220606846f1912784b6082a59cc099167144968618e22a247040c08490ed1b2137de8878df6a24301dc001813e9bef0a6c6fb46918d22) (ReplayFast.packedGroup 6 0x302a064c6190c36032404e813f0192027432280d3018603340a986190c2e186c6c78d93021a364412d82e904160bac01981f5077104360a98d8f0c3203248618d99073a034c06780c3019a01946db81d7228e44c41ba86628193186430d80c9013205a401791270c32186c064809902d20074017864502a618340868d692222442c36281cf1a9d043659c82632295032632280d3018603340a980650c2e186c6c78d930192026c333825b0416083417481a11c3103260a98d9f01a6185c6058d9104c60324363857d0af21d4c1fd84df0e2e362c6cc40d381a603cc0868dbd03df15dc6fb410d81a6027430c861b021a04fe0b480310772039436d410d81a6191430c90c302a601942e085b91b1e36646c9824706e2075c28a83ef09d24454421915881a703cc08686170c36097c15482e9230a01c430c80d301a204fc04c8d6522b605ac6de8df722220644073856b03de09146b583a3029225820f7c0c702a618346b78de31aae1c3c01d814903de0dd48c1456b9b0a09146c1413f82a63644122916e81a7043430b861b04be0ba403880650c3215ac04c8d6502d2456c081819101ce0f7409f80d301260254389413f85360194347878d0d3a19ac6ba813e8cd70a6c0a98ac08ad7043414d81531b2904362e285b9021a15ac59c8c0d22fa0bdc156456b81e2054c8b7410d821a090c36d861b0c2e090c17481531b1e091c8b28d92821b04340a9860d0cd615ac0eb466b8cd6043635f86db04b6043404980951bd104360a9860d0c8a1afc36d825b04c635a40eb806501a61a2c3ce8677021a14ec6bf8dd68db72ce48a546bf8c8a054c6c98d9f1b1e1afc1ee83eb145d1afe0a98d9f012a019406991590d1e1b6c6c8464582a617142dc86170c36095417482f70c8a0ab21f8c3fd07e115de1fb83f086e31864861815300ca185c1fb919d144a00c418c90ed1b2e364c6cc8d8f1b2200fc1b880f100f619dc3ce86bf0aed35a66fe8de30a76381a606d1112331043630c861b013205a40868b391ad6360c6e081492299302e0a990849303040c89243a382a6364459c8d830c32186c04c8169021a35ac0a4803b0c1a01941fb83fd07f61c4c6f5898107460dd4212807906aa300e85286768d870264361498182a6186430d8d990d86379a389c1530c32186c6cf8de90d8744ac0b4415381e6054a335c3dd22b907d60328da682a735a438981d70b1207d46de87131bee075c4c0866b012201946e2815301a6063489e8e0282a7019430d868f0f1a1b0c0a98de30136096c88e41538c32430c6fe8153222d0e8603283a08e2707d438983f105363832389cdbd0e1e4574048806507fa0fec6e98e23048e06348ac80d31b1a379a387cdfb07f645720facdbd02a618642e085b90c2e0d3c0fa8df703ae14542c48c0d1b8907d68ae8dbd0e1e37dc38783fd03ea0aa488d41f587ee0ff4387918501ca0dd46de815300ca186430d829b055236b438982451b6633240fa8c028e270dd4048806501a61a3c3c687130d3a362470a8c0b232936ce70184251b0936b61a78deb1bd2360c18a9109084a1a8c38c83548e1f0dd46de870f0cd6075c2c480651b8a38c427486628cd719ac0eb470f81ca0dd46de80650c2e186c1fe870f019a06346ec8e0305d20bac6d391a51bd5369e07280df0c36082c10381a1041a42fa387c3fd1b7a0244032870f1bb2380c12380d31b1a38da387cdbd0e1e07b46d39123049637126d3c70f01ca0fdc048806501a61a3c3c686c31b66302e048806501a61a3c3c687130c2e302a387c61b01ca185c1fb80df06ea36f404880651c56082c01781ad1c6e36b41238dd71b4e00f403d86770f3a1c3c6054dad81ca038c6de80651bfa36b418a803d00f619dc3ce870f06aa10940a38d849c6f039406f861b06ea185c17482eb1c56081c106806501a61a3c3c686c31c7638c606f91291b8938ae30b8de31b82091c8cf8d508d1b034c38e868c9c1b0fec7064d8986aa004c18a81451b1137be67b8ce708d633226f2c05d026135a61ee83e1225a35a26efc24b22051c763cf871c9b0f026c12880e6876b02741da4d698c320f8c1ef91049aa30194069868b0f3a19dc03d8005219d30362748cf30ad233c2605d19f1b15054e0798152945f45740eb41e381a6447c0a0415382a6186430b81e30911289630c86d9813a0ee20f1c15307f20ff40eb81e30db226062c48dfa8db3185c072861b02a60fe451281e382a60ff46de8df702a60ff46de81d703c609341fa83f907ba024403285c10b72185c30d8515234e14ec36c80d302aa302c2b68c108db31a3c3c687130db2362a0f1c15307fa36f46fb815307fa36f40eb83f507f20f742e085b90a2a38c40f1815518161b6627485891b89078e33581e3234d19ae124824f1b8911be1bd840a87e3185c130857c83c7024403280d30c32185c18a81e307e2039424443f181361a343cf86650122019430d820b003e00bc0d081ad1b4e00f400b8107026a35a20f1c09b00ca186430b861b09d21224072820b0342433a0a9c61902a6078c23790c31c460fc436c91331c6e19ac12683ef012201940d484e9219d0fc60a981e31c6e37ac07983f088df078c23786d981e2468a237c15303c638dc71583eb07e237ac29d846f0cd7464c6ec446f82a6078c71b83f11bd602440a786170c3619ac7018ae51afe))) (q (q (ReplayFast.packedGroup 6 0x5c6048808f02e1446e24f8542a22f0fdc2bd511588221112887c0690e2e44d40fb9139001a0772884c09507d61c6a883c09701f2039a882c01d039d440e22d8454a1ef0c5c1bf8360a1af016405d50d3876a1b6418c90908e231a1438850d186ae433e601807a8f3b019c212879d216a05127a4c5d903a53d067a484e91e81431e02680baa18b044c0b150bf8ac20f62853c0db01b215f2846c0ff00a64232850c0ef008a0f0c053509d82c6059c08d844ea12f01441c88084a11f125c31e4503807a01ea27ec4fd0a061732191cf8702923ed2151c29905460c8619183210b9942164bb81dca0ff0c741a2430386160c0c31e5077834636243505075870e021282fc38106c538de33b83e30e3538c603780e685ff0bfc31e4e2b80720dec1e180791c4746040524e1985d238361668e0c9c2b0bec12a91729c1b0a0c85e4e07861e0d52701d18f00620d826fec31d06910aae1fe8db2854b0aac15285cc9bf70fe41b44df784c642726f5c3f906cd37a61fc83609b67193c6d94de784fa0ad26f1c3c30149377e1a4855d2131376627a83689aeb13446ba4235846a08cc31e4dd78dda1e826e9c31706c1371630284329b83001c1aa4db7884a05126d9c2630afd36b60d781ce9b4f192c31e4da1862e0da26cbd0a903a9365603d89771a9d364e33d807a9b1b0fec18b83629b1319dc88681da9b0b014484a4d8383ee076a6c0c30f06ad08ee1fd80e6846f08ec31c82369aff15443af464984c619241744d75862e0e041a44d6f80ae03e41198d6b830a02e26b4c33b0aba41fc26a4d5b89a20d22406c6991019355e18b8348965b187c3d8c70305dd0c7618e831b0b991eb602b8235079e02f23d5c18d0e351ea6329908e8f4f19d4320413f811e04fa3d2c069219d078603481e08f3f183c8a2466380d6198a237c0f308dd1e761f4912e8f2b183c8a1478d811e460a3c4c5d721411e1e0478d5a8ef703246d047758c1e2cb203dc06500f501de032807680fb019403e407980ca01e203fc06500fd151630885448a8318442a045438c22150a29fc6110a7d14f6308853c8887184c221443f8c2610fa25fc5d1097d13062e884c083b701a40ed40a7811e029a054c08f015107e604981f882af02440ab4159812205621abc06b06ad028e04780a2874f02541d3435580d60d521adc06b06b50d66035835883bf01a40ef41dd80d207720a2c0670289050603381408287019c0a143a5812a0e921d4c0950751029604780a485231754148428f8baa0a3a149c5d50525108e2e984228843174c210441f8ba6107a146c5d5051907f604981fc8c83183c32042b58c2a0ad2222c6130889110630984408577185415d42b98c2a0ae215bc615056d17f62e785fc883b174c20e46438c1e190a323c60f0c8d07ee04981fa8987174426144bb8ba212ea25ec5d109791cf63ca873c8ecf1e543b3475f8f4a1e22368c7a50da119a63c686688d771e3435d46978f1a1a5a38dc79d224119863ce86608e0b1e7438d47038e0a1c0a37bc7050ded1bae38286ea8daf1c1436b46b78e0a1ada3aec75f0eb91d263af87488e7f1d7c39f47378ebe1cda392c75f0e491ad63af86b48ee71e1c3bd476f8f0e1dca3b4c7870ed116b63d885ac8eab1ec43ba47538f621dba37cc6f90ea91cb637c872c8e1b1be438644a58ea6129235ec7530d7919963cf86648e131e7c38446b98f3e1ae230fc7ad0c3d1e8e3d5861e8f131e8c30f47618f52187a336c7a70c3d16b63c485ac894b1d8425240178cda005a334c669002d199633280168cc3198400b4d4f80d2377a406c10900ce20326a3c5d522c1350e309917e9a7f183c8b14d3d8136435a69cc09b21a534d62eb90d09a5f016c86242278136089a1d8c09d0761030604b80c0817b025c05e44d78bb2135a1d9c09d07650ede04e83b683d701c40f5420b8136082a101c09b0405081604d8204840f026c103420981360822328c6170ca1181e2eb860688a3186422844538c32114a22ac61908a9113e30c844e86c701cc1b1408980da022205dc097017502e604b80b8817f025c05f44d58bb2135226ec5d909b913662ec84d889b7176426d408580da0212304c5d70c11182e2eb860a9a57026482f4165813205920b1c09902c5115e30c845686cb01cc1b2436780e60d9a1f8c09b07e1349e18f90a68107014c0414d258192351a68fc0c91a7d34760648d3c9a37032469c4d17819234d2606c0c91a55302e0648d26967303246924ac181923472517c0c91a351c8e0648d168e27032468f470f8192350a36dc6550c791b562ae863c8d8f39940b68e508d7f1e1c36a46a981e2453234ec561047101560c0805502711a3e248819886d301cc1b4468b8922121a335c46b1681191637c87228c1b1e743544577811e03b410a8043014515ae11f80fb04ed10f6018834a87e3186c8bb43b9819234ba1d1c1ab03a50dc602890c683eb026c83a41ef80da014404241d7887a41da0b4c09b0c4e188c30d9107040d0206026806d0101054e0289096828f005c8cb8686827f44ec053410d80de051c00e90f68117014c04540d384ae09da064cdbd01a607bc06440d3819246140868dbd2222442c06986c5221e353a069c0c91b7a37dc086809904be01c46b2861b0c2e0ba40c880e707fa0aa40698d85031e380a086c0c9055246140698d8107e2) (ReplayFast.packedGroup 6 0x1b40388e5b01c2035c12390891cb94a862fb85ad0f1d4a7e2488e66a53b129c26b529b8a6e14d425384da8a27127425d450f8a2616ec2874d5b804e00646ad526789a2499a8a9c69922a54a662b080b707b54a5e18a83a4a51b1e44371828c8f8701b404780950f86392c1e58ec8a1a34a547634ecf80e601b476383731d9d3de600a800521a121f643e928a9d0301cc037806d1d020dcc73c4d358bd234d2384c03f00f20cd438486789253103c87a487d8eae1f2a40cc07310320dd41bd8f78903301cc0368e6306da39823abd28d2462181416b82dd01c610bc243852f10fa20bc40c848d0eae418c69f89310a9624a243ec023003204d44708889024e3dda40cc81910fa22542e9860f0eb9206640c85d50c2a1d7294ac37506f6408a949c711014948c62f682af24613bae1ba83731dd54a461ba9030a51f157c31e528da1e64a2e06b819ea51301b4773469f83ba1a7c0a252878046006409a5285855e067a941c0d72503067c1688198a36346c43ab527f8afa144a93ec56d0c8149ee17692798e061eea93bc63d08c60d1293ac0e101ae09da939c45d0c7949c6093926524df48248b3526d8abe1372935c07300e249a62538510a4cf006401281d2a4cb049c8784d938722022233ec67d0e2a0dd41aa800700f1198e33181dc8e57102c6c9872aa4af013492b526387f60d8a930c0db033d497e1e5925d86320ec2224c44921c541f6166907c82b310ec0ac525b80ce063c3495259864e173292bc0f70109278e4f185fca4ab0e7422952538ec21dcc29e52518ee61d1a927c07103d600ac073524d8c360b2431e524b8bde1942924c5df0bed42de32e90b6a48f013c0435245865e490e24f84baa41b16742cf920ca483152423492410b4e167429e90f90c8115e61318578a48311a42a491b5247d48b6253922ca47f11a421f523d8ace128c29e523b85a6158405b823ca4730cdc19f8034887b007421e40c180b2030291bc5d50dc948d67ef8fed0a763fd2919c5eb2463196c3045085a10a01ea806d00d1e7a084480b4ddf813a025c016801b1bbe0f4a917c12521e148b629584d4a45708547945229813a026422e84529e230efc1de8f10a44f092c38d475d8eba1232912d0630c85488e39b841ca443025c014801b0132487e09a8188a43b118c1eb47fd8ab61ff2440c4591101486e14792198dd61e6c2fd52178a9a21b28fec097013608f411b855f23f91b9e3b486e6a42b04740c4519fa33e187a372c6e51a8d484e3c886e31a8d484640b81c3107d235624f84bc9103027404c847b08a51ff62a788d48feb049c14792090fa51f8e1cf843e8fa7104420f47c98f921fd43e981290fc51fd6092812311011f263e487f5024e1ff2907c39f0a85483620f920b851e48263758738a40f006c01581ce89db13b42e652058a9e07cc15d853f24071dcc37947858f0a1d82900c7610ed212ea8ffc7730a7d47f600d802b03a547ee894853ea3f315242a988d4a3ef18543af51f58a92155443651e18a4212f2252c61523c1005e2528016a3e709f485551f188d211028f7c03900f246043c346738ce6107a8f6c6710ec145168a2866ca3d7465420e51e98b9e17dc3c891e78eca1d7c2d084bca3cb09640d981eaa3c7016405e42198baa1b8c3af8219052543f6307854f0ae243f28f0c54f03e61e8437682b4837306e40dd85cca3bf1d0c3ac848ca3bb06ac0f5505f862e417a8edc10123b30c1413851d78586058a8eac5e30c85474e22f83c90c79474608080e6a04f0dec81351cf87f60d9a8c3c1ad04050d4e084818b00ce461c89c91510cca455c1a981dca39b0bbc37ec6fb0dfa1b8c3c9905ca35f15448d747af8f5e1e3a838c49f20e1472e2088440a0df41bc2fb44c1893e13028e4c05f1bf944261df83bd1df9433e1349082960f1644338879686b32c1c220424d87c20dd4867835883fb00e41df80a482ab10ec1d2400987d614ec12680ef077e029434186cb0e0a0e9c1d48009002a44240aa81fc8ebb1d743d151c78136096c07351c58232438a8e1c31700b20f3c05e855f06954706332867883c7019c0f151bf89a2074a8dec05f006946ee32a8650895b12b48dcc5f30b9946de1618208a36b1d243dc87470ee615a429e859b0c8109e611880fb017909ce13c80d904e546ce52d852114a946c68318640a35f127425e47538ea61d8a8d5c40f2355202e24e880aa1d711ac87551ad8eba1ee28d5cd3f083e1ccc3da41398cb618f2099c139003a04ca8d4c5690c85469e2f68606a34b15443d051a38ee645828cfc6b702e50d362ea876086870d0c010834ca3331b5c82c519780b20f2c18c8344a32b1cdc3d1519388d212328c1c54b223d45fe39887650976169c20e51618a9245828bec15f031145de2a787a10eaa15028b7c7610ee6150a8b2c5c709ae135402f831b0689458e3aa86ce8de31bc486d9166a293452420f51618ad215028aec45d22b7057c2285159895600d28a6c5850c81452e2348442a2931cdc3cc85faa28f024404a911508221d148a2c733083d450e2ee85faa27b0cec1ed513b84b60ba289bc4ab095200d2899c2cb0c7944c62f085fb13c7278c177512f8326039a896c269043944ae0948172a2531dcc3b051278c3e16642fd51258f4209f437682baa24709f415d5121835a081288fc0950126446a88ed16d0bf5)) (q (ReplayFast.packedGroup 6 0x3b9c12380f5031e109426743c987c201c40368ea701c200940c2817b05a60b347298e8d0406023c02080ef1d72092c0d48352828f04fc03687cb028e0f240a48eca8793051c0378fa4828f01b403a806f028e0dd473a4147827e1f2c03a836b01ae01b40a48e6d028e10947668491033e1d5c21a41478d2201b43e5813f029234b41dc807506d6035c1f081472516065c95a849709223b340c792a307761f0c40c816b00e201b474f80e100c600940c282d3059a392c10180ef014a23e4758414780e201b43e5813f02923a7c1b586a91d2e068c348802700320f240a3834487931f2c09f81950ffe048c44141478f9604fc0a483bb0f86041403a80d700da018c0cc816b08c61a841e783c91c963b2407780a5062a051a354c7cb027e05241b58d5b1d9d1a8603687cb027e052469683b925060bf431e469180da1f2c09f81491a5a0ee41b580d7008201240238e4b1d8a3a5c3488d6f0f5a18f424b82fd033d1a460138019079a0d12204c18f084a050203ac073081201d494a840900e601d4348837d20651a4609f806f00e601d47d084090292006401280f30d2219dc35091bf1fa91a4603a8409027e01bc0398fa1029204143548691092240c40c791528d5301cc817807580e6396403a901d00ea396c09f840900e603c47d881490d524a9c123926720ee3f6a354c073209901d61b58e5b027e102472c803b00e601bc35487cb029201d43de8f9e9c6f035c00c8197033202e405d8495079e42da3dec06f00e601c47cc806d1a2e499c7ca81a3048e4abc06b802700320be40cb816b03b61b0434287bd1e26346426683cf068d1ef610a80a28d53396474c81490f7a0be4945849106fa0524039807100c63fec80f9051048e03cc354818f1c6d3a66039806f06fa3eca72dc40900e639842048073258e396a732c26905e539861bd837d2085396e1bd90409cb30c1493a4d1981ae4a2c0cb8495092e231e0c2863c8d23101c41a440980e601b409f8ec708121a443e2c2f925151a46039806d1dba01bc73c84911dbe063c68c81050d221dee0ca82b08d2301c4039806d1d4601bc73c80d70d1e065c76f8305031e3b0412380f507c6133e3e29150881301b40398edd00da01cc204813f00de39e47638d331a2e0dac01380190d2204f424a849709223b7c68c88c70c7a1dec2b0855f068e14dc267477b87c601c4039806d1d46038406b8e5b0ef6091c72c477b9cc201c4039806d1d46038403180252272455c6a7877a9cc30384039806d004a024c3bd4e5b81c2035c039806d01ea39668ec8ec09a3301b403984911dbe0f8c24b849500e23a8c6998d1706d6038406b8063004e00640128605099e4ab41a2863d07760c040cb816b030a0b341698e4f0406023c02080ef014a3ad447cd2270d051a460368073081201bc73c84911dbe063c1f18690918f0c0415846918f7a01b4039813f00de39e408280711d463b1c070806321163b0412380f50d212066956863c881301b40398ec700da01cc1b580d71dba4a1421a413f9cb21024039806d1a32102472c813f099f01cc03684751da60de4770447586e6078e1b68ed8827f4b0423a8e5908124b0494f80e100e601bc0368063004a396c0f184cf1da639e4731818f00aa0f8c727804501de0f0c8458ec1048e04fc10682110ef7081475a44cf903223e41b5806f00da1dec1b68e611cee063c2128e65256e0dcc02a88c71db239340778eb300863a6426785369cdb01cc0368d199d8e2b061b68ec49033008c00c8461025e20623bdc46501c601bc0368027004618645608a2521da10943bd88f291f301b40118019026a3462463c06d004600642eb86050cb239ac76c870f11b604c4197832d08c223e436a88c69cb73964038806d250e396a72cc37b1cb1399695b908e9cbb08540534e5986ea1024960836b06fa01cc8118dc520851be625384d48aff1be4351440986d6009c00c83450046006409a840888eb0dac84f4307a4ea0bfe18382fe88134a7c96483ed03c64b041b5806f00da0dd41b98e571cd6109495584090916427a204c06d0afe134472c840908e915fe04780951c7a0f2c732447580da01c472d81a31cba01bc72b818f00c644e434a91570df211d40ee863f01c6038403684df0ada15fc73652aba5920dd40f1837300da39ac960860525554b260f192c1250e01cc0368e6306fa3e14963c605258b0dac21952c38dd60a4a57bce5f06ea3dca0f1c1e3003201b40118375026a397a0f1c073250e3dca03bc5f715ee0a3a001c0f1048e1c6c0f18677000601da960d28700e64b041ba8f80a58301b473352bf83521e92373c55903860a4c37384c2a57b068c0ed513f849644fa95dd18100ed3ec6039806f1f614ae63d79168a56f008c00c8183025d4ad6013801908be0d12959c5e90c0d4ac6070806d004a083410192b11c86083c72352b18422085474952af804e00642ec83489d670f840368063255e3acc049824b0e361a0c29b80e301ae01b401380190aba157c26780bd07663a647268ed504260efc05352af81c20094102855f0a6d4a7e943929ea43348648b352ad804e00641a4855d06894aae1b58536a553167c14752a780e601c47fc504d86fa413294fc407106a4a7c0398f8109223e0a952c36b2547009c00c8344a53f0dd40368e6906d64a7c43e84351ccd4a7e036929e9cbb) (ReplayFast.packedGroup 6 0x45ba933c031004204d291ec33b1b31009e013923ca497175c32c863ca48b178466d511b8a96446a920c7550f0148f607186d8a44f0c9c36c52178caa492a904c6110946177c95041b7836e379a8f9c6150baa47ca8ecc7370ed546d61fb825d236922c645885950b2e150c928844491631e847898741116146fe0dd81ad09ad46d610580330db1447e5d4911f176146be19d922ca33f17ec8cec7910dc61cc47595185a51a17f23decd1319ea183c3de511fa23e2ed28bbc7930bf945be2908e6ca2db1e442fe515b8ebe19b43c890db255217da8a9c46d19a1452624e85190aa2480237cc5290df144a68ca84208f7b41e43de51258bc649f288fce45175543862b68cb8992711a42358c92929f04a4093894e8f7b104491f4427883a0db4213477f8efe1ef2863c411222a438420e49438252049c4a1502f881e40ba813d0271d95430e01081d2a1830094070820aa13f09bc12041398bae04e2847c5671979422e3d785fa8a8b128c2b88544a0ef06b426d5051880e317a827c42b093140be094902ea09b0cec26d50318ad21dd2817c5e12291408e5f48d3f177d407e8b085691ff71dcc3db86429f670d040e684da9db3183c76c4fb1a1b60a3a7cfc5cf0ba62eca7ccc56d23a93e561a083da9293049c09489489e2718448b74eeb8c1e1d7c3c8916890eb018c43a4ee78b321d7a76cd1610a9244a2767c25104ed3b16094842324120a4a45cc06311713b062e88e9884b306cc12c820a9d7b0364105802f02c53ae62b3904e9d3318442a58e989d67107c755c5ab051d3a8e30a91249d33127c8b74e8d8ba604a48cf4e818c1e39f62ee911c9ceb15446834e6da2da17f272ec56d0d2311ac34849238a9215444914e5b8bc244725bcc6150c222de272cc60f0c222fa2395c0f30e5519f6079867c849b03cc126479d831e1e7262ec54b18b939560218e5c9c8b15a49204ddf88be377a0acc18d02b139062a592449c5715248da4de381de378a6d1c25523a1367e0778e2a8f1b00e43c6486f88ba21ba267c3df099d366623192988983152c26041138226463a6c8c5492479363e28c91ae8f0f03ac3c346d38122186404a8d9f218636640498d91230a363c8ce8da30b8216e4369422784b6089a71bc6532565364e2ad9216904f209c6b580bc9adf0ed41d98033064a456c1044d6b803e0084489c20501ca0eca467c6370c5619442de82c308a122d627486629163169c222486f82be114a433c6390c6e21960af84510b9642f2431c0910126448a413c0d901b6081401983b28da713a428a88428a830fe487b421d843a205215dc5d50c2a1d8210ec8490a8e0aec10e85d50c56025404986d3223e15048b0923d0a86159442185a7104e492c431846520f62424202847b1225218e315924b08ca157c83d8863080a11ec432485d8a52182414d850c904f21bc2af892a8da7151c30885d52251087630885d5012a024c8bb808f012641b42c4821c857717542a38095011e024c15d855f0aba234c42e8611225245842a185a90da6203e836821c8da709a445884a51ad50aee36985d50a8e023c04988cf0ac2219c4928611101e087413488b5225218440488095012645842a1892b0b521e8437682bb05b6229a407c61120d91b4e369880f0ac2209a369c5470126023c0e1821f0da6436c36b85d5051a169430f4d6b91360b6c46c4d5b805e00740e94d3b81f235aa69cc0f10cc534b62e582ac9a330fdc12e857a8cc73de43314c5d8662130262dc5490aa615446424b1f8aaa2cea512c5e70bc2179468846a98a461aa247cc7450e921d9c3dc84bd0b36439240cc3751cc11f163e28c5d0ace317a3e2c56d0ad2316a3e1c5f3094e142a3bfc77f21811f0685e822321911ef6774877f86ea41323abc12923551aee54986a98a4e2b62224c11b08911a9e07b90c68d43173418e84af00691a462ee8b1f0c81133e18883bd074911d627a926286a706cc69c430781fa364a0a3c199216e065a03ac089010e036c010836080c701d4031814706ea01bc0368e7c82971a1c35d81c8828f018c183814700ea3a0430283730f96213441785e10bee1e64353814a860f0dd403a406380ea0dd40318307028e01d41a992c4886f05e405d435380da181423a42ff8822107209fc64120ca17ea031c1470f8a018c03a837306ea0dac9578307028e04fc03692b50efe125c95282ff1caa38dc1e781951a310bfe957860524ce0bfc266853685ff18143bf83e101ae01c4036863d05fe0c040cb8d1905a60b340bd8e451c8639249588e41008e068c07a82470f820d4a1e3c6c103b5018e03a8307027e018c0a342ff85fe0ac2031c04106d637141b592af06ea4ab401380e3013e133c5128019068a0f1c21b83bb01de023c1b983e101c2035c038806d00c6009475584970922474c7758301031e065c0b582d3059a02941018683244e3af221bc36b086e180c941863c899f0dac956802700320d1406b84cf2132118c0cc44cf804e00641a292ad07ad089e15e8226879310642e64307860e04fc0a487ca860f01b403a830706da3b5a183c06d1a7634740a3836b01ae009c00c83070332067c941830924ee0dac956430786d6051c0368d3b1a3a4ad4183830906022062183c36b256a01d409f80d7032e0f24956807500da0f8469d80711d4e347409f8105028e18f418384931d86)))) (q (q (q (ReplayFast.packedGroup 6 0xe7c834814f217a07b4789859b0b520b3497b801f0baa19b43c985f72156145c08e939326fd4e763928c80a7334e64681539ba2a611029cccc7d0e4932c61718cb0a5db11943284cb1a73232c42ad86130baa4e6c1cf92ed0baa48fa9cdc5d519821774234879ea73332c42ea939905c631aa9ccc6130ab61e848318c670bba11a499a4cb18ab6184c2ea8c610f42418c3aa939905c632c29ccd32b19594c4e232843e964b06fc989455b964a156c2a68b3a964b319c2a78b24a72f4d54166841127224b5c20f814f065204749cad37521924bdc26d801f272718dc9c6535595da4d5457d5391a3e244545d2839f17d14e3e5ca8ba9223f2ec41cf911ea71b062407c80bca71710348f55389a3e24454648839f1a254e1e2089068a0ef41dc1029385803e00cc1a253838c26184467353818b3a47aa9bfd3752192135a8dcc5d9094e46e290ac61124294df689386eb051a16942cf911ca6f72cbc39251f1882247c263ecc7d0a9a153c5944c7d98fa156c5ae5353895612a49a95379a6621d7a0d7c2cd26ea157426a84d7067206bc9a94b8b880e2e2a58fc549163d417620e87390e6e1bac3cc905ca6ef184c3088ca69f2b135426e84ab039d02ce231855d01663e52982d30519814dd62e484ab25ed4d2e09a934aa55b1574956886ea6e7025c04e83d6a6e3103c8f546a1a6de4d4c01184190d414dbe017841926794db601281bd0402039a350c5d9267a1a84857807100e603842be8514a6d7026401592f6a6d30b8c990936785ae197a013c02707a14d96445888926a50ed61da936387ea0fdc96153618946159c29f4bc98c2618445e4535f880e2e329aec46717814d6e1fa8486a6b34d645e6846717854d662358469176d4d2e166934aa6af149c5244e6d8b9e39b29aac55b17414d4e1668289006a4d460ad92f685130a241458034a69f026404b8188a1571754855534d8c22433a9a5c18901f2067a9a4c6130c2233d2893c79b224d4d1e2d2859f25554d165ae8e65187909461288204a6872cbc5ae8ce7187a09a43099082a6830c641d9533f873e48fa99ec5d90c360a2425585cca6770e7c722530d8a924c3299cc46b266f179499ac5690c814cce2b891d4a66315242aa8b52a61f1524987532fa65e15342a78b30a65f2dac2ad8c8c965f1524597532d88d630a293dd27b0c854cae1cf9318a593135496484dca653183c993c39f0ec21e843b9906326314c96288850d26470fec1b051af8aba46ba990c5d90aba41f298fc5170b2148fe30887a10e8211a491f931d8b3a1e7a94fc413253d4c6e2b485e50c854c662b4853d0b36190a90ac60f0c2633da413c45d0312209c1d6910685231754336876121b61afc148821f013e48528c2c1c3230a47a296bc61325ad4c5e37d82f2a62b4bf40ba53138a2e1362988c45d10ca244c2ae92aca61f15545b5530d8aaa2db2982cca7260a32e2350c61b006a0a24350530b88d61232984c21505254c1e18c83b6965f154c2aa8b2ea60b11a489252c38ca64b0a5b1c5550aa22d8a90dc5e125553ec67d885990b4a486a981c7492603155c3d152ff96da156468452fd8baa1acc35b90db0c3e1694147528d88d24a3297dc5f3095e173297cc1c314854bce2e385bd25e54bde85e825b04093ec62e78fb0a5eb173c88e52f383ce14522fcc5cf0bf13ec6955866d0b3e3ec28c2c59f23091c0635a87009ad715c46b590f923a94bc62eb861b050617b42e65077a0ee0812977d05b19394bb63d1874920b6327a837c54b20de490a975c4131939488e92192230ed54ba60e18a30a5cf0cc486352e58ba61d7a971d0ad24854b86093841ea0ef12ac83b52d58dd64b5296fc33123d541f630d907ca5bb153c3d152db829e07b485e52d98ae2178c32052d7882247aa8bfc33122fd4b562cf828ca5a7049c8cf4d6f83864a924c2c0f90171233e092898490cf18dc4338d6f07ee233a968c1ed22354b3e2358640a59b16a429e515989ba135c1a09158884f1cfc39b85e5084d4b2e235879e884f103c2358426a55b0b3422d92ad075a057c43284510b8e172c86484db04b60d0410280ad004a471a964c5c921914b1e0df84d6a58b10bc30351eb8ba647aa905c5d324161e8a95acbd5178234fc5f54945824e251290fc61b059a057c95a40ad815a487a905c73724c9390690592648a4b14947204bd197ae15c45e852c38bd21942960c6510aca14f2392c5dd0c1e4aaa1e2c3310a9a174c3d1866d1d321c943b383c504263172432c45d059a219292cc32524b14ade961861e9657152c5954d6b894615c429e4aed8a9e15345764913922635ac41382cd02be487a95ac4510b6a18f2642cc850ab2155c5974c8596c6156c6424b2b8a9e15345954913805e00c448952b38252467a924c51b2491467e906919ea5630cc409487a30dd20a3c39b85ab08414abe2a6854b190d4ab620b816108a11ba637486eb0e6e187c2d184209d573aac21052ab8baa4472256c61b050612b2954c31f07e60eca1c9c39300a60e62953c5e50f3d4a96308849f0a964a8e85684bca4a7184424f854b24a544ce30d9132a5430c1484a83b8a53f11b421f52998bca11b43cf528d88d6331a941c2cf027124c62e785d117b922fe03188be91f723ec2358930a4fb4a6c26e527784a2082a93ac02f0062082c07286d8a247053c891516f8aa2) (ReplayFast.packedGroup 6 0x33c461a8c5516a6147c60f4a3ba6b61152300c75b14761804294852f0a2e04ec30885d5165e1d7c3c18405080e305460f8b1a958b2cdc59f4a3b8c021d6c51d92ad0a920b340af846526ea4c842ff855d0c2214a42bc852f05064bc485e90c9081a07b426d8deb06522b148f58c9f197a3ae46284ac58c2247ac2b486470f661ddc29f84a315652a1e43e846b11e528ee3ad86010a5214bc28b813b059a30ec2a486110baa2d6c3d18749150e29148f88a3a950f18442ea875f0f062b145438c1f84d2164420387c4958b18443d1874921fa47c45624b5b8baa28dc59bc6110ebe1e0c59b8cbd184e159c5634b378c221d7c3c190fd0ad23084563c2690b2118063008ac7059a057c9ba875b0a5e0a0c978907725ee105c266801f026a4e52563c75b0a5e180459785290276175490a875f0f664c14563814f059a4dd460f875a8c031d6c1398529059a157499085ff0c022cdc5ad815f18c230f42aa8a4098c3183c6218b6d04d2380261ed37505064bc4864840d09b60ca48f54b5b82761d6c29493210c022cdc29782cd16b630ee0a79375183f0b3414192f725e22d76017803308312d6e2ea8ac7261a4cc48f884690e921ee42aa912516d12b1e90a87a30e9241448f88ac6966f15e41398c231676330465c82690ada406209dc2e302752ca619f84d894fb049c72049058b961cf620b92f7003e4d2a09dc2d70baa04ec63e9127027631f448285d50eb6183c39e875f0f6624649888cf292330b34470c2830bda4bdc019936e8853183c63e875b0a2e14a43af87a10f061ecc3aa842919e6119496c8ace885315a42c8842916524cac5a6473d8c1e04ec63e82cd120a4dd42ea875b0ebe1ecc39e8cf308ca449467e85eb05064bdc99786468e7b17549a1413b920a17543ad873d0c2215243af87830276310448f8b61035e09a428b85290b22159c67f413b8eb61754482873d059a15742a4932111c24ab4232813a91c30b342ae890511c20a0c9bf48e181661d6c48285d50e7a184416684630aba15243af878311c219b4399861f0dae1ecc99093750a5236b42b484db19620ca42088421023a06248ea83cb18764d745ad48e18a92238459b8c1f035e15a4134931e8e7b2d7448c8d03187a09a40d7860f0aaa145c294875f19fa1e0c2b68590835f118c2ae82cd25920d049b981ae885309a453e413ba6ea0a0c2f692f1217a4dfc20681ed06a614a430082ad0ad204ec32387b30f6a1ddc39e853f0b36128c2148cce920b0b5c0af9383029e17544828c7d0f461d249638c6126f64e24662920b13454e4637c833708314e262089069088211b4636537b99024e1c6754c6199423184834841319294b1e2ea938318fa1e8c3a48cad19ce340c208939a920b057c9c185d50eb62abc9bd85490ebe187c3d187830dae1d2448292c6a6bb09a49ae52c782be02cc231855d029e0264620891f16c233ac1349353222a0e749ae85670a7633fc82c8529258d24160af937b270617542a487a30e9219b4399814f0ad224142089115073a4e2248bc56908c643f4134935d094e245c9a9538988c615741e883290842049c4b1537b82be4e0c2ea8b5d187a4da6134855521054d762aa855d0b22145c1eb84d7013e06fc110532f8aca15b467e852903ce1432658cb4d186609a465849058132057c059890526a62d346198269264232c40af855d02b64bc426a8339083132c629485ff04e615e4810475ba6d21d6c6588ba3080a2f52658c2e319621ef49b4875b1f3e33cc2328b2f1cb21d72682c0db090d32c69b4875b17a618447cf8b2f19611d6e16b85d50eb6341417193690f7a4cbc679534d8c1e1844689532f88ca4cbc2028c8d192218442b493478ebe1ecc3234d058eb64da499785d51a0218443af87b305c61ef46808cf31a0a4c4623285690c8d4bbe1fa83b2a0ef42f412d90768eb70b8c3ad4b25865a43323adc2cd0f7a057c9ba845d26d233cc2328b25165e1d6c59785d50f2a2cfc660934d184d2c962ea8c7d164a449e6208d03269a2d82592cc7d0f291d6e2ea9347233e449c08e86eb271a062402c875b164933ce0af845d2622114a3ded3690f7a3e7c9aa8cf325de2f2a3b7c7970ede13aa977cbc91cb62eda960ce81179933ce3de8cf317664da45d18bd51f3e10445f3935d20f533ce1718cf29e2711949604cf3a6d21ef47cf8cf326aa3c4c14193690f7a3e7c9aa92ef17921e8c39b8749272d4d260a7907927214bbe5ca933f17693c4e7408be899e74d545e48cb19cb62ee263acbd317364d545e493269593049c3e947bda6d231d456482e3196217549a4932f0f461cdc208841f023a4b5c19487a10eaa418c3a487bd19e64e240a78283272933ce63f932b1a091ef696b8d01191a0ef43de4cb1a692175499787a30e9232bc65f8c69073e4bba63ad36919622ab41718b2f0baa4854679859d22392c9e59390fd18e933ce59785d5242a19b43c990db23d60ca49bd8f130b3e177c67984a716493c4e90a92aa99634da46588f1305c64e4a592c5fd164a0a329cec4a709b14e4e9c98b2f27330a0c20886130baa1e8c96b87370e920ca420f811d272a053c8f88d4320d2338a9c9cb2f0506104430985d50f464b5c39b87490652107c08e9395029e4e4a9cac2cd27294e4e8f88d4318e53c4e17182830c26175463e87a30e924e6420882cd273a)) (q (ReplayFast.packedGroup 6 0x33ac66a8c8108261e841cf8741179113065c182e3184e1302368c2cd005e4d42260c2cd08c60a0c2a585d109821b4461592991686152c3088c2d8ba2433a615c5d10c22152c3d0874116c2335461684131793111496d8e988da32f145a68ceb1852070c1348569044113066208c33253230aa110c49f0a961ecc3b286d10eee13041108bc90a7930b62a5861117ae070c5e84c29998a4c6c6754c2785ae2412610c1c314892e0e16b8b82983f2e8487c864697cb1d7c3d98d3e878b0e7c1e24be188d242f40a78be09707009c5b18b8297b7174c234934697a30e7413485d10c3e1b5c110809f0ec21da42608bcd86520f4a5c1cb83004e24141719215179a053c5e88be5004e4a34171921517b6335c5dd85690baa4d1a5edc5e51a861d243dc87a30c8217542b48bda97cb009c94682e3242a33b46638bc70ad217942ea87a697a3336c6778d430e921e8c2ea8bde9793027c194839d07a52e0e5e6814f120a2e0c5e4866b17ca2f445a385690c8e1ecc3a191f116652f963358b4116a62f4e2f28569236212325e4cb830ba22f340a782e3120a48545e98bc897c34c742204bc9979217443af87a10f661d045f08bd1088230b42ce933497c330a499b8c3497a3350c3a487b91a7d2e0e5e685d1029e0b8c482921517a22e0c5e9d215219d2f465a58b571a86119c8ef4b8398722e0c6184bcd920a0b342eb8bcc8cd711a4335429183860a425e6c2830bda21724cec46908d626725e4c46926592ede2b48bab9ff62e8624f853e91ab15a429f421f8386087c3b6c76d11a9241617189051735244e22e815f1226114a5cdc45d02be28ec8ae4b638a922d8a5ccccb7192e2e562f292ca971b1844971476d8dae1db2407c269101d2e2e309861119d92e163b0849f23fd2e0e83c8d4296ff1d242fd4b7d88fe0eb42294b5b87ea120259bc3f724b21b62595d11524a214f211dc07304752bd619792d695db03f40444aeb873e0cc417f90c70e6a053c3b992d1217924661989370922f2cac642485d8c364bdc85e802f10b92226190836890bb00cc20c81b88eb7174495244c3a3b2130a305c6110ba642b462e4601803e00bc59b4027804e0b8c3008cf30eb6117432d815f090e0fd422a82f90b7a182430587bd8a5e10ba37fc52f1c6d17ee30892dc827717ec8328642804f009c09d93210ca61ef2350c6710dfd04ee013813b165e2f243508bab0ba60b6c57a90cf17051e16253885c8d43101452545ff8aca1194961440187fa12020d7c5cf1d01009e09d81af17a6009c09d8401035e04ec2028ba0835f04ec0d78bc5004e04ec20081af027610145cc41af804e04ec0d785ff01661ef42ae833b0a5e135425584a926c917fe0d7813b17562f5c2e98c74835f009c09d81af08030cec059855d0f7a0b3429792c909aa02649a9935910f906be3de813b271e174c576921526922462013c7bd05ae009c2948517242a04ec0d793210bfe10045e98b8317562bd42a48bd10ba610a6134878488032e2c13984010af22fa457f8b8917ca09a42b39020880309cc2bc840115f62e145f082690ada4082200d215080e174c5758b7d0a9e47b460f41af804e14a428b813b035e2f4c5d58bd70ba610a20d7cb2f26be10045bf8b951742174c3504027a42a04ec9188b5b08c602cc2ae9373004e2f5c5e98b8317562bd44448bc50a92174c0d787a10ebe187c0a787410f061b5c88a839d122d009e09d8b8b16b615742319373004e0ca409d935f082210743978741171a11a48f8887d029e06ba5c6d30d25ad2d6e5ad813b171a2e6a5c8c74108812e365ad813b172a2d6c09d8b990ba6485409d93550f421e8c3a0873705064e5a5adc13b077648549aa8b5b17ae2f4c5d58bc50ba64c9a5adc3bb26aa48545c68401a23e0eec9aa840116b62e425c6cbcd17522e342e987a3084e2eda5adc39f0ba648fc2008b92966f04d49c64b278c26184463b4a8788d6449209dc2d7027524160af845d059a241209dc2e3027523ee9c6873d80b20622350c6110ebe1e0c2028a3504d216442038567188d04ee09d860182be0b343ad845d26ea0a0c39e92f082771804350813a91c30cb48f5413b91f604ec2ea875b150e2382562d23909a9238690a8b2f0f461d243af87b3059a23840a78ac5164e101463d4b27880a2c9a562cb37247e11a48f8839f25b23192543c0b30aba23ec300813b0eb61524543833b1f292a1e166828326d6009c19480b30aba48542ea8a87158a32ac4889353184d2b1696b8ac4804f02cc231855d004e4d4c26a4ac5997a314428f8ac4950f0b342ae828326fe053c9b580b3242a17545ad8c21184e2a1c9a94c2789aa4bc4194938a98432cd487e8ca496b70b34141936b08d21e8c43e874926a6110420692f0966f350c6399387193d23ee300813b0eb623ec350c75b0bd6129c16685d90c360a0c97886a111c2056c59b93910c56182420c829b0642144259bc4a725e217ac8b2862b25891a86166828326d6129c2ae80b309aa0ce435048fba42a175416688fb165e23843af87a3029e1ecc3a49305166e323c9cc8cf6966f47c42028c7691f70b34141936b0aba02cc59b833b09aa4d4c47d887c966f0b34141855d26fe053c059936b166e2c7c986933108d247c443e874526a61ccc26a832905fd2cde90a875f0f461e0c3d98749260a2cdc8f89050966f) (ReplayFast.packedGroup 6 0x118416692f70312007c09a422185c6088448b8525269a0b3422086010eba13049a685d10e522bac3ca472999224a646384601859a057c97b802708c21802220c5d1193a330c22092991951110665f8cc3193a1794166815f217a07b45db422185c611041108195004d19065c887a084432dac2e8822119c2344c94c802519e90886394934d16d6009c23082cd156e009411084c10ad21db42f286408edb2d243b68c2e8443009c2308c3716aa332c13485e50ad22f2c0e182210c851db661391eb096e30aa394cb6f188a4d345b58c2c8bf71c7439445db8bd62412012c2e10049110616b882716c6176c2f682cd0ba2009c23085fb0872175c42e814f0eda11042e88af52532314a220c02708c21db420886590856413c30384650a2e11045e488f9168e070c5df476d8822184c32c85d10f424b5c3a0832f0882219c62f45fb99364a6466045db96c6209c2f685db0822244c24f86130872175c0138461059a21740a7876d0bf615a45958359182e2c745e88c2b096e4b5a2fdc411122617ec591476d8cb21184215904f0c0e12240bc851707ea2f3491145fb8822244c32c85d10bf6413c232876c92270cbc29192228bf7104430985d1183217ec3a4844517a2070c5c949058cb210ac36bc52d0c0d176e30982cd120a176c2f589130ad2190459982911931190623683590c82053c3d986d72179244e59f8291197924163098439004e19642eb82cd10ba053c55c856906b22ccc61585170a46181c2158c4c86b31794236841306b21902413c2d7004e11845b186590ba2209c1708025242a29ec4828cc919ee1794207879f23d61194197904f18a924162e88c2d16ae2d042b485e521f5219e232904e904f17441708025242a2cd48678c1c804b0b349b5802702be4bdc0c9802501ce0eb423c886e8f2b32fc96f8c8c8edb2dfc220475d9996246463c4525859a009c230861b0ac6492a260c41125d50a4628c8567185506ee0138655059a4dac230815f08f64bdc437921f05ca0094433819316fa039a056d25120d1009e1488027015a33e43088b590a9e13042928cfa815b009c2608291015a341c1718d090bba335c235908a815b0a0c17180ad0c220a4401381bb0eba153c5b385dd0cd6422a3aec75d25561c9492241bb804e0a4417181bb0a9e2d9c8758b4483770b340af92f7004a0b841718b9b081a42f40138291015a173c30887a317321cdc20f811d104e06ea3aec5cf1cfa2f7a305c5cf1cb50a46141829115a20a4430580ad05c6152c3ae854b0e491d762e88c3116c1182e1488a52878b11b45a14291878a182c14880ad004e184c3ae8b4716c6486a3aec5d10ab230c236bc1ed0eee2e82305c291015a17441e28afb0ab2184c73e82e317d112d62ee908a878b152c05685d11d020f12148c2d7015a0f142ee860f0c160a4425a8b530a964aaa25ac55912090a4605682cd02be42f40f682910e4a152c5a38b1708d6473425a92b88523070c2ac845d02be183c2e882cd052219b42d4876723c1182e1e2863f015a17443058af30ab24b02305c0ad0c1643ac578460b859a057c85e81ed08ba156431f860f0ba21d7c3b087950f661dcc232902324aa446a2b8c54b20e10f1605685cf05c60f1490a916e878b02b42e782e3004e0f145b692ff18622fa21e2c0ad059a057c85e81ed0b9e18442a58e99073a06ee43784650eb902b605684c1004e0b8c9a68d0b19f632d42e98d0716ca153c5f28cd8815b0a0c16b84c103762d7c5ea81c31a020b8c5b5876d0ba24d341668c3f015a33a41e2861f0f42118c36b8741186a07b448990bc815b13040dd8b5f17aa070c6808b6b0eda02b43058c7e83770b5c2608b6b0ba20b8c9a68beb0506130457185d109820b8c9a68b6b0eda1e843a0875f0f6615c41668ae7266630a460f8c791746322c5ed91f117c235bc2f98565029e0d4c28b850d03764bda60fc4c10eda2dac171857115ce17449a687a10ebe1ecc3a08c1f029e47c469f8cca986b070c82c4c1f89820b8c2b88ae716d64d3460f4c298ba24cfc30581c31795307e2e882cd217a07b43af87b31a7e118c66584690f3e167c14892b49227053c5e891148ae313041718b6b0ba24d34489857117d72dbc3af87b31a7e2d22489c2e30b962e6a2b8c4c115c6057c16690bd25ee007c0f684c116d61744171934d0eda19b4399845d17d602b4489938d08ca04748d58c7106621e7c2ce8420815b1304171934d16d60b349b586d102be42f40f692f7003e00945f581bb06a6432422e85d1015a4db41d6910310de11946fb83f9183e4bcc2b892a719b92fae2e88beb188a070c8cc861e96d715642a58b6a8edb13046148caf05c6330c2e8934d17ca3272292c5cf1cb633320e2cec10ab2127c2e887a10eaa14fc1f5866d0ece1494290876d101e2e340e280ef1bc60cc4619d17108151db6290876d20b130c60e1937c985715642e8875f0f424a943c187550b22083c5d04c298ab2152c59d4b838ba245ba1e2cd0119d22d7c1e28c7e920b174488e44c19706009c2608acc8f0348943c044c185ae2e0c260890505c6340c6738cd10bca11b487287bb0e064d121e2c6110789309e2a586110ba22f4492944c185ae13025e4c5e5082611b41ac90e48983309c5c182cd05c613041418bc90a9618442e887a120c630a494c932918d92f262a586110ba2))) (q (q (ReplayFast.packedGroup 6 0x152c5c64cc780a6355a662c5d91aad32ee502812713c9268665a8519197526764ce89a1134d32f619284470db12cd61568b35231d32e60ff82c6996f184c3364cb18abe135a1eac65307a9307e1fe8c1e995f17640fd83cf0abe478a004cffd1fce00247914ca980ca32a2655c27f051d32a6033806b1cf1329631b863b047903de02680f68943433420790de86570ff48d04007842a005400386c10d0a1ae45e681c90aa2128419592009943157426e48b587de22d23dbc0eb00f519d612e820a8b2b18442a487b70ee614f498c85950ce91ede3db87610b26190a64ac5211719324e6498ff709c23ffa649c4e509c6412a640cc8115b2146456f4c8595b24be452d4c818a42147456a414b808608540a58bcc854307ac15081b498fb00e405142038372080a63dc43b1d9931e676f843b1db531de21c8c7298eb0dd47c24c7387ea4972636cf8d084a3e12632c1b904111b7636e826a8e2735943894c61862a0f9c1ab4c5f807201e262ec09301223c6262ac4cb12711c360498245041e38ea344c70d0d11314e2af84d4989b129c29484d69887013c09a431f87e60c7c1b44c41a21e0d5c007c00f002a1e925c2c31925dd2a9622c847b08a124e602f81d49223079c0e749018aa217448f4859b0b324a8a479c5c708a2115419392ee91db0fd41d848c780be2d9a44fc7b322991c8632c842b0c0d1b3637d82ee8d9717445c243eb848e34e21d4c5490aa62a92124c557191907ee0c388c683f3158413940098a7609241f583bf001208440038005074e07e4366872080130efc108853b049203d41f58009014e1a0c365870503f605441d4489580ca388243ec09b012e08dc40846ab82ae1aac03c485387ce0c541aa483585fa0bd431e482f831e36da3ffc0f100f51fb62f09218883f107c06b82dd033d12d63858334883f107c25a85f5086112d64178835096a223c44a846b10f912d6488883510fa11ac429441f81c6121c41a9287083e01bc0368c19188640da20fc8350fda227c8a1878f20c634fc44f87ed22861e4439885dd01c6121c06b8883096a23cc46d87e5024e066490c841f02d610343ff489f8fda4a1c0718487113e23f406b9284913f20d4037846b10fa4a247dc8f8902921fa23f6c8951202035c3f6819f055e23b449c464d8b7a19348ae47ff8ffe457444f48eda0c21e44398926511d9244641a8c4101c6121c473802300321fa409a8431024e3e22479c835122211ac23488f298871fb423587e4988324e423588fc987b01c403785c90b760ab22d6c61504fa16b261dd1c100f519ce33985f69873117c827467d87c219f2489c0b7122508862a582209743152c5d04c378ac23eca616c54b24852f360768e54977f194c61648f988ba23e2498c55f17991e163078bbe8c3b175449843d58bd61e121e9c3d50c6e0f4a10cc37b007e01e210bcc370c3a085c10c9316986f1d7c33686fb21b64c241794c358ba2479a618c5470cd930be02e90cb026130b62f482630ca130ae8658af49853013c0424c278252459a58acb15184743748b348678a3a219a60fc25723a130762a48553191930667ba8ecb02923e9260bc241047e09b41054c0b8156427a5f5c053010d2fa604b809d07b12f9e04c809d08a92f966718d0308ce33da5f0c0990136037470c40f781ee02f25edc4dd09ae12a41a246ab8d5619e2282c5050b992f56208842097a317cc2884bcd8956072c26b4a258222062242ed1bf04151c8e512885c843707cc10d46c5981a1b143914bcb949a29241968a4a977f18543088c10976f07b46f34bb18132026c85e4b9ba00648ac7e44b67813a2d9a5cccb99200e3ccc1098fd097332e6410782151e592e6678e82111f952e4e06a80dd04e123e60ae88f89723121c2294b8980be1352362c6670d8a08446054b7f808a378a5bec1ad04112db6017910496cf0c6401a4b618b9e3baa5acc3b709520c6426d4141820a05025abc25b04152c8e5918afc96ab0c941d84b53a31e0ab25a5c5d51f3d241622e841702ba24149778454920b11744828451076605748574b458b7a4c925a1c5f315f6173252fca5f148d2d0613e84a4966b0ab4599c1170b992cae06c82e896472dec0f98be695f70a1457d4b1d81c20ba258cc5cf24112c5e5b08b5708ce2d2a57dc2870069267e03188228277177409d413f8bba04fa001c0690005247e649899e9223247c48884671201269605b921c93471754751499f992a11b4650499d933a268c236899e9343269423389a095eb017409a4af388c2492a52fcd4714bd2bae08781110b992466231913c9227118c85f490588ba113a47cc41708a1219e2a985f890bb177c66f4827882a0eca407c3f907310eae84c90d3075616c21c9c399072642523cac1ed073a150a3aec2b10559110624c847d225d088624f853c83770b5c14181bb05c6088490a8b82838b18445c141bb859a009c110815f037642f40f68441013e1d740b5848b16c6071210fc5f30a1907162e8821f038a1e543078725101e2bea3cac5d117d230c45b641c58a42184481881c516961db62f085f8843f14842e8821f1dd6310a10fc52120622e2410f8b188ebb2d8c3ae876d17622cec0e191cc8edb14848188bb5043e2cfa3aecb8118462c44290821e8e53183c3088cc084430a0c11046d1803604d49a74525838628da220c6d1004e) (ReplayFast.packedGroup 6 0x4d3c16682d30f3a1b443a8874f0fb2049c45947518fa2049c42f474f84d21d3a38fc2c90e3e20cc414839f10951c7e16488331052184c097884b0a9a002438f874f10411c7e00485cf0b0e1d848558773259904be37281950f92006c01486e5032a04bc04b809b00561c7c16b8301060a47f40e78d011eca3d5c77b821510211c7e372819505ea0bec8fe871e8dcb00243728521122a101446846e581aa067c3a8881705921d5c3ce819905a2025c04d855f047e06fc00491f90dc91d5e06a82d7033d1d46368800901aa067c3a88757106d1e76309861511491d5e3ab84050fbd1d5e0d78fb1024e0b7447847519116101443d46e58b9e1b9440e474f8b9e420a38fc01b005204bc04b88170fde20a43e688110246028477d46d18ffa364c51a42c981aa1b440cb82c9059e0bec8fe42c981aa1b440cb8099013a066422c84550b960b243e484530d1e00a400d813100561c7c18281cf1a02026c7b4471f81aa1b440cc84590132027422980290f921a3c00d81311ee91b46368819511022f82368c45d005203540cf82d10da1002600488508dc3027404b833b07a518b606f809d01322e42004c517246200221d2d0f10ba64652004c00901aa067a1bbc21304223d62004c00901be00b442883610bb60da2164c2c917610cae2e8925284e3158484041098a2e0ddc7304009801221442f681090bae032406a851706560a6c14a83a50c5a09c440e82cd032d09c606485d7021217b428b832b05360a541d2862d01aa0acc13882d3032d09c631d863901ba035404e8097003600ac28b82711022073c370819f0e420f5c5ed462d81be037406a801b013600ac28b8bb1103a1c7c13b874f1022073c37092691a0221142bd862c8dc3205c40e827d24220a3437086ed1a02379a3a7c0970036026c015855f03a608da38fc0dd012e026c31e871f22e6329238fc81704fa175440884a510950e9606e862f0ca62ec4174432b8bda037469a860905d218bc38f41098a2e48c2004c109074a0cac06f80dd0af6002229dc55d26e5002601580dd03d62114004853b1d591c7e1418bb08013026c316809d1926025c04c84e309c200247de462d8c5a138c2708fe08c5b403c2728fe28a77139477144778136026414182c6874b037406a851708ed042608480dd01aa145c25387c317a20e9423bc277246221421d2c32b01be037428b857d08ee47d400d802b039e0e9443688570fa2218442f8611241511de1718097013608dc0df8477053634d223bc92f115a224c3088549246d0e9604b809b06df33fc1b78e43041e39221b7c21104263a521a3c45908a90426084832b81aa006c84a4109868e042446b884510a2138427280dd0056145c69a81eb1d5a18fc14e864f1ce20cac7544347868e145c42880dd24620ba21a3c10911ae037400d809b0056026414182c703aa2114272834710d248440f58e90868f235c272801b0056075408480dd005607ac40b881103863a42195c0991d06062c04e8ea5062a0f9c016801b084a10ec23b87510e9e44d438e8355074a0dac1b783bb068e3a82084c62d11860cac26f88d7013a1c7c42581091dca1094418410981321d5c29d8eed02123a3a3abc09b013234e4742471f8f4a355a316c7a5013a026428b871f0f3a114c22b92290c5a16f42e385110536182449e88ff123a23ac403875711251e763d2879d0e3f027404c851708b211542de85c71aae142a195c7a501be027404c85170e3e230c243845908aa16f42e3832b0a15230e3d28d868e3f1c7c3d280df01ba145c2f982a924fd1c7e26f88d7013a00b400d80991cde39fc73d843b07da0c5446183a50e3e44d41ab836b06de0d2473b48c3813a39ec04b83bf1c7d1e7606f8486821304243ce47a58a2e1e9469a892f013a026c7588ec9118614ec76848c38f4a027476480991d0e145c69a89270c9e148c4618c7918f6243a3d2c8d710a20abc28b809b0f4a340c04c8e8509be0a6c14e850f1ce6193c69cc1090f3a3aea681c0dd01aa006c015827705c6074c680c84b10fa07cc40e47a59a020a6c04d809d1d6e026474584df011a145c752850f049606a43278ee5031a0fb43d24d01813a025c0778e5098f3027404c8c7908a533fe7238e93042a3aba63cc02d0036116c1a5839691af027404d80990a2e3b6c75a8e891a72350c4938ec719fe24bc29d8d6f1dc6193c63c890f08b6235c4754cff99fe340c3278d009a0733fc6818be71b0f037c2444d038b7a171c14d851099ff0264744809d19fd340604d8eb5013a3b6c771853b125d235e46b8d031a0135be04d8eb5013a3b6c29d8ee31aaf037c06e857c9a87025c06e80d50036026c01585172462074c74d8d4304ee08da6a1c0971c9e026c75a8213102134e64228519107d340e016801b069534061988ed299ff114c63c890e99fb15748ac4cfb8aba135267cc23f048243046c34cf7806210540b191028db7185c36d4cf5875a11e422740bb847e03ec05d4cf38c22152497a4cf18502047c1474cef99de3502676cced176533861ba837b19c23892677c3751c492f66290851d17b133b61988ba299d7112c2404143820a050a0efc1a303bd33a62d4828c99cf17642eb853699c715648c24ce19c3a017c6624cdf8346337612381dc99a342943834ccf87960d2a666c551093a4802665c0f30431231e0d688c6971b)) (q (ReplayFast.packedGroup 6 0x78606781a91dfe09540d98ef5048e1a7c71e891d00ca024c422913909be19ec09e8efd062e0674931886c833b1a7c71e825503663bd41b581e0827b00fc1bd8860819f3c0c06783e31e09033e0d48eff0a823bf434f8e3d019e06a477f825503663bd41ef837b1e02067418f4029801604f401441a9869e09540d98ef5048e1a7c71e891d107e0b7c1ba83e11e12198c26f81a91dee026c12e80e700de3bbc15987bf00ca44e444a9157057906a60d98ef50d3e38f412a824707c224741ba866309be20fc784834f05be098c0d482b31dde38c404c8ef1031a36cc78242b3831e0fba0d4c1b31dea06a404983e10d3e38f412a8247123a0e820d9c2550366098443641b384aa09940d984f31e0d06ce12a81b309ee21b20d9c2b31dfe0954132889303d606cc92742b389f60aca12acef91116095413b41c9834600f443081c90d7a19fa12bc84b1de908ee12b823a83bf077c01e88f089d31c643408860836b06d40f5444b80a642521aac021010d0bee1f0836d1b010b7e77f8ef505f63bcc16f886c85f7091c035891507ba036c2c48f0907ee0ff47808f05012a215c4678c410d261c6c27281f70cee3c1c7818501212e38f216fc2650e2e22cc71e41b39e120fdc78083fd1e0a215c18a809500d624541ee81b31dee09144529139226a22b41aa42b3927a21ea0f0c2470cf6455c27f419d923a20da0b0cf0709ea3c220a2c3171061031e2b082748053463c777400b80620acc77f81451de2002c1ee83ed07ce0584782400b85663bfc781884b1dea002c78281451de2008c014869f0922031c71e8f09033a20fc77c91d105f649820cec49101b20394345848105be05740ce41619e02112c36c40c787fa193c345400f87ea33aa005c00b1dea235c777818f05663bfc21281451de2031c081891522a2024c77b82c304b1002e1598eff001e3c2427488d71dde063c21280c7020624540059150801f003c77c88d71dde063c1598eff084a031c0818257122a45440a28ef1006200bc04980951dee0584780400f923a235c777818f05663bfc21281451de2031c018802f001e13a478481e10126025477b8f0104ba05861fb820b02c21b620f0c8d71dde031c0c782b313023bfa007d10f001e0d6a0a2c2b31dfe0f84048884b1dea235c777818b028a3be448e864509be031c0f04145828a3c24011802904ae24548e881451e12235c777818b01220acc77f8067018e0f741fb83fd0d2a3c047828719062a109442b83548c8b0acc77f83e11df224740a28f0911ae3bbc0c5809105663bfc063810322a210941f7c2ab1e0905161598eff07de212c77a84e911ae3bbc0c58091018e24540f041198232046c0a245098b1223aa282c2c31ded0ace01882b307f63c24781850506ca0e1447f450585663c0c1fd8f0906be3bec2c28dc51e0d0ace01882b306c1140615e807a89ff1ffc15ec00503b50ace01180291e060e147838da309e5093e78084df063d056636c83b308b611420a2c5010a121732068c145216a214a063c84b018d032e27f8504818f008c0148ef5048e3be46d18ef504963bdc121802f0416093c78483f71e020fec77f831507fa3c14011824b1dee091c77c80d10196031c0818031003a00a4159828905860af4778843b02b21ab435791350c8a133c77e87c11de6068c334803d1c7a423443488c2919f063c0c688ce927b00cc1b48365127a3c22452c18f114924f647f83851e0524e614292f325f524d612b82dd04ed24560798914925f0db470349278372082a48ec0f1122b1a7c71e487b89f607aa42fc37510c11a7e43d885f1e0d002e005800d0d3d243e08a8b3291ff161478348f192ee01ea475c2ab1e11235e14e8efa90670f841ef83e307ca3bfc7808f051e1220cc18f48d1863a46f2467ceef02263bc2434c36d1dfa014c1b580868e2f068c12383f71e020f8442b8717062a21a4461c35709ca3c1a459c8571df203d401e807b0cee44344598ef5116b091c95e48b390ae3be407a803d00f619dc85288931e120ff41fb8f051e02214c456c425114b0aa477748938b123be2445c2f71df51c5e6c1871690f70c1c781486d8b123c22434c85310d204347774869884a3c0c7828391092210ba42fc85f09e52186079807a90bf3bec42f825701fa422242fc5851e11215e1ba836d1c7a3c0c0418efc90a30fd465e484b85363bea422c093257d20fe07a824f06ea22d241bc4df048e00046a883e107ca0f8c77f8f0910663c12000c001001a4212419c07309ea3c1c0048c1f09e7163c77c44ed89e613b2418c38108e920a61b683751dad20463088810904b36bc1e18d4c90432084109820f1e1d208678582111f252076316899a902f205c40e89d1024e272a40ec123024a2bba40bc973128204a44b748118c261854603480787860ef478047fd9a621f6469b43a38bb20e8a3f7c05f06951f7e07591ee8fb301642ec8319199d1f462eb82b11ae11f364a9895d025224fa1b4c3fb06d11f2602c8cc48f4b004c1aa462d929e233c4f34485890a18b4073479d8232058a3abca4725d229fa3a8c2d10265078e1ba81e2811703fc045474f869200cc49c471f80ba4632372c57d0f851b86307861112691b4609490aa8593048c7d8412f88c21b6a004c12f00121484293883f0dc22092097c8170dca0b2400480d5025e065c230871f023a) (ReplayFast.packedGroup 6 0x1aa454c4c0b86920d142ae929c980f0f0c022836d061e0bec668833496ab023c04a8f1a888f111c1fa8b548b2b15a42ca40d1884a03425ebc5691921029e1ef83bf081645c40534bb984b208f25d5c6190b9a0d7620b8415006904661ae81190069198e788866307863c525d4c56121212e464fe860b13ed2e36521826915092dce32a849890d721ac6f284da96d7015c0e94b658c1e18546094b4f8aae268a5a2c5d502524ada388c8eb0e2242823d5c0910f552cce01e872a8f3b0b043ce43eb86ea0faa594cbd708da2ee21e0c3c1077a14f2583cc2114b90dde1bb800095df344428c8d0a8347024c1229138823f068c08f4ad596d62d942a78d06958f0b4c4e34ac58aa61e82549c5050a29281e309861516e528062e88b8c93e7049c4c149e78b9e456a4efc52b2539272e253807e9353025c11b499584c60ba2317c63b0c5e2d3a40ec54914b118b6316881d140e048c5da4973825225ca4bfc05f1ae907760ee8995025225fa4ccc0f9032d260e93787d282df04a497e816e929b253465d812502462eca4a6c999129a04a44c1479f8c1e1e843cf86ed0b3e0ada4d2c6151cd9266e2e4825e9303174c2ea8a4c92ef152463342878b920a1c5624973984605ba4b7d16b14b1253e2a48a28928315442a489a8927b16fc2db85c50b96249a497c555158d24762ab917e9233179496741e386e6078a48ac3af19ed23562a488d48437153c10d488b805e222a482c2d1181521ee2e3887a91ff157448c41bb896606ea478c3e7252d0b7e2d982de91d70f8449746c5a2161b12470c45919e906c60d88c5491af03ac62f47b780721eda468c3f723351c8e2fa8722919f196461c45738caa15ca463c08f18b9230e30b85b90b8215e428883fb234122c630988b091670b3c60b48ad8a962eaa452c5d526f9224e2a493188dd3174c374488b803a241243dc41516890a4630882908e471774391486d9a4e0f5a434c0f921ad10de07c843690cf016c8774857842231f212ec25d224120a62de8d2c836720a40d9904085bf16ec2e485c105bd212e22f855d06760f422c8c5df10cd099e133856f0b21211601388378ac241f2419c4b30a6120c60d6867490430e6c6d083988f8314b491947bf83ce06f23b4c45f0db519060a886408e372c1c2fb4673824a19ca2c1c58305d91ae62b091328503176494741c78a5248c20b7c12902dd068e2b4856d1a19047e68885671a25001e0d18069042a010c04786c1000e1a1435c86650aee2f340e382810aa6047c85547178be22d4a365c4af04151af61208237059619d2357c05d069116862d088211e19097e156825f036902b61cf80ad0a791a262e99144866701141998689014912f62ea87610c3e1da43758ce909791ab690991428d3f048c09389f28ae717bc23e85730ca11a5619d8ca08cd30efc76a46639e223eb2322c05d24ce0d222d0c09f10423e4410a8f9a8a8303bc01c92931b15142604f82111735141619083608a0303640cb44ff81f202fa279c3db08b61b641e943e98cba49320aac3e902a9110e02d805703110fbe0f980c4874319b42d084ba85bf0c841b242bd857a146428f8a92857b2a542918ad4856701440434257864e0eda12ac54b0d95093e2ea90828497129c2958b288457158411b82410c760b2c8da83d6844f154c47042198b3239b20f0c5e1157507760ee8a0102462ea20eec125024e277a0edc09d07ea039a001c0031e6a3c7c1078f2e836720a41bd8edc83530e7c7158442819f01c4067417d849621120b0c12924de108a062c54926c101fe2af84da8053158401340118ac22692006c26301cd002e1e59306800b013c83a40038006402c1098fd2800708541088fcc800300040808ef90006091c12b40039066095c0018ef3034636240018ef30d3e38f401e800101b63c0c09e885f03523bf2001c00101ae1a7c71e800b0006003433b813d1dfa0014364915703ee1c640088093012a3bdc4638f0080231a7c71e800111ae3bbc09e8efd1e0603a4032913924b600a478285411dfe0dd46e0885e800b1a7c71e800d0cee04f477e805f03b61a7c71e813d1dfa000406b80d500160684002803510be0c5c77f400d8d3e38f446b8eef1df60be400080e900ca002c6a58d49221a003438d818b031e076c6a78ef11e0a068477b91d7236e089c161817d0456369c595400d801a076a001c00305f23bea001c1b31df2235c777800101b21a7c71e80110006062c0c78ef11e0a01fc33b910d018a3bfc41f8f090c9e0ba46a78504818b235c777818f1e0a163c2c481610a1101fe00088d71dde063c78280e90d3e38f410c807f1dfa215c77f85411e05000e0d98ef911ae3bbc00080e901b61a7c71e80650e3644e488980030cee455c002807f03ba0dac1a884df06ce3bfa008c8d71dde0004074869f1c7a031400841b3820200020d4d0f71dfd0676248800e819f06ac4684001800206a477f807304aa235c777818b031e3bc478280991bee21b2000c0cf03523bfc12a81b31dea091c34f8e3d123a067477e803f06f622540008095049d06760f08ef70136033c0d48eff00e609540d98ef5048e1a7c71e891d00ca0c5c0ce9139012a3c041f980e704ba3c2415984df00020dac69342b383523bfc04a8f0107e606cc77a905f1086138c783419d83523bfc0ce836103523bfc12a83fb10d9))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c62c40f7802e129c13a85f50862145c1cc835f01ee17cc8d0850c81ef005c2ec82750b160cfc00484a7066e17d42188d1d168625f48d785f303ce00d45b38aeb022e03dc2af8c0905620b3c16b830506122ee40fd886881ef005c13a85f50862145c1cc91af0be6129c2ec858b067e002419b897d03ce2d9c59781e9040a485468e8b43006a045c5758119081a0ca45b684d70c6e18e447d80f71812476c62f458b8a2e005c25384d509b20f360df8547114a06bc2c54275802e145c25382750abe13542f985d90bea10b44a48d1d079a0ce49338317063a49a43bf8297054e306421ac98d080a263a1e6c5f5085a145c00b82750abe252468e84a71962073426a89310be617640049325006a0d144be8b4315d62d9c08b8c0905620b3c16b8309060a18f41e68bb884eb005c25385f30a2e09d40df90ff264a079c0e7805f09aa31e49ab42758bea10d400b84a70be6176428b84d7273a188c3e182b104ea0c5c18e829724d109d600b8517273a0ca425384d70c46151c2f986e5264a302c07280db06a60a5c02c827505ae46e43c2840d18bd1f0e28b939d094e135c2ae90cb0be630ac5f589750f8649a43bf90a703d20d4c13a91e3231e2e6460c897092eb145c9ce84a709ae157486585f318562fac18b86e5264a302c07280db06a6016413a918f1732306451a840512e931e62a388a48dcb129c2f9932506c207a43724c6d835e272262fc1af173247ac59f4c5d894e17cc5e2807107f649a262cd0a70f85272652e8ab9139205845384c55978a4c92604c4831832267481b458b9cb2162a5e1c31f07a52dae4da92b3151525261598beb09b903de06080f70735227e09486888a37146c56d483d8c2a302228dc51b15c120e64a48aae837b079c03881f503791b166de86c49027454c6f747ed85ce039a3f2c2e101cd1bf611c8b6b0479162e3058bc2802f148400b431388b2204a0d3c553196d048623585cf0b15005e3f285f523662af4534827d0c2a20f441c851d20c21fb43c886e31a8e2ac402390610f221cc42f085cf081e04848668cf30f160c4c0d3801685db1bf417647e585ae29fc1718adb22861e6c38187e50275162e44f858b0ebd310630790fa987b183c3088d08981318446044bd18be614345e8835f0af904fe235813e987315445b04c238ba2480260fd0331e7a40ec7d4821f20512eae06d8196971f2e3c1df83bd1e6d2e3e81283c31e75018e03183bd07863942549d0e3031103160f98567018a490449742ff85a60bfa2b5c56b047125162e385cb1525110610a8a3281a3063c08280d081f722fc4a240bf88c2110204cc0fb017d006600c809896cf00645d54119803204621aec01906b9219e00c8866850f006414341db8032076a006c01900192d0e00c8b4295f7006489b448580321212512c019183d267e00c8b6692fb006457d428980320a2249ec01919f9248e00c9238923b00648e8490f8032471a47ec0191b45239e00c910691b7006489748c1803237da073c01901cd00d600c8034917b22f47da48bf825204944be472f85c61cba45ecfb70c0a3e8a45dc39f0655110600c86550881209e23d8aa5104e114a45ccc6d1ea51cbe545872f14c121d684e845290cb482c5c7484d8ac242e2423c67d1cd921068f5859d25e91cd62b092828e5f2924546927112b117fe02c8d3a887f152462c42ff8ac202dc11f4221873e0cc420882ff0e6a1cbc3b98741044217fc21f483b923a45b2415c5df0bf1208e2a889a290330b348be481388f62dca3f2c58705d91f6e23d91ba8d433994350892e8f971244961467d8c222a5a334c1ff08c602dc334831b064a42fa334c019059a00d41618a248ae30064432915d03fe0d7215ac5ef0ca2159415a85a90a7d143e2ae9090883f0b0c0b3421f884a1c4206bc02f03fe438a039c1011d9d01c60f3821e80df243c8c740638cd2393200cc06f00e20abc00c806f21e601c200cc06300de206400c87da80df213440987cb25a620aa036d0b30cf9008e21590f2803322e403188bb00e2035c039806f00da008c00c813510ea107c60c8127032a1a3c47340f1903e065a071c567125d038688686770ffd01c60318823083e1f94038842b109901c60388063107621043f2884d0a5a208a038c83b00c601cc038806d108e143c2b280e10bde49ac49180e3073222ec45f88bd0bc214842b890011dd21c6c07881de81c7211c0708e3700da01cc031839911810386070807300e2143c071857c908f210441dc8db133e23f441d8517108e1744039806d0c220e541948ccc91fb1f9403188db104614bc42648db933e01cc03683988fcb1f942fa82b0911f154c452488385a602dc2b08240903f0b4c2af8af28fd3030c03c47e5910624f440f87e922621f92441c93d103e01cc037806d0046006446d813518324a2c2488883111e23f409388e79e9e3dcc2128f7691074b4c44148db903e239c89888da910744c444148e7927a239a58ec433183124f6031882300de01c44148c3d25e22c743d4842b25152066215841e8edf12743b7473d80ba1cf2162c5d12291080e2e682c50405096e12d893c83c720640f18ee098430d4482946e98dd20a3c2d285ab22512f1625581ab09ad28761df8786942f285c505846d1439026604c80e696534d645948bc4982f03bc07a8f308d77305c29086ba982f) (q (ReplayFast.packedGroup 6 0x264a271cc191d3d138627084e309ca40d2270cfeb09c23fd260cc3751fd5302674e83751fb52fb61a181b297a30dd47ea474f89a21d3a5dccea706ea3fe24bcc55512f113e627c850497032d8455c4b69864242bc28241e3807600e400041098212078a560cac121a12d562129034964337ac8e792c2904f11644134b1d8a5248ca58cc561028d2c0e0f98b3c95834a54560413780ba04dc3574af18be21164171847b0fb621d41fb83b3104e00c40b14ae18be21f6a567c3bd07863d1a1d0c5f70f221e4c3b283a095270cb433e47c384f61f0a547c5f50a692a0692b908d048129b623d9216931b18444c64a298a921d7a50fc55d2536328245fc549117d27ce2688d9893bb220c03982fe931308fc93b824092874b945c0469f92861a7c4c449c98a9e39b24d6cd99133e004245fc6111cd903ee45f80fb13b9263e2078b18931b153c3af45418ba21502392c8810e4916b62ea85ac8ae348a42b8485781d6215a0acc5c702b125c61b58970927b046449e481988ba2062445c61114b119be018888a823312a408c43f181222d5212dc2bf04b50136026866e809f189c311824107e208fa026c01d1aca189c312861b0c3201340278a92842f175410b49778c2247ea1d0c5d1074125d60328c3a8a83152c64a40ad8a9a02b212ac61104a914261328508864f0efc2a04159864e05624b8c37d19c1252607c8cae8ccf199c63249138c2a48da3cac2ff0f2a244a491d0cd160523ee2ae84d6918716f44a24869816a01741ed42c9859239b23cec5cb0f3a2a92339c5a30c221ca45148673135921063c28e6c8fc710c481c42c9802e18542cc85a30c2227bc5fe8673130d028630a8611059235844f780a117e91f0e0f682c68e4b11ec2b992170aea236a320c41308da190213ac60f04e91b960ad80348d5b128c902458d8c2a1844536458b99664acc50f458788221f8a1ccc9b70a9a2712084c10906e60de4769435f978a073a19fc5d90aba1da219bc2ed10810c262a4855516410bb62d1841c859318543088b08850f16c4328424b85a60a02119c5e10bbe2ef20dec3691bf6194208cc33919f503de8f2811880e3157c2ec833b0ed208cc5d4401780e20b7407b81bf0592145c00b81bd1262157c03882e301ee06fc30b8009094e135419482ed14b24d5c5bc82870a9246e4206824a85db145c00b81bd126201c42af84a709aa0ca407b81bf0c2e002419b82ed235e0a1c10291b9081a4172176c07105ba03dc0df83090b1a0bb219bc0f7037e22920dec07105ba03dc0df81bd05930d7c19f82ed0b1a22920dec0f70592073c0d58009002e2db457d90ff00e20b8c16e81bf0be2145c99291af165e06f2164c0f7037e005c0e6833705920d7a19bc0170a2e03dc02f807105ba073417181bf094e13542a381bd8b9e22945bc8a47037a161c84142c9914a14741cc424b914a4bd48f585e1174d08162a98976837b173c4528a5916f24bd42cd85e123f62dc40f98af081ef03dc28b801700e217c430b85d90012129c94e939d1962151c31b86390aba0ca4102824b066e2d0c4be82e3037a248c1ae8aeb023623ec408858b10220b244208a4c8593210416492f50bc227fa2c5c60b12bd081600b8517273a4a742ae84a7196201c49ab938505ce0812153c4a724d20c5c9924205840a145c00b84a7196201c494e82e3054e15749ce85f5086630ac7b487c3024e149c54544a18c2a18445f643cd88c2197486a43998a9215545b443058a92154c64442a78a4e28cc54b81f314c101c603880f7860a18442a4851d0c162afa038c071079a1b92038c5f30dca005c153922d00be17640048337094e145c07b85f507320ac40388153065206fc2508d1d06fe0a6c93444a1968642dc206846105ae27248a187910e62107452686ad14c501c6916805f094e073c0388c5d23410e662f986e5002e0a9c916805f0bb2002419b897d094e162c5b38923039e054c1dc8017245a002419b8329094e17cc07b85d90a2e2d0c57581170e4a30641cc896d12ba25844af834f0bba11b42504725892e125431e90b722660b4c59581968b170024916833700be25f425385f30bb2145c5e28071055a230c03742a781ee17d49ab87c3054e0ac42c58547032a21a22c5c0f70bea0a9c158865d0f861b9400b84a70bb2145c26a805f0b1645949c28345095a073c4b882cf0c321164140458b8dca005c28b84a709aa017c2fa82a705621f0c2f980f70bb2002422f833907d225f44b8894916cd0a9e9ab8017094e145c153858b09a90a9e3e186e505660ee400b84a70be603dc2ec85f50a2e1c9418d8319062e499c18e84ad24d20a9c4b88c1908b212442274971a6ae149c5458a8f13e629824a4c4a70be63152392c00900be25f42f9851707722d0c0888725019e045c58e47258be64c92088c11115e91b9600b8517273a0ca494e855d0c7218dc3118547094e32c42f985d900121b941258337168625f43928b671246426c08d88fb25ee31b22c5c5470b1521a629382c913691f0e29389588e4b079c038826317a11b962a393570b17149c3928a9a8613149c53940f781ee0c221afc51d14ad097e2dd85c90b82171c2ec810b04bd0cfe28e8a8086131c8c28e8ae1159e2afc3078120860b147456e42758c222b92129c0d921ad04660f58253047103de13a80170a2e162c19f80f7212a) (ReplayFast.packedGroup 6 0x80e8af8202859f026c33442c58c2a0b12137c3e107d5097e61685131a1d03de16e80f6847f27b46678bfa81ef005c11f80f715522ae457283310a8108fe07b807315b503de03980f684334b4c65941e9a566318a07bc5dd0c1e316c2fc40d38ad20f0205dc56d173d026629b8e1680ff0b4462f407380e6129c050807f065202642af89df002e176410c80bb05a60cdc10280f681774e142f9898900b20c6c1a280bb04720c5c055827701a607a428a421980e6129c050807f002e186c14191b905c6103419485fd0f221cc420e82051701028600b8073047e02841718aa10652086211fc0170bea02641588b2f0866384c73640a180e602845508017065217f43c887311165028600b80a084332cbc07b41e581b6429c4a240a1965e0e6405040f7860a0b3a050c5fd0f221cc4662855a80e708640f282d30abe0264039826f014201fc255823e814317d404c80a1002e08640f282d30f7e03dc12f423f85ce2d5c11f8239015609da167c4d91cd909be1a3807385c6079410c85f50132028432f861b05a6157c2ec81fb047e01cc120425f85621f8a0f2c0a10432005c17b40a18132086423080a10c2e1954125801705c62cbc4f184a11cd9028610c80990142097c2af82d304de01fc25584ac81ef157c106836b09660e2c1c782b11fae3b2c0e48fef03ca03da137c0a106521e1400b85fd0f221cc41678e6c84bf005c05087850b5902863df836b0432118404c80170bb212cc2fa82cd0c0208342af9133014201fc2dd84ab056203dc137825f0226062424b808118a1028610c828301322f8400b87bf0c0202842af8b590bb21184899820d06d615e425982e1092e124c1ff838307023ba481c8fdd0536072480046018506180433940a781de029a3dfc0990e47005c2fa8435886610d2050c2d308c2057c47982c700fe07fc050873d06b919ce59792151cd916b65978e6c886b14d4158903884df0ac413743058b9e0bb43c885f70b324e02176c73105d9086600b8219060a081421a861126ee319c57884051959136630a861117f90c1610c801705c60c1426c85e119d639b466786150c2227ba26cc9a509b10cde2fe87910e62433419b85530b59086600b8305043116b65cb92b313ed164620785ac89b327ac6678b70895b2d5c8bd823883bb07744a34305840a20741828ccf0bbe154c67989fa886b17e42f085df177a283c65f8c98873339b42cc85f70f2217e465d8a930e510d1e00b8785075239b217bc0270bfa1e4459785cf1dce33a2167c205060a43342c8854918dd026604c82cf13be151c16e82d70f7d09be2e385c11335086610c826e859f0b5c16e80170e461e142fb878f20c617e418285490aa63e6464742c9840a2074060c39902520302137ce6d16c219ca04cc2dd013109b617b83b88133005c16b87851cda02640ca8205103a4b4c21a40c1840a333440e40998592157c1678099094e01fc060826f21ae08fc136938505ae082a164c2dd108d094e575886a813303042fa80990abe0b3c13684d90a6a08fc16b885c81430d1c5c2845081332cbc06082d70132005c2fa8535014239b2060c5d90182129c12982d10592157c11c824100fe02c418dc5f3270a0d1418d8317095a096433a851485930b745978253002e0654013884084a7030425385d90592157c1678239048201fc02c9385068a094c18d84ac908f0b5c59787bf802e2102164c2d705910a1614287be89ff176426b85c10c7903062fa80c10abe0b3c12084d98a6a49f402c8bda8183211c0ca85f501822a3c09982d70abe188c00b85d90a6a13642e385bb18ca10cc7c584ff1732205a547c0c1151e1372060c195270a03042af82cf04720b5c12940c1802e17d49c282d7041203046178535000610cc40b8f8a99a315246684ceb96f217e2674cb2f0b1a17e2670c38b093133462a98bf4999f04a4666d20d233a17da662c5a31cd932fe09489e6917f22fc52c4aa18a564e72423c017165e2a844234cbd88ca43d265dc5cf0ebe2d843088c8e995f18ec1204c519fae3fbc0e48eca91672cbc19b8b808ab710742ad8b6118a10bb6176875e83cb47940f2856a87ff0ffc46d42539166094c1054c5198d6100c62842c9965e0b2226cc53509b1329622c845092f315244bc4ca18c2e13b427e8109072e1cba43ec09710f900b604d802c90fb2e6443e402d8012025c0164c9581020f4a016c00310f900ae015802d09610b2600b82c886e302041b8823c992710144ad4c1fa01a307a644c339143d09560f98254815b128c0a880ac882310442078a08990f0fdc3ed4b058c26185458244298aaa10a263ec5491ce925de2a4856712ed203e407882098f72efc2bd4c7987ee1942607c6150c22303a21ac993086920fe7a58f331ca63d0c41f8f2690bf00f442f4c7586ee3d5a1e4c31d079131b600b8e6c97af1274275498b88f62b8422c82e7222e21d2124d2af0491198e63a8e6a80c7201c03181490cc516865eb8c8c86df16840a4836e8c5f4da44c543678c5e0d9a581ccbf16062ffa577caef0ad2438262fc61924e52bbe8478cc08f4f183c3d340bb817608e228dc51b15dd31762a98551190d149e2938e6c98b317449514c55831e3f0a51dca3b08a130ee4938236900f201c8848f7a869300c41a44aa1880e100c5504c199d860dd480e425f894e097a4c9c4070806))) (q (q (ReplayFast.packedGroup 6 0x189c3628085011603640b4823c801718942af800d0016134411483da801700340278d650da6189c2e285c10b72170c2af8ba906760ce45408713001636f4120400b8c36096459c8069013618641dd800b015e089468d8c0d07be03d412385891a4a11d44608d171a3e0c540aa818d0d190036313800d1b7a1a72006c6250abe13441ed80af0abe18942688be90b8230dc1e880d7212a34941fb800c81af02bc027822f0b8230dc84a85891819013e0278033006200844d6404f816e157c90e81190166118c9b9815d07e60fdc1d680e5247a064c0428d990bb20b4c097804f01ae088c26884cb13f648ec0b492750daa207c167849705622d0c3bf87c51349088e02789dc81af02dc2af921d023202cc231937302ba0eb41698b05215e108417f80d7031105760c982d30abe17648698c5f092623e42b88b0519f10466027846305a6176429d92610022046430b86d502ba1b6417e893d0c9623e20aec3391b31046600882fd0232118c29d8223009e49840ae86d885fb013c4f989dc8447013c58289dc82bb013c930848711f1013e0ae89f308c602dc44182d30abe176418185c30b7217042e2804f22aa2ea40178af503110576111846305a6157c0ae82fd09fd088e04e801082bb118c2ec855f02ba48ec6de830282bb02dc08c893d032a073449884630bb221342af8223106a039400886d906ba05744cf48358bb205a441a4217842e4c523dac39f0b291d662ea8b2c8dd3174c374448d959a2af423587b51382259424687590e6248bc55847b5959a2af45de8bcf15b22af43da879320c12ef65668bbd080a2a8a5decacd177a2af25e7d33915ad2ef64948adb08d62f4c56b4b55a07a2d547d54ba98bb2136c31185cc8a032ea432c849908c243cc5d585010af92ea632c849908be118471b87a9177e28ec17c8da9175214a45d5857a97532fb43974b9f8a92154c6244b9d88562dca289c47b0ac2117c2da86350b5e11443ed82630a2602bc75e81010479203e215880f119d19a63348bdc8edf177c3b7924886df0dbc1bbc37718e92bee57d8cfa972307446428db8970317d4644807296fb0b442ec86170cae1b525bac61f25aa17e20dbc1b722cd2dc617792791a7d2d6609386cd16a31b8c398828f0b564b82488c5f3094e046467d8341264a24446054b3b86ea0a824c3c98714fd2cc62b987ec965331cc24c4b05839a072c01a4aa18c1e18b46b942a183c601e2130c26105420a5c065483386da1a1c3859135061e0bec19a84df10650e3e1c78bea940314a46584795804e2df210dc1f30436458c5d0475b8a961744500875b0ec20ca40df87730f29089e2078226923311ac8748918952715748264a8f9a4e44041e84a87837e244a520d0091f36109480249f98bb227e22fdc7a50bf6133a51dc4f5239d1e961ef83bd08dd0b0616091c487db1a64852842507da1e942044a0f96ba42a2506c321037922261ca849907f22222504c49102c632924fdc0e51c1d0d2600e8348876349641d8485d8ba221724fcc55d20d527de4a886a112ad27b674383751f8127ae79c83751c95279e6f591cf0ca126a69488ecc934b40642c7903e933f117451d47818b7a1e024cdc5d51681261e1348a3c92fb2544134895683ff07fc142494798f64b0a11fc469047d24f64988035039a24f24a2c52f24611db62b48c488d23157c25581cb09b50bde1fd82f68b03183c3b685810d2124be30c845b0e691f4e8c990e70fa524a62eb86170ca609c2470d30b235a2a1a304c5ed0cb2182239dc7a108521cec2b292ed12511ab65d18bf719162cc4646827d0d591e8e2aa8afc8e7f079c1ae459d8aaa174c21487a30aca1cfc2ce42df85be440426a48b388ca23e459446d588c61b520dac1eb16ba06d2435c339068225f242ec5d30baa2eb21ebc99f07ad169e30791eb0b4e308a423cb5116a5210652c81c314810dde0008377042a3d92405c95b066225722a0c54112a11f8e03790d9231d146e92c83b684bf146c12f47bf822628ea3d3c6150c22261a3c0c5c70b962cd2339c5e508da1e9a2d6c5590b5919a628c8be28c170d0c08446018f0224ba2d6c1c318b1162e2f3856d0b151676961840f1979162e23587a68ab732441988cc28a83070c4a9433d8ba2202a04bc09b012e08f205ac0b5067a2ea2289c45f17ce238407344b9813626a20adc15b217912be0ed8c78895b12b462a8f8e895b062c0c68fa688432bd41ed43ff8066430a1f5c1d101ed0f062e885510cd90e864eb8ccf16750e663af8c35140e070c58243378ba235fa11fc46b141107a63098aca83c30784039833713f207a45ce41e18aa60cdc03981e1002e0e6411f85e10bf218442c54399880a2f3a11fc073066e28345dd92b3192d078611f80170aa61db40f0423f866e01cc30a823f1879078600b855316c20cdc03985cf19b6335c30887a10bf21d542cd81e0847f005c19b807305c608fc5ba43838662108219bc337002e17d41c1839913f618442a58b9087330e6403b812915390e662a58c67205e31ba1c1ca590c22152c3058b96868f04a414984b91d550cde00b8557066e0cc455a861118d907862ce85f10b9e195457881e1073e3c4c83d43378b9e0e842cd859924010c6e307866c85ef1a9c86b839480ef279c2cc85a500ed09262598248850b12bc142415987ee0562090c5e50241) (ReplayFast.packedGroup 6 0x235c0758e2280bb3a7c00a807c80733fbc057836b002a016c0618fe900ba0e341bf8e9f1fd600e4347813121263fc40818f97084a01b420440399d3e03cc7f5801502d606040bb8f211f7600e446b86770cf2183434280a503fa0eec7f68af50e3e040c7cb818b07da055c63b8ff08187030c066d1751d3d030e099801502d606046cf8f20815f10bc7f740558a3214744d54031802a120c4ce8ff0802b005402a805b033212547f7401580aa005402d8dc91b9a045474f813700b601540578197021e030c066865d05d637346e48015022a00c47f5820d028e08d41188fe50dba1702087c055002a016c6e48dcd022a3a7c08781379c5226147b0801d029213fa087cdcd1b92016c00a8055015e045474f80f30cba0bac0188feb07c201ac11a81471f8e08b4118810e822b1a9c58c9118815f016c0cc8055802a016c0c081871ec2015474f81491f2e02bc0cf81151fe2061c08a918f05ba23e44598127123e2ae208ad18f022e0b743df8482821f3f943868fde815f005402a8e9f1fde03cc0bc8fbb030a061c0188feb07c201ac02d8dc91b9a124424b8ff10c7a06340578fe900b21eb41e78279017a17047f2822d0cf6068c7ef40af802a05e47dd81811ec2015474f8fef09223fc40c6848b007600c4271810701223fac18780f307c22254395897504860ef47bc88e71fda028e1fb856f1fe901560408014806300540408015006201547b040319d3e028c7f481491f2e3fbc8c78031015e0e147f9810f06d20112087ce9f02923e5c7f780a31fd2045405783851fe637246e6878109fa0112057c1131f7637246e6878106f6349c7018a8d1fda0fe47f884570e5e10ec62b846b0bf5028e00a8dc91b9a0c5c02a8f6102923e5c7f7811506fe1e0499191011fea42c42c28ff2802b385400a40458b0a3fd200dc37f1fdd00567f7805b002a3fa42258e9f1b9237340228f9700360dac1be84e31fe60c5c08a83650f0242c200dc01b02d63c8402d80151fd2112c74f80391fca028c7e3857723022182051c01b02d63c8402d80151fd2112c74f80391fca03bc02f87b70cf21a1442b80af0145011600d816b1e42016c00a8fe908963a7c01c8fe501de05247b0805d030601147f9837d10c219e4342857710ae028c7e380af9fbe08348c44045808a3f940a285c4808b0e2c74f8f211fd6138c02286af0a660c6426f83271fd901167f28f2109a213347e382410881006e02d80151fd2112c74f8fe51e4216242c78ff51fe605147f584e31fde0e2c00d8f9702923d84617813707761344313401b87161c7c0578f60802b016c00a836b06f6022474f40159c2a005474f8fe51e42006c1e186870f0e2f342c4820d04223f1c26a8ff4803716e474f40159e420f0c02284cf003600740288fc709f23fcc25b825d021e3f945e6814b0d0e005425a410f821e0f0c022834f061e301c19a84e10e0e28948528ff111d6109427fd18f1f2d13e602d808907223fba0a6c6a50299133e02d909486670f0c199430d81023c8212ec08900b7016c12e4215a302428208ac115231d03fe07f8fee84070f0c6198b7e821f3fbc1c38fea81ff0e34923405b81b6016c7f48fef0d161244218842f071634d202dc0d501b6036448e8fe511ce3c8407e8e9f09f216fc2e580ff01d237246e683c304063eec2678d9f0fbe05b410682151ec23f1c087805b10ce365c18684b30e11133e06c80db11ce3c8407e8e9f01aa24747f284f90b9216fc6e48dcd00de3e5c7f7814909223d84267820d042a08447e38fdf0f2a34ba267c3c30c0d080e06c80db11ce3c841e180d5123a3f9407e8e9f04061e1c3418fef0e0a124485d800f0872133a101c4f90b9216fc2e580d91b9208341088202899f133c7f6420384063f7a27ccfef01fa03e479084f91fd6097407f80db01b2035474f891d1fca13fc31286270c9614ec7f4464b837e035406d80d9123a3f943128517007203fc187864b0d0e44d438588eb05f60cd42c485e717ae1d4c6c7464b81aa036c06c891d1fca124401c80e90f0e0294106821102d63f7c0cd918705b61a2a313cfe51f8e17048c08bcc8a770e2c397868a89ff0eec07c8f2107863fa412e83bf170a3fb227cc53b04ba37346e480db0c4a0e1427c8dea84bb097427f46258b1e3fca12ec40501b2036c4738f2102023f94312820d042a08447e38fdf04ba1712312c0d901b6239c79080fd1d3e181e07f87870d0e16e633d87b689ff3fc407c8f2101fa16e427f8fec8b7303f474f803907c603fc39580db07760f0c2dc410b82163e5a2e2c5891fe9170674f885f1f8d16e69a08fe88a7704047f244ff9d3e00e41f180ff077e1caa07fcfef01b613fc07f8ff306f214ea07fc4ff06d628ec27f80db1fea03fc29dd0f71fd103fe1bd8e9f01fe16247f244ff86d6138c7f5836d17d63fa226ac25d1fbd132e7dd81131f2d11d62e891a4884335ec6bc863c8673175c329884485fb43fc5b6841881f714a407d422f8bb21b52112c65b0a5e35a2111c1db002105a60c481ed2245057634889310a5e4e120aac883106248ea08cc51f184103ee2ae85ed0bae186437c91af094e0d0443585cd16ce2f1443d40d78bd6181a057c0fb011726e4526812312b901a664e8c0502c22f02006c4a312ed002e2e08c37009e157c0058cb109aa0cec006822f24ae30342c7870e801b)) (q (ReplayFast.packedGroup 6 0x35c33687330ebe1bec5d98bc1219a0ca467681951b322e1c7328afc81af1e8c2a8824b17b903362bc9052818f222c336400b8a52002c48840c38a52035a057c45f0d7102a61398959146629cc5458a49152a09a40938f6f1ebe13947b640a38bd21c8469a85d70c2e129c1ea80a3122202a49ce82a721960a5c1e440a996da43fc20c82612649028e2f487211a6a157c37c829b054d021600f86bc80fb04a437440799cd2109472b406d9712135a035c5e30bce3392032c4a909b501764f589ed02da2bda02dcb0715b5014e2a08964804b013c1418024808f20742a4855104322502022c0170bf9010623182d3016e05a417f401b802e006a01ccbd90cd100c622f924a803704ec8b4879b0e06160a00cc3812201005601880150036240400c40318eae00c41348015003228e42f08038806300c400a80190036293c6718a38806309cc020803106d6006400d80150aa2178438d83e504e60ac480b853107220e2c1c284df1d7e4044809803d061e13a41ab4031803609cc29b803080830ac480a403999e62102018c2b1202d00564c38019003617f43cd8703002a0bcc3ab4015930e074400a401b802e00665c681d1190a005613982b11f9d004e46d800f84c61f6a004c56d0ad22b72002cfef001e001402d83851fe6002407f400f815e006c002cfef0032004c0078fed000a3d8400a805b231e044c08b868f1f763fc422b843b03b90066009800f1fda00147b0801502d6006474f803b1fde463c0838113022e3eec01884911fe2138c0c6843b01e61aaa018c05b033e0b744cf803080330434009cfeb00b63e5c01c8019084a3fc47f7868f02d602040098f20803300e400c80051ec23e5c082800f1fda3fac18a83e700d60254022885300a61a6c38e868511e20e9c21c80471fe210ec7dd805d02d605e47908041014a03b405486651fca08340d081f104a23f7a02ec36b02ca007404340479fd6003c7f6831507ce3e5c022835b09be0aac7f5800f1fda0c541f38f97003201141ad80530d361c741d384a311e2214c1b58039000a3d84082806b012a016c6e38dcb1fea48d4273853903de3f1c0238665034a01740eb8fba80bb01ac0078fed012a00147b08105062a011c33281a105862d5a029cf97000a3d8400a8142808b00147b080150e2a42cc0a140399f2e3fac0078fed000a3d8400a8e9f00760114271803910a5011674f80191f2e3fac2128ff11fde138c24880051ec200ec0078fed1fd60c541f3801501e601e433b90a50e0a318447883a70ace10e42008ff4803300647cb40398e2a1c6485986810fd2050200cc3bb001e3fb41df83bd1e423fa402c84371f76006407980531d3d00660028f61002a3fbc0418e9f09c600ec03c80390ced003e7f7801500b6003c7f5831f1a4e0e147f980eb08561f040cf400f802a01147f480191d3e332c33b90a50cf603cc0328fef00b60bec0078f9702263eec048805d031a3fc41fa81db05ce1a2a02ec3e1013a016c89c82430146039a007c3e11fde041c00a80451fd2006474f8ccb0cee1a6433d80f300ca016c2048ff10922003c0ed8fbb048602440c5913880330c340028f6100323eec0b6801280333fbc0898f97033a3fc40c780051ec20414033808f008a3fa4024801500b603bc03683e31fd60fcc693801906d60e1c1218e3500b901b61b683e10812109435187191c0d01167f780051ec200540228f21019a3fac00980ef02da3eec0418e9f09c60a8433b81131f2e0fb40ce8ff0808b01b47f7919707163fcc1fb804480db0f2c9a0405380a6016c042838d1fdd004e0028f6102063fbc07780051ec2010400a810b1d3e004c7f692bb03f9004e0858e9f002603bc0028f610082027c00a80cd1fd6138c59d806d0f1a19dc1dd820d0d32101403e8ff108123e5c8c78113022e031c652930680fb001400a80ef013e03347f58b3b0d021cb41f08319013a1244061800f00f9042e0418013813e00547f4801306d60db47f58d2707a6006c4c940139fd22dfc3438697002a367c74f80051ec201046e58fef0026106c083812b02163fac1c3801b085d042e5bf86870e1644d434183c3011e01ac18788eb05f60cd433085e7038214642a8827f0679041e0028f610207041408384ca80272dfc343869701de01041998013025901f621c807d1f7503361bf8d2680fb00147b0816d020e19dc33c860d0d0a055c0028f6102da016c0c68ff107ea243c47e807c818f001402d918f250206640cf801d271a0b7422e80308067065416182070cea1924169801f00660a041a5401b8036040c7f9401b819a25fc18b801b1a4e3fb408593231fea44041b0857301ca016c6e48dcd0b123f9408780c7068601cc29485a0818f117c063886c821f0c5c02c91c3068a117c181827682170eec1df834500b23c82081c00900b603fe2c785851fca08ec7fa40cd9fde3fa4245805b09223fc41f180cd1d3e0e1c04440cd802a332c06686811fda1cb423783bb255103ae00b896a819b332c8c887a481870fd4476925f07763c84077840a800b04cc00281811e4101f67ef88571fc90016002816b02ee3eec08580391d3e03ac00a86830cee07f446b8fed06d6349c2714039802a2032002c00501fe3fa2002c00501d60332002c16b0072122c02d8fef00fa00146148feb06d60f84101407d82d600546cf8e9e80db) (ReplayFast.packedGroup 6 0x194c2f486ff1c6e0ce45be80790a2e25544ab86150e75043e083896312ba174c2c5406d8aba129c8d785eb0a52313437c82a700da0d7a086c103127e258c4ae895f020a043408780790dfe14bc19d896d0d2a00242bc846b0736415c0288d052129043e2038962821b157462686f9037e0ca47628952821715244b441078aa615544ad804f12a104164b5810512b601cc0df855312d622944a94105820a25b44b5895d12c6042c08380788217450c3cc842712bd041e083895e820b254c4b5895d256624fc0278b7d056210c4082410792d617844b1895d0862040c8d78967002e17dc3c8873121e239744b687cd16fa013c158810584e625f480a41039926258a070c5b501c104062ed880e81ff0e3c64a40fb8006438a035c5df00d503be2538a0081db174c176409b813621f2074c6130c8103862e188c281af155489640d380be1d3a068c1291629032e21587a8818b155429340799492256403c8a61151a49c4545407992b22a3416b8a7305c62a6c03c8b71152101e603c8a49018a0b3430d8a8d0cfa2bcc2a3920b1515028e29480a2818b25645458a8d136a0314539922f0f621ce2062ca4915162a344ac927105ae298203cca4900f206fc062407981522a2454b8a99002e01cc39780791536127c2ee914320de1e443bb80d2818b2a640548a890cfa03142a980b58b9e2dd2054c0a91532292405a804f16d5031600b8a98816b2a6451985550cfa31b2054c07909661cbc54d8a990d7630e2052c2cd17621b9497b40a1807a038445a4079932219f421f8a8d10ca313a034cccf155d01862a6920e80ab2f4474b40338baa433a009d25717d60f6a007ca7d0b4a482a001c05505ba01a400b82e30bfa1e444f184a10006252c34f85491285000e00182dd00c2003c1898013154a10cc8d78015001e0b741588032802701a416e847b0006005c2fe87910dc61d9402a888100c2278c2b98a6d0aea239c598810105c6245422c88750f3a004c2f78619029e11340b190c51d7a46e4017801d00f21584289823709e6173427684fd037e0ca424d88b9052612fc5dd407996c607541bb8ae9139e05bc588406980c20154009800f000629b42b285750caa0c4c2b982dd110218640508aa5029e039c08088e7129a01a41718a0905aa1884017801d13f20754052837716162bf44b98b3c80d30b8c030845908f6028422783af000629b42ba8881154a15cc473856109e60ca402a800f129a039c07e810101d20eec3ce8013062617bc26f848b0c3228248628ebd0a2600748dc823d09fa032c6fe8ac706d601a403c8f831ea23d9c7b183e3031e05f203cc3e100f2078c39540a1801e0c4c05080a9086600ce03084170006220405a918f006502a605080550026003c0018a6d0aea15cc16e888101ce040407f40a593e227d44f28a271442276413481c304350286007808585ba0ac2030caf100ab1c9400140338e7e20a2009c0030e4a04ca007c0030ae617bc44080130266186400185ef14da15cc2eb8313085622042ba80e70202239c009879d15e203ec1718915001e15842798dfd23920212007c003110217bc2b9801308f6195457880fb08b20b8c43a879d14da15d407380fd11ce175c16e86190c420b540e8828523a63284030835c8007220423d865508b2000c052819302ee2a9422985bd001e12bc0094003910217c400180130149000e019800315c21594189847b0caa0b8c2f882dd08b218641fb8bab08a6113c47c8433029e05e42e58ce107a60ac42988847171e092c05086ac809303bc101403380062b8423d85f111021164052801303260f741fb83fb08a605ec0bc893508b211ec22785b50caa317c229811305c60b7430c8033049627e4310805500920ac4076405580e6005c26982b1183d012616e8b4b08f6303c01c80d700922c0c6128c9d04d22902024c1270c5d00e64bd8afd024e2cf2019c31308660dac22c847b08a6044c31f848b087200cc1e98563041a012400b8039190602a456f8807024e0152024c0c501a23e148248f450092029a068c0d100023d4c10f8f8c81a3012408180d11f6e029c78b40d1820a0342081d055014e3d32068c425105e15fc23840c5a08a411c7bf8faf01a2410a054c017134100ce22c847b08a6113c2f8800f15c20b8c16e8619015207d40aa80328153105400a81550fde08da052c2e31315000e22c85f1001e2b8423d82e3131615ec0c983f708a605ec0bc893508b21864925847b15c217c4007857b07ee113c20683130caa0b8c4c588f9231e10ac590856505ba0294304829b15da02a4494833f0c42074439782bd018a000c4fb8663024e28b2054cb210152182c39740a98a8e092c31080a90652134c2c691eb018b28dc1b7895c8153042405440a588b21864925847b15c217c4007857b07ee113c2e5831305c6262c47c918f07ba10ac59082dd0a2e18145a98c1704b2477411b80a50ac613345768ac1171e2fbc58d8c15188e031462440a588b211ec22785cb02d610ac2eb863f0916186421c83bb067e0f4c39780831bfa26a44f58037014a1a0c382874d08e6063c45e88f11f4103fe4a680ed971a3daa075c33b0a1d035e5a5861908b2195406b847b1116187c3b086f70ee603ac5ee824b01da057c326886f2642321c41340ed95fa29645bd8b2307de0ad456f40eb96961954445861908b2)))) (q (q (q (ReplayFast.packedGroup 6 0x24840d4890682df04e4329809102da246c49089070ad20d6447b416d816e05962028091012a024c46c88d322c239143be88cb0dee057c15c889a827305fc16985d70272087431e40d782ca035a0b4c0030769059609c82d302c904e604a808f0126186c30c86d302d2354c09c8d5c82d3444436940d7811e024c06b86d322be44446a940d780fe0594166882d02d221cc42a88710c2a174c047809301ae15548364169812a023c0498169024e451c0bb88a310b2226400188af01ae1b3c3aa9161115105a604780930fae1f3c3ea88630de61afc06b4139a4ea43b203fc07f027221fc3f081950ff6048c0bb81788273205409c8169032a1f1a0b4c139024e05dc0ca816882cb0874579413982721acc86d873302ca04a4759416592a648bc44241398122023c8958173024a254a03fc07f02ca04e43f5816500fe04e4486889111d2049c8a3413982de04e443f816d0e961bdc431817985ae227209cc21d012202540499115218e451c3a383290ee605e44a981250fe60b440bd887908c604e452c86172306225c44685450df2210a0bdc0950122431c19692e710ee25144464179812a024488a874b0dee1d1439991470cb6175c564812910c61f543e38845080a1f720b7c16f11e905de378886282df1f9c44388df24e20b5c451416d8122025488a905b11b9059603f890711ee104c0488095088a294c3a586f710c60b5c533407f85ba05b416b865b0bae0594457860f02de22744388091011e3a3410e807f0fed05be2aa855310b224bc44d41658cb6175c0b7821d00fe2054048808f0126218c37a86b52256200c20289a30aaa05920b7c0950126205443186f30ee623948b088ee82db0b7404a80931276224449682d71156218c8d186f282d30b5c3fb41658ff224bc3f84163a1e222820abc21d18bd05566b685891af905267b58f9d02923afa0a8d0630eaa190c5d08d12829700d41448cb8828f005c95c930d1cd9050673685a502810516855827d14dd050e58f92d312f1050614688be827731f460e804f261d01d61c4807480cf285c2358066826304c46f44137870237a2098c3f91bf614b43c4412b81023614120410b9ab6450207fc48d15b503e62ea92b081970cc42618382810b0c8c3638e8a8063005c2e7808522d21e4401880cb16c2153c40940cb878a2d32042d215002e2c5c4e48be480cf119c50d403188d611a4335898d199100ae2f8836b07761954001848b0c2e00ac2db85c900de00c432888cf0582385414a8263190214c47e290171f5240ec0da80f500ce0f8c002840b048e1eac3934031805611f424880310a620a5406540319042020407e844b17860e4a015c02b0062233c0428639000606141d540858062032c01583010c72233c001819701f20eaa018c02b0c6a185c3f180030c2e0b9c16e81b50eb900ae01580310ed2158416e8014806300ac6408531010a385a015c36b0caa000c24586170bae1c8421588cf0062283423e87e302621734015922701fe0e5418e83cf021606e4879812b05ce02fa098c617006215842eb845f0caa10ac3f188cf0e4228341b580030916171c5ae885101fe0e541e783c90236062497b8b5721e604ae07f856103a20eec0fc800906de205c095412d938226cc16289c282573d747c38e6707be2cca090cb9900c628d208ccacf2035045e27a8de9258504566a38a66822714b4918410f8c1e04842c0410b8bae14bc25885cc820f12742d641058bd61b5a081c073037e223a074c6111451022e15783b880db175412789130c3e09940df86f7176e08e2029c08b024a049c4d8400981d200244b280530bda04140368102820b04144b6800912ca014c4ad855712ba202c2d3410580122594029895b0aae257440592d712c2000c08140e980122594029895b12d6148441d895c80a7042c029861112d1014e0298957001225942e88b2c80a7014c16e896c80a700244b280e912a2014c2ac895305ae041a074c10f12d6041449f800912ca1744497896112d2152c16b895501d2257a087c00912ca04144b4854b002e254c3e68076820b254c004896512d2152c08280530376041e4898954820b00244b28969093e18443ad8517002e48c44b5406d8a2e148c390807880171184125400992be00244b585e119e625a2004c06d001225b4005810188561bfa005c00b12b603362018078801701b4004896d0006002c0518966801701b4004896d0006258408080790aba117c26f8a8f12ba257c28f83510bb21da430986170cb2254c00589570b3a254440f91330f9a260c4aa400b92c20b449268751127e1f344aa816702a23d52004c10512b61574036845f020201e44af85e50c1e19642ec895d0ba6103c00485170a52259c54783510ada254c06689510aaa227c339893f12c201fc00540cd8aba01b422f81010026345c40f81330f9a3e043028f72801718044ab400980da04042ae8009037e03342ae86f9065201b4080895300162444762881f127d03364af80790aba18fc4b382df06a2147c2b680cc801301e431f895f09ba313488080090af204644b341018a5e1a540a98100820b01b4307865912be257411380790a5e10ac8d3406d820a041c3de806c821b101c03c410792ba174c08589690c22041c5968956820f48c4082406d92ba174c082895f021a041c081804f12a201b44b3810f12da) (ReplayFast.packedGroup 6 0x2da404980db03de0314560829b20ce100c55440c5973e2292049c2e105c611dc2f9857d09121f9428a80ab02a60a6c1548ac101262e3c3b68c4a815305ec04781030246013c0768615008a1e443718d470152157425381bf09b60ca439887930b9e19b42a48b1f219a2d1a054c5f5018a02a2076c1230206013c2ae84a7008a1e443988157037e136c194818314c61554076418392462c020abc0450f221b8c0bd808f0246040c027828d0b3e169400b85f9061203146798b08820705ec02287910dc6040c03981bf1a8e2fcc2f08cf317e9040e081817a824705ec02287910dc6005c0918073037e351c0c1828d0b4a167c0ab418397e2333c4f441238306298c0bd80450f22060c37185cf030a47dc2a491670246265a0c2c18313fe17846798a02830715742538183037e136c1a08329011e2e040bd80450f221cc400b8ccf094e176420e90cd081a104440086191685060e0bd80450f221b8c6a3828d0526167c0c0ccf312dd023e29584a70302314c194817b011e01143c886e3037e0a342d585a5235e1cc42e7875f083a08120c0c17b094e023c8d7817f837e005c59780b482fb01143c880170b9e1d7c5b081e882f7005c45f4147839a30dc03940d7837e155445240b5816a16642d2914e819f1764129400d878e0034332405d801a1a4a01ac5f3094e0a0c30d85d9166900c603c80cf05c605ec28b803123ea1b8473640318a6e05ec0398a1f068213c45c0861b050617cc67385cd00f213ec0f38517006a2d9c08d8aeb071e01cc1a0855d05c60b5c13981e705060d4c05292f70bfa1e443c7877720c600c42ff805c80634854018814680bb42644f5805d073a035c4eb889313b5033e27d8ce70be60a0c30d8b6d240e054c0678ac082f70b5c5c6827314860b5c6f88df526d22a12016cb93005905e623e890e82ef156425e41738c0a2b020b8c92716ba082a0b7c96114a22ab455d927114c905b6099802a82cb328c9598a1882c719542ec8617011e01cc2e485bb0952212c59b828682bb036406d88da82af154c97a40ef96b22ab2072c12716a1035e5cd850904263f3a04ac4311ee9024e5aa902b1e7e1c4481a40918a622a4c29a408f952601ca046c11d008101fe2e9861e805f0be40cd400d9092003400b802f22ee1de2017c611001a173c04a80930a92150c2cd911c801b0234006807f0fe600bc439408d811a023c04881710d6623bc399812921e2240a047c091011e0b8c44e817102521acc39981628123023c046800d10120b8c3fb408f801a185404787f30baa218c37b861f001a1524402408f8122024c0b886b10dda0ae2046c60f00fe0254049808d116e15248b08773069a21ca046c00d012a1654402802f8e0205c2006c84f00fe035c0064029824e2aba006c029001a009a014c0290122024c40d82b90dde1b32014c00d10b62264048809310e615544d1400d812a023c049800d011a00a401780ef1e560fc40728bbf0d850396072800d01de023c04a80931e5600a4595890e8273157c37c40e5811a00a400680ef07e2025404780931e56039436140ef805203bc072936305d103be014808d001a175c047809301de354c4638139132a17a449482c1076104e600688c7011e024c6a9802f005202342eb92c322f60b0491d85ed0a3503be0178029011a46d4961913a805f0234014800d16b6428c2eb8095011e35741f890e3238a112401785cd0902023c04a80931e5603941fe83f90d9603bc4214029801a023409c82d302ae118c0148091011e024c0ae8f19031221a416792f124c2489a0aec1390bae2114006808f01260b0c79486031e59055e014921c8273023409c8257076e0c949784139801a023c04a80931e560b0c1f840ef9e8207ac792408d801a03bc930808d02be0fc40ab808d1032057c1f8821d24ce4bbc09c415780520ce41d6848702730b4c40c88f9228223f412040ef81de24a4027885d027203bc02781570122024c49288a9104629620abc09501263b6209cc095012624ac760893281df0b4c2eb80ef0ca6055a077c00d0122023c04980ef22763c62077c1650122024c466892114ce2abc2a9860f0572174c6eb400d85a6175c0b6865302ae003405b80ef0122024c0ae81391196228c5a788868273024404a8613027244520aec0910126231444e8b4f10fd04e62e8874902724c0443c41398e961bdc3a485d110c64c0444d40ef801a024404a80ef114e242444688630dea1d2488a88e281df00340b68139016e0574048809501260ed45ab8fbe801b05b409c80b7011a024404a809302e60ed47df8d9b045205bc0778843001a234c202891a82df023409c816d02e602dc04880950126316c0b78909116224920b9c0ab016215c423f82e501cd05be05b85d1012202540498c5b076a36743d08ec10e82239488a890a82db02dc0b68921080a23620b6c16d016e05bc483817308da23da0b7c095080a232c72288d282db04e40b680b1016e05bc0488093080a236444d82b90dee1eec69f88c882df1174046866f11e6052c20a92f082db117409c80b1016e2334490855302da05bc2b888f3088e4bc20b7c921012202540498a6705721bcc3b99161123505b60468091012a366c22a8453082e1054232814b0f3e299a09cc091012a024c09c865302de057c0b6891b1242299c8b09203057105ce04888cd1236)) (q (ReplayFast.packedGroup 6 0x3061bf8dfe817316cc2d7803f014214342b285d91b72030402dc0110eea016a050c03f1c2a17642eb8531190235047028ddb0b1238e405c836b01e2346471680a10bb207448c5820d1abe1edc8c08a1c81e3175c2ec8c810a6203cc31986350c5218c46f680f11b2a00ec085842081e3385470280a1814236e201fce150bb218d42eb863103b200fc2988c8123ca381407880f71b7208e46428a3f147a16243b740f79c2a176431a863103560452078c5d9041a074470a8e051b72083c6f6403f828605040918141028e04fc01f814301ee03c209fc5d90bae0dac29b8cee81ef175c2ec801503a2137c0ab856509ee38940608db907c2004407b803d00b60eec126813f0e55055e03c85b30b5e142c1c585891c6503c62ec8147007e07440a1814102ae13dc078415799de0e5c03c40f181e2137c2ec85b30b5e175c285853706d6162471381631c3d051e0a1814109f6141c2c48e38807f050c0a0803f0247350427b85891a8900fe0a18141007e389427b85891c4d00fe0a1814109be385431a8631007e13dc6778079072e048c1208db90fb200f43ff81471c5900fe0a184df0bb216cc2d785d70a1614dc1b5815702ba387c01f816385f61c6434087fe82bb16240a141579c2a18d4318812304821f642c48dbb1c5e00f43ff81479806362a0a1ce15053637ca0a0c29b024b38542c78df28247017c1d1411b9b72385470285d90c6a175c31882411abe005464283eb07762f32078c0f11a62012c69041158dfa0742081c3ff06c103c601f803d1b5d03b61c88e10818f175c55340c18bb2175c5c840b99a8201e46778d8d06f63872051c1252355024600180a280bb07dc02e40778c2e03c40cf404784d249ea01ac66306e602e2008c017008a1e443718731006a0244008804714b204a41a38076808f071401a40118022011c30889c4808f2e0c01ac047012200d4054c017256622fa048c0ed002e2ad455986110a9220aa01ac011136226e400880450f221b8c00b80ed0b9e00d417180c701821d7a01ac011008a1e3c3c880ed05c61b8c2e780c7233e1d7c01a81bf0122126c0818549144602a450841038a9225ba01acd47006a0602076c031002201143c886e301da0b8c06340ed808a1e4419b8046818f18542d2861116f225bc14740478b9e0b8c0228791008e031a06bca531bce299a063c83d0ebd019e2aa8549161100460088067004e005c45f80450f221cc400b81431cda168c26c92e10f4d019e1718067008e01143c880170b9e1d7c45f84d901ca1e9a033c0450f221b8c00b804f00e606fc038814080230b742f8861700061954033846101ae0b4c12580ed002e01143c8815d05ce039c23e865107ee004406389e314ed031e62d80c681db118491040d785c601143c880030b9e035c503881d0ebd035e02287910b9e035c30981430ebd035e02287910006173c4089378819f236c1fb81fb2439031e2e7875f060a2e2c1988b2680cf195416e80670c2e031c06789f905c60b52067c047008a1e4400185cf019e1d7c3098165178d033e0338017008a1e4400185cf05c60e62063c0cf00ce01143c985cf26aa031a067c06702fe078205ac5cf0ebe02d45034071903a351c668406785ba0b8c0018811008a1e4c00b820d0bea033c03380d7086a000c038816281af173c164866c819f0b8c0018811008a1e4c2e780470cd903160b98108812317d403980911961030606089ef0a9e2732060c27d0182153c4e240c18742274c4e8898f13a902e6731837d1f0902a62f3859081270454529408f94ae351c5354069838605da02bd0ab0b561a2201ac59f051a08ca018c17b006a00c406b8072806302a4171855d094e00c426d83290be602a401a820d0c36176414185cd081a01143c887310f26173c20e8729163e19b2018c08f015200d410689110062157430d85d9094e17cc14185cd21fe2db490384d10832116c012806916ce015c1ec83ad0c3617cc3f2829b03c901a630d85f3003e079c0f280b907b500d601a8067011e244405482d70bea0ac4018403580ce023c05482d7008a1e6c38187910e620bbc5878b1116262c9458640318bea00c401a40678be6129c0a380a908ee1764141806916ce0b2c2af861b0b9a1034047817b008a1e4439880170126013c0338769019e03b40628d2b018242f4194918b212103b690a8e6d129e333c2a48cc0819f013c141855f0c3617642e6840d008a1e44398801709b60ca406085e1018a33cc20e8cc0818b4ae43ba846d018a333c4de40c58ad2329a060c0c1083a177406289fe80d3072c0ff40678bea10b40278045002e0b8c03380c10bba01a4062823f0f5d03166678cf3193501a60348a0a818328549598c9e80cf120c2af861b009e033c00b80c11596019c3168f8880cf119c03340c1809e005c060846b00cf01a403340c18bc2422a049c08f02f601cc0df8093018a02a416b80730be6129c0a380a90bb20a0c30d808f20fe157c2e691650bea030427d815305622b02060c0a905c605ec039918b0be6129c0a380a908ee176414181cb16ce186c04782cb0b9a005c2fa81e503de03042f9828316ce186c83f85cd058603b421682b1204d03b6230818924ce426a060d2151cda030410240938be6129c054828308ee176430d814700e6072c5b3851b037e023c83f85cd02f60b8c163811b1a56) (ReplayFast.packedGroup 6 0xac171816b04e605a43108049173228d487982730232261c51b82211081012601d848b1fb23c747ed83e1009100ee71b800103a2134402f815300ed0006028806f000238dc02f83ff010a00ec961405380a61f32042c6590261017e32c80c302022c82028c06f00a201dc000805f00de38dc26881d3000617a430b816280ef06cc1ca807880a3000400185e90c2e01440b181d302020aca037c00108560acc215806f164215cc6e98139000210ac0378b210ae6040a037c0010c2e000c2f48163085601e432c8495092202e403b82f505a62eac062806f0122251a03bc6170002196424a80b9000617a40b1842b00f20a04062806f8686017c1a4845f0ac20f5a021c5e90c2e01ba000ce15000617a430b8085046e010c0008179173a2dcc9618bbf00f202641fd816504560b6c16582c3175601dc0c483431852031204cc085046e243c000c0fd0001018e55e89bb153e2aac07c8a4e8003026406d80d9097202140218237000617a430b80bf0002018c2af80e10bb601e40d9812305060592070ce370bd2185c32c853304b60572031c0990972036405f808500021ea40848043046e17a430b8659021603840b4812d072a05740de827b0532499c004806314962a7c53e8a9c825b01e41b381b28213026404288830ac200048484099810a000c04c8109085601e406d8085046e000c01e849103264b0c20f8169025a34d451d89a913da10ec7648375205904b609980790bd2185c30282950012014c09180348213000c21580870042021400e841901b217a430b82e30285004e2b08012813308ac3e540858132021431b863b0472118422f8109121e11f496182f702d9042604286370c7608e406c80030bd2185c171816481c3176c03c85731c6e17a430b81b309ea13bc27d80e104b6028204cc495010b12e40428099014f0b744cc40998856495c30b8659001602ac4948343085617a432c8b3100f214cc4f38108810b12e45b9847d11ce03643f640018cb2010c0018e3702de01e408282e302ce14bc24580991652000421e918e800308341c783290266002400080531eb9010e31b8cae800304cc03c852f0012014c0968001010a010c053416f85c608dc1b5816d08fa000c2f4890f01b2185c0b2416d8a024b0a046cd4722ce06fc04640cf800600f202dc61100b500de01b80ce82cb00dc0b84163806e283a0aec0371111055e01b81b482ab00dc1e44147806e49620a1c037187504be01b812e828300dc1e6406f806e01ba09fc037109904f601b82a4826b00dc422412b806e20da092c0370545048e01b8504823700dc1f44115806e24e2085c0370db503de01b866681e700dc13840f1806e07ea077c0371bf903b601b8aea818f00dc89940c1806e0c8205cc037046902be01b863c814300dc2e640998bb605b2045c45b00790136045804d010d00f601e800880f70cbc03c405b8a92015a01eca51007a03bc53d403f806e02ba01ec2d702dd00de01b85d90c6a18c401e805103a23d240d68370807b00fc01e80371c2a18cc2ec86350bae18c402d838d010209041ed8c85104a031a02dc03d006e38542ec86350bae18c46da8c850102090201fcaed006d00f601e803701fa385431985d90c6a175c318812b0102112c15883db07d500f601b85d9007a01e401f837906e638246638e0a807f00f42ec85d7013100f601b812501da385a01dc3fb1bb100de01f8e150bb2175c05084df00b600f46948de11b8603cc89f910d0cee00dc1b586a90a6e381201bce150bb2140c03d8dab006e00ec6ad81351ad900f602d80a1007e00f405c8e1501e618c431a85d903a21bf40d0801f041a356c26f86330c52163c07880c105d603dc03d803b026a359c210815504de13d46bb40f78cee19fc88686df19ba09ac1228dbe818303c42eb86311c2a18d42ec81d10dfa068400f8d5b09be030433b910d19ba0ac400240f18bb2175c1b5853712e1030603d803b026a1f4205cc05b0c62385431a85d9007a074437e81a1047a175c05084df007e348c2c7858919ba35046a286c90a6e13d438c836b01ed016e02d918b035a3d2402f80370bb2074410680a1007e175c05c80c11a2a34c42c7858921420f0c6a08d45106613d469940c189be163c2c480c11c3a373c70f826f09ea386a060c4df027a19dc33c90a50d0a0bec8508d5f1ac613d46ac40b99c2a34a46aa8df9042a04f202dc0a1007e38542ec85b30b5e175c01e8d291b56370c02d85110172381410686bb0d52072425b80c11bf1016e70a803d1b5600fc6e18d2901e6175c05084df0bb214dc1b581de807b175c01f80a109be38542ec86350c6203c401e8d230b1e162466f8d411a8a1b2429b805b09ea1c641b5824101ef34cc63082fb0ff900f605085d7007e03c426f8e150bb218d431880f3007a163c2c48ddb1bba14dc02d84f506d609046e885030cee42946c582fb1baa1f646e7403d8142175c078803d09be176466f86c1221a1a1433b87ff06d61aa409f8537023604f43e48e1c81e3137c01f8d211b4a09bc2c785891b6236e427a8dba80b7028426f85d90bae14dc1b5803f1c2a016c6948dab1b8603cc0ef405b8a2e137c2c4805b1a4236946dd826f09ea36c202dc5d90bae016c64240b9814200fc2d985af0a1a144405c858f0bae176435d80151c2a18cc3188dab190a00441f588d107a2))) (q (q (ReplayFast.packedGroup 6 0x6fc8bc856a82570b8c16b82cd0c36047c09582810926197a095c11f02460b340888015007a02742e383250abe052c582873d09b50446091811f0261043e09580b705a6118c0918189092600f40888d9880e301c4059810f014d05260a78130828b065402941438ad201c203cc36d00f104f61ba807882770dec03c413986fa01e209bc35100f100f6228803c8263114c01e412d875a00f2092c4790079048e0af803c8243105401e411f88ba00f208dc317026d029616680a4823315442d3411782662a82087c5d30ce5042e2028a52808f011c2c9859f0949042603893390035041e2918078820b2afc51c8abd020e293a081cb4100890296145815a800b2cb4052400380060012080c00302a103f600181448073000c01c40fb80062b7a07cc0030ab503de001824881eb000c62e40ef80062b52076c00316c9038e0018b8c81c3000c4a640d98006047a069c0030981032e001934c818f000c98740c5800631f2061c003126d03060018c9c817f000c60240bd8006334a05cc003178102d60018c3e8167000c63440a980062e8a053c00318e102960018c1a8143000c63f409b8006271a04cc00313f9024600189d8811f000c5c3408d80062b4a042c00315cd020e0018b3c8103000c5af407580062dba039c003188901c60018c9080df000c609406580062ffa031c00313e1017e0018a6e80bb000c515405980062a9a02ac003169101460018ac28093000c57e40458006290a021c00313c900ee0018a5a806f000c54240358006284a018c003156d00b60018a048057000c60e40258cda1e8486d86ed0119007e09391f2803b000c0dd93210009006e0018ae2802f000c09d401591f200f2008c45f0235000e001801104ea2b942a48c6c8007000c00b90311569000e8a187930b9e000c1d4831a8007450c3c8860f00064acc40e92e480070054001804f22861e442e7801c8007000c0d78555021e28e2001c003008a1e442e7801b003b03a44e2401b815201143c885cf01d22ad200ac0450f2200ac2e780e915ad000e022878f20c61e4c01585f50b9e00d400d801d002a009455181a7007a000c00f402585a61184022878f20c600ac2b0810b003f2b6c2ee91a915ad0076015801b002e0b7456d903115ad006e01a8195006a118400d855f009e01cc0e6801f018e00742498570803b00f400d804f0752007200fc01b05a600d4230855f02161e140278073037e01143c886e30f26173c038866c803700c401a801b165e01cc00f8073037e2cbc02287910dc6023c0128003005a297a012c0450f22005c05a401f806a118402287930b9e00940af801e804b0b342218dac803700d402287910e86004400d8be1059a0a0c0128037235e0cec42580b300862db401d8afa8087157426d80650956029201dc31f073a00f430d90ff05fa36b40e784c7029e4cf488a8579053e04f42d88aab15de2d5201bc0310e45006e3c285cf008a1e4c33685551462006c5224035808a1e442e780e915a100b6022878f20c63e6402287970ce2005c52280e315c900ae00880450f2209d419b401f996e00f200ec011087205f2003c01d0c460b4400f82410102001a00fc623003a2414168861b0056262400f92a080570204136401d82a6001e17c83b8800b33640048bdd18fa003c65a4001800e12449618007085601e4024800115da0312000c5e9003a001c30280050b9210ac961804905c601e430b8083000219141a1834901de00d422f80fb00b2056484c86390312014a000c007003a020c16e8605000200140d8802d053a4b0c69e842b00922efc30b8659099209cc0158133006e30aa015c00900f200d4029894906de28b40938a36803b00145df92c3000617a430b8d3500760074262805e803b00142e4800708561c5c1a4805e800b001c21585e92586012417182dd177e00040018617008600ac00e80511a6a01e404180d304e632a44d4805500760ab400291c5001212b40a483e301ea091c02e88b480a3181414a80a102aa0bf486588fb0691007630b85e9000e10ac961804900f2000c062805100be0a540508087003a106202fc007085601e49618049018a0c1c69a4051800e10ac03c92c300920d5406240498bd2185c51d93231a6a0a54060402b80f2499c076932315ea310c0624007805638dc0038019062e0e0408b403b89ee055a003ce37007643cc00080030bd20b9c1718049258611f4003852f04e6239c0288b9904122d7407b405196c62174001803d0c262cb4518400780924b0c17187a905360b9c71b802b007643cc0008273071e01e46048bb908fa145c001803d0c26306404d88b5017e0b5424788e7021620fc266885d000d0126024864f02d90126327800121e600ac71b8517000600f430986590a5e3384467891708c221740318b2d08260142015c02b0f521964024845f00ee126414a805e809300ac32c804901860404590807680931ea40248565258600ac14a807700bf17a430b80c101090126015803b0f5243cc00080030c2e0124230800904e62dcc23e8077210e02140c9802124ce049448780bd0241012642e804880a329dc029875714fe032c53a4049805638dc28b90f30002000c01e861300ee421c053813300a6201c51a842914e900ae01580751c6d00ae71b803b21e60004001803d0cb203f40408aed22ea065c1b5852f020a) (ReplayFast.packedGroup 6 0x24c07091f28017175400280150c2e002c32b80f30036040c00a800d001500560028017002a032c0a2809300620e940284017812600c400e805e801f03b404980fc800b00ec00180310126003c00285d3003603a43d980e72351001600d861100ba01fc375800500de309c01d400580e6001403a85d326d1003e007800b010a006c5a58017001e024c02c85690c1e01b456290630dda1d54012889318821ed4323839d0b3e11940a482b6804b00f402f401d803e002200bc0370076024c3078032801f2d2c0068093002e003c01d40178036003400b8037010a01142b48046801b003402f4017800600ea007c6150049003603080268007003c006801705b6033c00180bf003a030200bc00f01c2003406786130caa000c0058017007e00d453c8055018e085a00bc00f01c200340678003002e02fc067801d81a200d200bc065162a00b2007c00d00060024060800b0caa185c079801d002d00360018009001e003400a8017802e007c05f400d8082000c05f8009001e049c0058983003e031c006819a801f0304001c5d5001600ac001800f005e00540278b7d00ca020c53b861526d100be01580e1026600bc04a400f8012049c02d801a8007002400180390aa2003a01cc02b0aa200e407091f300ca010616d819a80731544005801500ca18548f9891308ea04740df80770dda0104041402b805610cc01c800b08be2dca01cc039032a1954005861701e610cc23e8ddf11fa1dec0719014807310cc005845f01c204cc5b9803915da399a01cc13d027204ec7c08f8b02363df2015c0090056038401c927124ca1ce439986b700860b8c0314043819e184c0058175013e03ac1e080028073033c0168b1505c60192015c00b0caa185c079802b01de003c0ca80f314ee020c73286fb0dc600ac001806b0386351c032402b8aba03c447f400b80b2101401c808d0036002c001861d00fa0164067839f0c2a2b1419587410aca012a005c65500fa00ac30b800b008602a404091f28087185c32a800b00fa006c015804301f600ec2af8a8713be0332021c0cf073e01f430a802b0ace36443b982bb0ec2010c2cb80ac8073024403e802b0092023c01c91f2811f012400d899b00f90126047807d009218545a5936881230234048801b007601f40f98145036d02460a280cf00fa012458a81950121022e168811f015d01f6171805e809719542f8865101a64c4a006c08b027d001604280050006006c06280cb0ba21e843af90630df646a42f282ef14f1001601d80050136006c0658031012617543af87b30f421d5433690db0f061dc409486d1168a01f46788cab0b52167c0df804b065246a44e5926d00e6030c07d80d90a2e3644275826706220032049c549003502060598129013101de0e1803a80e3018c094806480db118c0158031023e184c0388b4b0f421d040368587003501c6231805880db118408f846300da028423380a680db154c5a58461023e184c31b80270c7601c403b8467016a299c0368a5280ef047c3098637004e18ec05c80bf00da29e2038c6130c3e1bac3d086ed00e2119c05a80d701260204107908280e302e453c803300a9009e16b80270062174c309803d26d200da035c0050376000a030c62b000a007201ec0050089009e09180270c36047c01e809d01aa037406f8be102220504242403d802a186c166811f015e0184249803c80c300540308005059a172c85e92f70402236a030c61b02820b3408f8027000a049401e81110b8e172c1ce812d07e60fdc85e801b002e432497b81ed022a03ec06c806b1ad6135c03a80730a2e1a82013c2cd025e0056013800585c6006c01d8015000a048c0a78097032a01845e4807280c301c4001854b000a048c3098758802b01c4001854b000a048c3098097032a1d6453c4005802a025c230807100060b340028561016e0624848921d023a0ca457a839d014a07b400d911b0ef21ccc5ea8030800b00543098097032a01c400185d101ea01840028b2d14ed001604b807101ea0054309819500061744198800480c3025c0ca800900e203d400a800305060b1c0f6801b093e01843bc877d0ece1ccc3818c2d00ee2f5453b858f05e101de01d812705de29da030c53f00c2050a035c0c50036000c07d80d900d60404456876301f2097a00ac09708c201c400182cd017a03d405581890162044400a803d073a2bd462185cb058e006c95481ed093e01dc88d84330ef20e5c3b38517097603e480f80e78bca0142058c097032a2f840c980e68157025c230819517c202c407b812501561f9207bc015007a04840a540e7824a1f9205ec10f012f0b3405e80f70ac204d432f830b012e039a07bc2d700e2000c07b80bd010a186c08482bf0256044493084868257006c1ce8d6b01f617cc0a39261076504260918e0c817b04c404280bd00e2000c00d8569021222ec0504109803601c4001849f0ba24cec053933b0c1e104c2f281090f661ddc3c587c311a902f60468071000604ac05e80850c1e174498140bd8256053c04280bd003504ae0a78085025604c69b38134825711a405991cb0e921ee400d81430c8d02f61cf914b253e02f2073c2d90322088c073812d022101c609582e305ae006c0278017059a01c42b482e3010901c601d855f00e20e7c2ea8611196e1e8486d87550a7a41cc2d481ed051a)) (q (ReplayFast.packedGroup 5 0xc16b8001128a004c2a8805723e6298a006c01902763dc2005cbeb0112021c7b880db004201e41b18f72800f000c3e0810d0006001400082d70f82001c00592330a2e0b74066801100f6003c37389af137e00344db401180061f040038005019a002c54e8011001a2aba008c003000a04cc58e800103a214947ad400f800201ec0b0811914e1002e0018b1d05ba001400089c115b62ac4307812900162b3455e8009074a49c42a38c5b002229a2005c0030002001458e89c1156204a416e8adb0c1e122c07f8abd16c60e92003c145000a20e4000400585ba0b5c00085d5001e0014004801d001610145f8800700ce2e545fc400b80060654002800f0012007430792310a2e00042ea8405153a001c58f8b95002e1f042978104800b002400080051802049c02d8c10800b000c00782d10cb600140058945009a08bc2028aa8800b000c30a92310a2e000400d8003000209f430a85d50cb6049c00287f522ce032404590db1861002e001800104fa196c558801f000a1fd4005400f832a00045578a6704fa003c4d38a7d19a9003e0ca80090006000455785d50cb6049c002800f22ce032404590db0a8e0c6a00ec0030c1e000432d8127000a1f4c02b800b8192002a00dc069080a2cfc0038c6a802f000400f810d155d004e0008ab114d249c455e400f8002003c4c18aae8003006c0018001003a005c009802314a60b745d289190f8202ea00ec0030026008c08540178006004c0118a53000210145cb401380060abc0018013026643cc2178145002e3dc40008bca802f000c009813321e610bc0a2800106862c7452b9101149e04dc7b940138006005c8794001800643cc0008013002f065421740138006293c000802314a6001c52c8013002e2be42b3891905ba2bfa00bc1130005004e001802314a6293c000822510ba296400980e90f664ce400b40138006008c32d8001026a2964148801302262dda009c2550ad20072003c0030cb6001c07940018006004c00089450006254c0118a5317762eb44f080a3002f0b745ef40018006000400981c714a90006000810d14a6003622f800c8003293400190f3002e000421740178ba6297452b8a4f145a1554307840f0b161a240a28a528027004c00b89b10006008c5298953149e028c00ec2dd14b9006e1578002802f000c00982af00062e9c0118a530f822ebc16e88e11769004e083801700f62932006c00302661cd4009800c802f000c879842f028a2964616876b0e6e108c52640159cbe04f47b9400f8052294a006c053145d002e2a3808a800b049c072814c800700ec0068005001601c4001800e800b0b5c002400d8016) (ReplayFast.packedGroup 2 0x42a48ab5000a2962000c981000600140008ab50c222cb2001c98111162cb400140058012039409386cd00b60012000c00114ed00160008a828007291c000c003055e0014029800300120b7400281170266001c91880010016397c00680148003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27818 : (runProg 6 (evenMask 217) (s27818,get4 s27818 0) p27818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h76 h80 h84 h90 h91 h95 h104 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u79 := (R u95 (R u80 (R u71 Z739 71) 80) 95)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s27818 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4088 u107 107),(R Z7628 u44 44),(R u1 Z4 1)⟩,⟨Z1060,(R Z5013 u106 106),Z1060,Z1060⟩,⟨(R u40 Z2041 40),(R Z5550 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3115,(R Z6519 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4276 u90 90) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1245 57),(R (R Z5122 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2449 u79 79) u107 107),Z5737,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3359,Z6762,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4618 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u80 Z1644 80),(R Z5225 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2655,(R Z5848 u117 117),Z2655,Z2655⟩,⟨Z3618,Z6895,Z3618,Z3618⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1847,(R (R Z5342 u90 90) u106 106),Z1847,Z1847⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6172,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,⟨Z3826,(R Z7154 u44 44),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4140 u20 20) u84 84),(R Z7729 u44 44),(R u65 Z23 65)⟩,⟨(R Z1102 u30 30),Z5045,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2161 u46 46),(R Z5612 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3195 126),Z6632,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z267,(R Z4387 u107 107),Z267,Z267⟩,⟨(R u91 Z1376 91),(R (R Z5141 u20 20) u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 Z2515 57),(R Z5761 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3428,Z6810,Z3428,Z3428⟩⟩,⟨⟨Z450,Z4671,Z450,Z450⟩,⟨(R u65 Z1700 65),(R Z5254 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2677 56),Z5974,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3668,(R Z6961 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z811,(R (R Z4875 u76 76) u107 107),Z811,Z811⟩,⟨Z1885,(R (R Z5369 u90 90) u117 117),Z1885,Z1885⟩,⟨(R u57 Z2942 57),Z6284,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3873,(R Z7250 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4170 u20 20) u84 84),(R Z7799 u44 44),(R u1 Z40 1)⟩,⟨Z1128,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1128,Z1128⟩,⟨(R Z2318 u46 46),Z5637,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3232 u64 64),Z6715,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z298,Z4506,Z298,Z298⟩,⟨(R u95 Z1485 95),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2585,(R (R Z5785 u106 106) u117 117),Z2585,Z2585⟩,⟨Z3500,Z6832,Z3500,Z3500⟩⟩,⟨⟨Z515,(R Z4734 u76 76),Z515,Z515⟩,⟨Z1757,(R Z5277 u107 107),Z1757,Z1757⟩,⟨Z2743,Z6022,Z2743,Z2743⟩,⟨Z3733,Z7016,Z3733,Z3733⟩⟩,⟨⟨Z873,(R (R Z4915 u20 20) u84 84),Z873,Z873⟩,⟨(R u40 Z1936 40),(R (R Z5388 u90 90) u107 107),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u121 Z2958 121),Z6404,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3907,(R Z7355 u28 28),Z3907,Z3907⟩⟩⟩,⟨⟨⟨Z87,(R Z4220 u107 107),Z87,Z87⟩,⟨(R u71 Z1174 71),(R (R Z5103 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2390 126),(R Z5710 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3317,Z6740,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),(R Z4562 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u91 Z1590 91) 95),(R (R Z5186 u20 20) u84 84),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨Z2619,(R (R Z5812 u107 107) u117 117),Z2619,Z2619⟩,⟨Z3563,Z6867,Z3563,Z3563⟩⟩,⟨⟨Z644,(R (R (R Z4760 u20 20) u76 76) u84 84),Z644,Z644⟩,⟨(R Z1813 u107 107),Z5297,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2818 126),Z6095,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3773,(R Z7097 u28 28),Z3773,Z3773⟩⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z4946 u90 90),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5408 u90 90) u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3021 57),Z6450,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4011 u76 76) u106 106),Z7571,(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4119,Z7640,(R u1 Z11 1)⟩,⟨(R Z1074 u117 117),(R Z5021 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5573 u117 117),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3119,(R Z6538 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4286 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1279 121),(R (R Z5127 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z5743 u117 117),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3380,Z6772,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z398 1),Z4627,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u80 Z1651 80),(R Z5231 u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2659,(R Z5859 u117 117),Z2659,Z2659⟩,⟨Z3633,Z6900,Z3633,Z3633⟩⟩,⟨⟨Z703,(R (R Z4828 u76 76) u106 106),Z703,Z703⟩,⟨Z1854,(R Z5351 u90 90),Z1854,Z1854⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6212,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨Z3833,(R Z7167 u44 44),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4148 u20 20) u84 84),(R Z7746 u28 28),(R u65 Z28 65)⟩,⟨Z1108,(R Z5053 u117 117),Z1108,Z1108⟩,⟨(R Z2212 u44 44),(R Z5617 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3200 126),Z6652,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z272,(R Z4407 u117 117),Z272,Z272⟩,⟨(R u95 (R u91 Z1384 91) 95),(R (R Z5147 u20 20) u84 84),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R u121 Z2541 121),(R Z5766 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3441,Z6815,Z3441,Z3441⟩⟩,⟨⟨Z459,Z4690,Z459,Z459⟩,⟨Z1712,Z5261,Z1712,Z1712⟩,⟨Z2694,Z5986,Z2694,Z2694⟩,⟨Z3690,(R Z6972 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4890 u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R (R Z5374 u90 90) u106 106),Z1895,Z1895⟩,⟨(R u57 Z2946 57),Z6356,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3877,(R Z7255 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7821,(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2334,(R Z5659 u117 117),Z2334,Z2334⟩,⟨(R u95 Z3246 95),Z6720,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4519 u107 107),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u126 Z1530 126),(R (R Z5170 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2592,(R (R Z5792 u107 107) u117 117),Z2592,Z2592⟩,⟨Z3506,(R Z6842 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z548,(R Z4744 u76 76),Z548,Z548⟩,⟨(R Z1762 u106 106),(R Z5283 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6030,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3739,Z7026,Z3739,Z3739⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4920 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1956,(R (R Z5393 u90 90) u117 117),Z1956,Z1956⟩,⟨(R u121 Z2962 121),(R Z6410 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3976 u76 76),(R Z7502 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4232,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1197 56),(R (R Z5109 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2404,(R Z5715 u106 106),Z2404,Z2404⟩,⟨Z3321,Z6745,Z3321,Z3321⟩⟩,⟨⟨Z334,(R Z4583 u106 106),Z334,Z334⟩,⟨(R u95 (R Z1603 u79 79) 95),(R Z5195 u90 90),(R u95 (R Z1603 u79 79) 95),(R u95 (R Z1603 u79 79) 95)⟩,⟨Z2632,Z5821,Z2632,Z2632⟩,⟨Z3569,(R Z6879 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1817 u107 107),(R Z5303 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2827 56),Z6120,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3780,(R Z7114 u44 44),Z3780,Z3780⟩⟩,⟨⟨(R u91 Z961 91),Z4968,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1992 7),(R (R Z5414 u90 90) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),Z6472,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4042 u76 76),(R Z7589 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4124 u20 20) u84 84),(R Z7689 u28 28),(R u1 Z15 1)⟩,⟨Z1079,(R (R Z5025 u107 107) u117 117),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5583 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6554 u28 28) u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1312 u28 28),(R (R Z5131 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u80 Z2487 80),Z5752,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3386,Z6793,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),Z4646,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),(R Z5237 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,Z5868,Z2663,Z2663⟩,⟨Z3644,Z6909,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z798 80),(R Z4843 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1864,(R (R Z5359 u90 90) u117 117),Z1864,Z1864⟩,⟨(R (R u56 Z2900 56) u64 64),Z6248,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3859,Z7203,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7751 u28 28),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5060 u20 20) u84 84),Z1118,Z1118⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5624 u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3204 126),Z6672,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z290,Z4427,Z290,Z290⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2556 u117 117),(R Z5773 u106 106),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3451,(R Z6819 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4718 u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1729,Z5266,Z1729,Z1729⟩,⟨(R (R Z2714 u84 84) u120 120),Z5998,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3708,(R Z6982 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1919,Z1919⟩,⟨(R u121 Z2950 121),Z6374,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3881,(R Z7274 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4184 u20 20) u84 84),Z7830,(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2344,(R Z5671 u106 106),Z2344,Z2344⟩,⟨Z3258,Z6725,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z316 7),Z4532,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 Z1542 126),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2602,(R (R Z5798 u107 107) u117 117),Z2602,Z2602⟩,⟨Z3528,(R Z6847 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z609,(R (R (R Z4751 u20 20) u76 76) u84 84),Z609,Z609⟩,⟨Z1773,Z5287,Z1773,Z1773⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6052,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3753,Z7046,Z3753,Z3753⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4927 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1971 u104 104),(R Z5398 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6422,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z3984 u76 76),(R Z7518 u44 44),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5114 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2422,(R Z5723 u107 107),Z2422,Z2422⟩,⟨Z3335,Z6751,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z340 7),(R Z4588 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R Z5199 u90 90) u107 107),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2643,(R Z5828 u117 117),Z2643,Z2643⟩,⟨Z3593,Z6885,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4772 u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1822,(R (R Z5331 u90 90) u107 107),Z1822,Z1822⟩,⟨Z2836,(R Z6130 u28 28),Z2836,Z2836⟩,⟨Z3786,(R Z7129 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z1030,Z4977,Z1030,Z1030⟩,⟨(R u7 Z1997 7),(R Z5532 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6493 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,⟨Z4055,(R Z7594 u28 28),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4134 u20 20) u84 84),(R Z7696 u28 28),(R u65 Z19 65)⟩,⟨Z1095,Z5030,Z1095,Z1095⟩,⟨(R (R Z2131 u106 106) u107 107),Z5597,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4371,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1370 91),(R (R Z5136 u20 20) u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2501 u104 104),(R (R Z5756 u106 106) u107 107),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3422,Z6798,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),(R Z4658 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),Z5246,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2667 56),Z5958,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3651,Z6920,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4866 u76 76) u106 106),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R Z1869 u104 104),(R Z5365 u90 90),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2938 57),Z6268,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3863,Z7220,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4165 u20 20) u84 84),(R (R Z7764 u28 28) u44 44),(R u1 Z36 1)⟩,⟨Z1124,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1124,Z1124⟩,⟨Z2295,Z5631,Z2295,Z2295⟩,⟨(R u126 Z3208 126),Z6710,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z294,(R Z4474 u106 106),Z294,Z294⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R (R Z5156 u20 20) u84 84) u106 106),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2579,(R (R Z5779 u106 106) u117 117),Z2579,Z2579⟩,⟨Z3489,(R Z6825 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4730,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1744,(R Z5271 u106 106),Z1744,Z1744⟩,⟨Z2722,Z6008,Z2722,Z2722⟩,⟨Z3715,(R Z6994 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u117 117),(R (R Z5383 u90 90) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),Z6394,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3885,(R Z7287 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4199,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2377 126),(R Z5694 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3302 126),Z6734,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4551,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 Z1581 95),(R (R Z5181 u20 20) u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2610,(R Z5805 u107 107),Z2610,Z2610⟩,⟨Z3545,Z6861,Z3545,Z3545⟩⟩,⟨⟨Z625,(R (R (R Z4756 u20 20) u76 76) u84 84),Z625,Z625⟩,⟨Z1790,Z5292,Z1790,Z1790⟩,⟨(R u62 Z2790 62),Z6074,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3759,Z7084,Z3759,Z3759⟩⟩,⟨⟨Z917,Z4935,Z917,Z917⟩,⟨Z1975,(R Z5403 u90 90),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6440,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4000 u76 76),(R Z7542 u44 44),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4271 u90 90),Z163,Z163⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2429,Z5730,Z2429,Z2429⟩,⟨Z3352,Z6757,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4598 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u95 (R u80 Z1638 80) 95),(R Z5203 u90 90),(R u95 (R u80 Z1638 80) 95),(R u95 (R u80 Z1638 80) 95)⟩,⟨Z2647,(R Z5839 u117 117),Z2647,Z2647⟩,⟨Z3613,Z6890,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4780 u76 76) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u40 Z1830 40),(R (R Z5336 u90 90) u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6162,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3805,Z7145,Z3805,Z3805⟩⟩,⟨⟨Z1046,Z5006,Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R (R Z5542 u106 106) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6502,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨Z4079,(R Z7614 u44 44),Z4079,Z4079⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4095,(R Z7633 u28 28),(R u1 Z5 1)⟩,⟨Z1070,(R (R Z5017 u106 106) u117 117),Z1070,Z1070⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5551 u107 107),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3116,Z6524,Z3116,Z3116⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4278 u90 90) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2450 u79 79) u107 107),Z5738,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3372,Z6766,Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4619 u107 107),Z387,Z387⟩,⟨(R u80 Z1646 80),(R Z5226 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2656,(R Z5849 u117 117),Z2656,Z2656⟩,⟨Z3619,(R Z6897 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4797 u76 76) u90 90),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1848,(R Z5345 u90 90),Z1848,Z1848⟩,⟨(R u56 Z2882 56),Z6188,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3827,Z7155,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4142 u20 20) u84 84),(R Z7741 u28 28),(R u65 Z25 65)⟩,⟨Z1103,(R Z5047 u117 117),Z1103,Z1103⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5613 u106 106) u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3197 126),Z6644,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z268,Z4391,Z268,Z268⟩,⟨(R u91 Z1377 91),(R (R Z5142 u20 20) u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 Z2518 57),(R Z5762 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3430,Z6811,Z3430,Z3430⟩⟩,⟨⟨Z452,(R Z4678 u117 117),Z452,Z452⟩,⟨(R u65 Z1701 65),Z5257,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2678 56),Z5978,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3670,Z6964,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R Z4876 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5371 u90 90),Z1888,Z1888⟩,⟨(R u57 Z2943 57),Z6292,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3874,(R Z7251 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4171 u20 20) u84 84),Z7801,(R u1 Z41 1)⟩,⟨Z1129,(R (R Z5071 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z2319 u46 46),(R Z5649 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6717,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4508,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u95 Z1487 95),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2586,(R Z5788 u106 106),Z2586,Z2586⟩,⟨Z3501,(R Z6835 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R Z517 u27 27),(R Z4738 u76 76),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1759 u106 106),(R Z5278 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2744,Z6024,Z2744,Z2744⟩,⟨Z3735,(R Z7018 u44 44),Z3735,Z3735⟩⟩,⟨⟨Z882,(R (R Z4916 u20 20) u84 84),Z882,Z882⟩,⟨(R u40 Z1937 40),(R (R Z5389 u90 90) u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2959 121),Z6406,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3931,(R Z7359 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z88,Z4223,Z88,Z88⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u126 Z2394 126),(R Z5711 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3318,Z6741,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),(R Z4567 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u91 Z1592 91) 95),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2620,(R (R Z5813 u107 107) u117 117),Z2620,Z2620⟩,⟨Z3564,Z6868,Z3564,Z3564⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1814,(R Z5299 u117 117),Z1814,Z1814⟩,⟨(R (R Z2821 u117 117) u120 120),Z6098,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3775,Z7100,Z3775,Z3775⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4948 u90 90) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5410 u90 90),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3029 57),Z6452,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4012 u76 76) u106 106),Z7577,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4121 u20 20) u84 84),Z7641,(R u1 Z12 1)⟩,⟨(R Z1075 u117 117),(R Z5022 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 Z2052 40),(R Z5577 u117 117),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3120,(R Z6542 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4288 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1280 121),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z5745,Z2454,Z2454⟩,⟨Z3382,Z6773,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R Z4635 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1652 80),Z5233,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2660,Z5862,Z2660,Z2660⟩,⟨Z3635,Z6903,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z716 7),(R Z4836 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1858,(R (R Z5353 u90 90) u106 106),Z1858,Z1858⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6224,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,⟨Z3835,(R Z7168 u44 44),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7747 u28 28),(R u65 Z29 65)⟩,⟨Z1109,Z5056,Z1109,Z1109⟩,⟨Z2285,(R Z5618 u107 107),Z2285,Z2285⟩,⟨(R u126 Z3201 126),Z6664,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z287,Z4415,Z287,Z287⟩,⟨(R u95 (R u91 Z1386 91) 95),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R u121 Z2542 121),(R Z5767 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3443,Z6816,Z3443,Z3443⟩⟩,⟨⟨Z461,Z4691,Z461,Z461⟩,⟨Z1718,Z5262,Z1718,Z1718⟩,⟨Z2695,Z5988,Z2695,Z2695⟩,⟨Z3691,Z6976,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),(R Z4892 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R (R Z5375 u90 90) u106 106),Z1898,Z1898⟩,⟨(R u57 Z2947 57),Z6358,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3878,(R Z7256 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7822,(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,Z5662,Z2336,Z2336⟩,⟨(R u95 Z3247 95),(R Z6721 u28 28),(R u95 Z3247 95),(R u95 Z3247 95)⟩⟩,⟨⟨(R u7 Z312 7),Z4523,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u126 Z1535 126),(R (R Z5171 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2596,(R Z5794 u107 107),Z2596,Z2596⟩,⟨Z3517,(R (R Z6844 u28 28) u44 44),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4747 u76 76) u117 117),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R Z1763 u106 106),(R Z5284 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2777 62),Z6032,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3741,(R Z7033 u44 44),Z3741,Z3741⟩⟩,⟨⟨Z897,(R Z4921 u90 90),Z897,Z897⟩,⟨Z1957,(R Z5395 u90 90),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6411 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7508 u44 44),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4236,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z5110 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2407,(R Z5716 u106 106),Z2407,Z2407⟩,⟨Z3322,Z6746,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R Z4584 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1606,(R Z5196 u90 90),Z1606,Z1606⟩,⟨Z2635,Z5822,Z2635,Z2635⟩,⟨Z3570,Z6881,Z3570,Z3570⟩⟩,⟨⟨Z652,(R (R (R Z4766 u20 20) u76 76) u84 84),Z652,Z652⟩,⟨Z1818,(R Z5308 u117 117),Z1818,Z1818⟩,⟨(R u56 Z2828 56),Z6124,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3782,(R Z7118 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z966 u84 84),(R Z4970 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5417 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z6484,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4043 u76 76),(R Z7590 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7690 u28 28),(R u1 Z16 1)⟩,⟨Z1082,(R Z5027 u107 107),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5586,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6555 u28 28) u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5132 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u80 Z2490 80),(R (R Z5753 u106 106) u107 107),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3388,Z6794,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),Z4651,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1669 1),(R Z5238 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2664,(R Z5871 u117 117),Z2664,Z2664⟩,⟨Z3645,Z6910,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z799 80),(R Z4852 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1865 u104 104),(R Z5362 u90 90),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2933 57),Z6252,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3860,Z7204,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4160 u20 20) u84 84),(R Z7752 u28 28),(R u65 Z33 65)⟩,⟨Z1119,(R (R Z5061 u20 20) u84 84),Z1119,Z1119⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5625,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3205 126),(R Z6698 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z291,(R Z4432 u106 106),Z291,Z291⟩,⟨Z1447,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1447,Z1447⟩,⟨Z2560,(R (R Z5775 u106 106) u117 117),Z2560,Z2560⟩,⟨Z3454,Z6821,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4719 u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1734,(R (R Z5268 u106 106) u107 107),Z1734,Z1734⟩,⟨(R (R Z2715 u84 84) u120 120),Z6002,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3710,(R Z6988 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4907 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u117 117),(R (R Z5380 u90 90) u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),Z6380,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3882,Z7276,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4186 u20 20) u84 84),Z7832,(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2345,(R (R Z5676 u107 107) u117 117),Z2345,Z2345⟩,⟨(R u126 Z3291 126),(R Z6727 u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4539 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 Z1546 126),(R (R Z5176 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2605,(R Z5800 u107 107),Z2605,Z2605⟩,⟨Z3530,Z6856,Z3530,Z3530⟩⟩,⟨⟨Z612,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z612,Z612⟩,⟨Z1779,(R Z5288 u117 117),Z1779,Z1779⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6056,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3756,Z7051,Z3756,Z3756⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4928 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1972 u104 104),(R (R Z5399 u90 90) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6424,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7520,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5115 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2425,(R Z5724 u107 107),Z2425,Z2425⟩,⟨Z3337,Z6752,Z3337,Z3337⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4590 u107 107),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5200 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2644,Z5831,Z2644,Z2644⟩,⟨Z3594,Z6887,Z3594,Z3594⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4774 u76 76) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u40 Z1824 40),(R Z5332 u90 90),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2868,(R Z6131 u28 28),Z2868,Z2868⟩,⟨Z3789,(R Z7130 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z1032,(R Z4981 u106 106),Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z5533 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6494 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,⟨(R Z4059 u90 90),(R Z7595 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4135 u20 20) u84 84),(R Z7708 u44 44),(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),Z5035,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2145,Z5606,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6602,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4379,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R (R Z5137 u20 20) u84 84),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z2507,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2507,Z2507⟩,⟨Z3424,Z6799,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),(R Z4659 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),Z5247,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z5960,Z2668,Z2668⟩,⟨Z3661,Z6926,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z4867 u76 76) u106 106),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R Z1870 u104 104),(R Z5366 u90 90),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2939 57),Z6269,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3864,Z7227,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4166 u20 20) u84 84),(R Z7766 u28 28),(R u1 Z37 1)⟩,⟨Z1125,(R (R Z5065 u20 20) u84 84),Z1125,Z1125⟩,⟨Z2310,Z5633,Z2310,Z2310⟩,⟨(R u126 Z3209 126),Z6712,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z295,(R Z4478 u107 107),Z295,Z295⟩,⟨(R Z1472 u30 30),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2581,(R Z5781 u106 106),Z2581,Z2581⟩,⟨Z3491,Z6826,Z3491,Z3491⟩⟩,⟨⟨Z493,Z4731,Z493,Z493⟩,⟨Z1750,(R (R Z5273 u106 106) u117 117),Z1750,Z1750⟩,⟨Z2735,(R Z6014 u44 44),Z2735,Z2735⟩,⟨Z3716,(R Z6995 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R (R Z5384 u90 90) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z6398,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3886,(R Z7322 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4203,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u126 Z2382 126),(R Z5698 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3303 126),Z6735,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4554 u106 106) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 Z1583 95),(R (R Z5182 u20 20) u84 84),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2611,(R Z5806 u107 107),Z2611,Z2611⟩,⟨Z3546,Z6863,Z3546,Z3546⟩⟩,⟨⟨Z631,(R (R (R Z4757 u20 20) u76 76) u84 84),Z631,Z631⟩,⟨Z1791,Z5293,Z1791,Z1791⟩,⟨(R u62 Z2792 62),Z6076,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3760,(R Z7085 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z4936,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1976 u104 104),(R (R Z5404 u90 90) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3018,Z6442,Z3018,Z3018⟩,⟨(R Z4002 u76 76),(R Z7548 u44 44),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4272 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1235,(R (R Z5119 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2430,Z5731,Z2430,Z2430⟩,⟨Z3353,Z6758,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4606 u107 107) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 (R u80 Z1640 80) 95),(R (R Z5204 u90 90) u117 117),(R u95 (R u80 Z1640 80) 95),(R u95 (R u80 Z1640 80) 95)⟩,⟨Z2649,Z5841,Z2649,Z2649⟩,⟨Z3615,(R Z6891 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u80 Z681 80),(R Z4782 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u40 Z1831 40),(R Z5338 u90 90),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6164,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3806,Z7146,Z3806,Z3806⟩⟩,⟨⟨Z1047,(R Z5008 u117 117),Z1047,Z1047⟩,⟨(R u71 Z2022 71),(R Z5545 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6508,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R Z4083 u106 106),Z7616,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4107 u117 117),Z7636,(R u1 Z6 1)⟩,⟨(R Z1072 u117 117),(R Z5019 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5557 u107 107),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3117,Z6526,Z3117,Z3117⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4279 u90 90) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5125 u20 20) u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2451 u79 79),(R Z5739 u117 117),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3373,Z6767,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),Z4622,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u80 Z1649 80),Z5227,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2657,Z5852,Z2657,Z2657⟩,⟨Z3620,Z6898,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4798 u76 76) u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1852,(R (R Z5348 u90 90) u117 117),Z1852,Z1852⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6192,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,⟨Z3829,Z7156,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4144 u20 20) u84 84),(R Z7742 u28 28),(R u65 Z26 65)⟩,⟨Z1105,Z5050,Z1105,Z1105⟩,⟨Z2207,(R Z5615 u106 106),Z2207,Z2207⟩,⟨(R u126 Z3198 126),Z6646,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z269,Z4392,Z269,Z269⟩,⟨(R u95 (R u91 Z1379 91) 95),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2530,(R Z5763 u106 106),Z2530,Z2530⟩,⟨Z3433,Z6812,Z3433,Z3433⟩⟩,⟨⟨Z453,(R Z4679 u117 117),Z453,Z453⟩,⟨(R u65 Z1703 65),(R Z5258 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z5980,Z2680,Z2680⟩,⟨Z3677,Z6965,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z819 1),(R Z4882 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1893,(R Z5372 u90 90),Z1893,Z1893⟩,⟨(R u57 Z2944 57),Z6350,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3875,(R (R Z7253 u28 28) u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4172 u20 20) u84 84),Z7806,(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R (R Z5072 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2320 u46 46),Z5652,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6718,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4515 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1490,(R (R Z5167 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2589,(R Z5789 u107 107),Z2589,Z2589⟩,⟨Z3503,(R Z6840 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z519 u27 27),(R Z4739 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1760 u106 106),(R Z5279 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2745,Z6026,Z2745,Z2745⟩,⟨Z3737,Z7020,Z3737,Z3737⟩⟩,⟨⟨Z883,(R (R (R Z4917 u20 20) u84 84) u117 117),Z883,Z883⟩,⟨(R Z1949 u46 46),(R Z5390 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2960 121),Z6408,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z3939 u107 107),(R Z7360 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4227,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R (R Z5107 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2401,(R Z5712 u106 106),Z2401,Z2401⟩,⟨Z3319,Z6742,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4575 u106 106) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 Z1594 95),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2623,(R Z5816 u107 107),Z2623,Z2623⟩,⟨Z3566,Z6871,Z3566,Z3566⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1815 u107 107),Z5301,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,Z6100,Z2825,Z2825⟩,⟨Z3776,Z7107,Z3776,Z3776⟩⟩,⟨⟨(R u91 Z954 91),(R Z4950 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5411 u90 90),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3030 57),(R Z6456 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7578 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4122 u20 20) u84 84),(R Z7650 u28 28),(R u1 Z13 1)⟩,⟨Z1076,(R Z5023 u107 107),Z1076,Z1076⟩,⟨Z2083,Z5580,Z2083,Z2083⟩,⟨Z3124,(R Z6544 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z194,(R Z4291 u90 90),Z194,Z194⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z5748 u117 117),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3384,(R Z6775 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),Z4643,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,Z5235,Z1659,Z1659⟩,⟨Z2661,(R Z5864 u117 117),Z2661,Z2661⟩,⟨Z3641,Z6905,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z720 7),(R Z4838 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1859,(R Z5355 u90 90),Z1859,Z1859⟩,⟨(R u56 Z2891 56),Z6232,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3854,Z7170,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7748 u28 28),(R u65 Z30 65)⟩,⟨Z1112,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1112,Z1112⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5621 u107 107) u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3202 126),Z6666,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z288,Z4416,Z288,Z288⟩,⟨(R u91 Z1391 91),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2547 121),(R (R Z5770 u106 106) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3445,Z6817,Z3445,Z3445⟩⟩,⟨⟨Z462,(R Z4715 u117 117),Z462,Z462⟩,⟨Z1723,Z5263,Z1723,Z1723⟩,⟨Z2700,(R Z5990 u28 28),Z2700,Z2700⟩,⟨Z3696,(R Z6978 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4900 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,(R (R Z5376 u90 90) u106 106),Z1899,Z1899⟩,⟨(R u57 Z2948 57),Z6360,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3879,Z7266,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4182 u20 20) u84 84),(R Z7828 u44 44),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2339,(R (R Z5663 u106 106) u107 107),Z2339,Z2339⟩,⟨(R u95 Z3256 95),Z6723,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u7 Z314 7),Z4527,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u126 Z1536 126),(R (R Z5172 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2598,(R Z5796 u107 107),Z2598,Z2598⟩,⟨Z3524,(R Z6845 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4749 u76 76),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1764 u106 106),Z5285,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 Z2780 62),Z6046,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3750,Z7034,Z3750,Z3750⟩⟩,⟨⟨Z909,Z4923,Z909,Z909⟩,⟨Z1968,(R Z5396 u90 90),Z1968,Z1968⟩,⟨(R u121 Z2964 121),(R Z6412 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),Z7510,(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4240 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1210,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1210,Z1210⟩,⟨Z2413,(R Z5718 u107 107),Z2413,Z2413⟩,⟨Z3325,Z6747,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z337 7),(R Z4586 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5197 u90 90),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2640,(R Z5824 u117 117),Z2640,Z2640⟩,⟨Z3589,Z6882,Z3589,Z3589⟩⟩,⟨⟨Z657,(R (R (R Z4767 u20 20) u76 76) u84 84),Z657,Z657⟩,⟨(R u40 Z1819 40),(R Z5309 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 Z2830 56),Z6126,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3783,Z7121,Z3783,Z3783⟩⟩,⟨⟨Z1023,Z4973,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5517 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6486,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,⟨(R Z4046 u76 76),(R Z7591 u28 28),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7693 u28 28) u44 44),(R u1 Z17 1)⟩,⟨Z1088,(R Z5028 u107 107),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z5587,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6560 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4310 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 (R u91 Z1368 91) 95),(R (R Z5133 u20 20) u84 84),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨(R u80 Z2493 80),(R (R Z5754 u106 106) u107 107),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3390,Z6795,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),Z4652,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),Z5241,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z5954,Z2665,Z2665⟩,⟨Z3647,Z6911,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4860 u76 76) u106 106),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1866 u104 104),(R (R Z5363 u90 90) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2935 57),(R Z6256 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3861,Z7208,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4162 u20 20) u84 84),(R Z7753 u28 28),(R u65 Z34 65)⟩,⟨Z1121,(R (R Z5062 u20 20) u84 84),Z1121,Z1121⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5628 u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3206 126),(R Z6700 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z292,Z4447,Z292,Z292⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2573,(R Z5777 u106 106),Z2573,Z2573⟩,⟨Z3456,Z6822,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4720 u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1735,(R Z5269 u106 106),Z1735,Z1735⟩,⟨(R (R Z2717 u84 84) u120 120),Z6004,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3712,Z6990,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4909 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u117 117),(R (R Z5381 u90 90) u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6386 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3883,(R Z7279 u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4191 u90 90),Z7840,(R u65 Z66 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2346,(R Z5683 u117 117),Z2346,Z2346⟩,⟨(R u126 Z3293 126),Z6729,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1547 u90 90),(R (R Z5178 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2607,(R Z5801 u107 107),Z2607,Z2607⟩,⟨Z3531,Z6857,Z3531,Z3531⟩⟩,⟨⟨Z615,(R (R (R Z4754 u20 20) u76 76) u84 84),Z615,Z615⟩,⟨Z1787,Z5290,Z1787,Z1787⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6058,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3757,Z7061,Z3757,Z3757⟩⟩,⟨⟨(R Z915 u90 90),Z4932,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1973 u104 104),(R Z5401 u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6426,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z3995 u76 76),(R Z7524 u28 28),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R Z4266 u90 90),Z159,Z159⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5116 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2426,Z5727,Z2426,Z2426⟩,⟨Z3341,(R Z6754 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4591 u107 107),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u95 (R u80 Z1635 80) 95),(R Z5201 u90 90),(R u95 (R u80 Z1635 80) 95),(R u95 (R u80 Z1635 80) 95)⟩,⟨Z2645,(R Z5833 u117 117),Z2645,Z2645⟩,⟨Z3595,Z6888,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4777 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u40 Z1825 40),(R Z5334 u90 90),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2869,(R Z6132 u28 28),Z2869,Z2869⟩,⟨Z3801,(R (R Z7133 u28 28) u44 44),Z3801,Z3801⟩⟩,⟨⟨Z1038,Z4989,Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R Z5538 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z6495 u28 28),Z3071,Z3071⟩,⟨(R Z4060 u90 90),(R Z7596 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4136 u20 20) u84 84),(R Z7714 u44 44),(R u65 Z21 65)⟩,⟨(R Z1100 u30 30),Z5041,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5609 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 Z3181 62),Z6622,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4383 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R u57 Z2509 57),(R (R Z5759 u106 106) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3425,(R Z6802 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z440,Z4668,Z440,Z440⟩,⟨(R u65 Z1695 65),(R Z5249 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2671 56),Z5964,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3663,(R Z6955 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z4868 u76 76) u107 107),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1871,(R Z5367 u90 90),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6271,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3866,(R Z7238 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4167 u20 20) u84 84),(R Z7767 u28 28),(R u1 Z38 1)⟩,⟨Z1126,(R (R Z5067 u20 20) u84 84),Z1126,Z1126⟩,⟨Z2313,(R Z5634 u117 117),Z2313,Z2313⟩,⟨(R u126 Z3210 126),Z6713,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z296,Z4490,Z296,Z296⟩,⟨(R u95 Z1475 95),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2582,(R Z5782 u106 106),Z2582,Z2582⟩,⟨Z3495,Z6827,Z3495,Z3495⟩⟩,⟨⟨Z500,Z4732,Z500,Z500⟩,⟨Z1751,(R Z5275 u106 106),Z1751,Z1751⟩,⟨Z2740,(R Z6016 u44 44),Z2740,Z2740⟩,⟨Z3719,(R Z6999 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z859,(R (R Z4913 u20 20) u84 84),Z859,Z859⟩,⟨(R u40 Z1925 40),(R (R Z5385 u90 90) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2956 121),Z6400,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3895 u76 76),Z7325,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2384 126),Z5701,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3306 126),Z6737,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4555 u106 106) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u95 (R u91 Z1586 91) 95),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2612,(R Z5809 u107 107),Z2612,Z2612⟩,⟨Z3547,(R Z6865 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z632,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z632,Z632⟩,⟨Z1794,(R Z5294 u117 117),Z1794,Z1794⟩,⟨(R u126 Z2815 126),Z6080,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3762,(R Z7091 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R Z940 u20 20),(R Z4940 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R Z5406 u90 90),Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6446,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4007 u76 76),(R Z7562 u44 44),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4274 u90 90) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u57 Z1242 57),(R (R Z5120 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2435,(R Z5734 u117 117),Z2435,Z2435⟩,⟨Z3355,(R Z6760 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4614 u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u95 (R u80 Z1642 80) 95),(R Z5206 u90 90),(R u95 (R u80 Z1642 80) 95),(R u95 (R u80 Z1642 80) 95)⟩,⟨Z2651,(R Z5843 u117 117),Z2651,Z2651⟩,⟨Z3616,Z6893,Z3616,Z3616⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4787 u76 76) u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u40 Z1837 40),(R Z5340 u90 90),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6166,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3809,(R Z7148 u44 44),Z3809,Z3809⟩⟩,⟨⟨Z1049,Z5010,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R (R Z5547 u106 106) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6512,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨(R Z4084 u106 106),Z7617,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R Z7639 u44 44),(R u1 Z7 1)⟩,⟨(R Z1073 u117 117),(R Z5020 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5562 u117 117),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3118,Z6532,Z3118,Z3118⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4283 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5126 u20 20) u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2452 u79 79) u107 107),Z5741,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3375,(R Z6769 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),Z4623,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1650,Z5229,Z1650,Z1650⟩,⟨Z2658,(R Z5858 u117 117),Z2658,Z2658⟩,⟨Z3632,Z6899,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4822 u76 76) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1853,(R Z5350 u90 90),Z1853,Z1853⟩,⟨(R u56 Z2885 56),(R Z6196 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3830,(R Z7159 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4147 u20 20) u84 84),(R (R Z7744 u28 28) u44 44),(R u65 Z27 65)⟩,⟨Z1107,(R Z5052 u117 117),Z1107,Z1107⟩,⟨(R Z2210 u44 44),(R Z5616 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3199 126),Z6650,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z270,Z4399,Z270,Z270⟩,⟨(R u91 Z1381 91),(R (R Z5146 u20 20) u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2535 121),(R (R Z5764 u106 106) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3437,(R Z6814 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z456,Z4688,Z456,Z456⟩,⟨(R u65 Z1704 65),Z5260,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2683 56),Z5984,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3689,(R Z6967 u44 44),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z821 1),(R Z4888 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1894,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6352,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3876,(R Z7254 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7815,(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2332,Z5658,Z2332,Z2332⟩,⟨(R (R Z3235 u31 31) u64 64),Z6719,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4518 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1498,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1498,Z1498⟩,⟨Z2590,(R Z5790 u107 107),Z2590,Z2590⟩,⟨Z3505,(R Z6841 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4743 u76 76),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1761,(R (R Z5281 u107 107) u117 117),Z1761,Z1761⟩,⟨Z2772,Z6028,Z2772,Z2772⟩,⟨Z3738,(R Z7023 u44 44),Z3738,Z3738⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4919 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1955,(R Z5391 u90 90),Z1955,Z1955⟩,⟨(R u121 Z2961 121),(R Z6409 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3975 u76 76),(R Z7491 u28 28),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1191 56),(R (R Z5108 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2402,(R (R Z5713 u106 106) u117 117),Z2402,Z2402⟩,⟨Z3320,(R Z6744 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4582 u106 106),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u95 (R u91 Z1597 91) 95),(R (R Z5192 u20 20) u84 84),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨Z2630,(R Z5819 u117 117),Z2630,Z2630⟩,⟨Z3568,(R Z6878 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1816 u107 107),Z5302,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2826 56),Z6118,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3778,Z7111,Z3778,Z3778⟩⟩,⟨⟨(R u91 Z958 91),(R Z4951 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1990 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6468,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4019 u76 76),Z7581,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4123 u20 20) u84 84),Z7672,(R u1 Z14 1)⟩,⟨Z1077,(R Z5024 u107 107),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z5582 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5130 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u80 Z2484 80),(R Z5749 u117 117),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3385,Z6778,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),Z4644,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),Z5236,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z5865 u117 117),Z2662,Z2662⟩,⟨Z3642,Z6906,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z723 7),(R Z4842 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1860,(R Z5357 u90 90),Z1860,Z1860⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6244,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨Z3858,(R Z7178 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z7750 u28 28) u44 44),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z5059 u20 20) u84 84),Z1114,Z1114⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5623 u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3203 126),Z6670,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z289,Z4419,Z289,Z289⟩,⟨(R u91 Z1427 91),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2548 121),(R Z5772 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3449,Z6818,Z3449,Z3449⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4716 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1726,(R Z5264 u117 117),Z1726,Z1726⟩,⟨Z2706,(R Z5992 u28 28),Z2706,Z2706⟩,⟨Z3707,Z6980,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4904 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,(R (R Z5377 u90 90) u106 106),Z1902,Z1902⟩,⟨(R u121 Z2949 121),Z6370,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3880,Z7270,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4183 u20 20) u84 84),(R Z7829 u44 44),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2342,(R Z5666 u106 106),Z2342,Z2342⟩,⟨(R u95 Z3257 95),Z6724,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u7 Z315 7),Z4531,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 Z1541 126),(R (R Z5173 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2599,(R Z5797 u107 107),Z2599,Z2599⟩,⟨Z3527,(R Z6846 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z599,(R Z4750 u76 76),Z599,Z599⟩,⟨Z1765,Z5286,Z1765,Z1765⟩,⟨(R u62 Z2781 62),Z6048,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3752,(R Z7043 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4924,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1969,(R Z5397 u90 90),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6418,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z3983 u76 76),(R Z7512 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4251,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1222,(R (R Z5113 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2417,(R (R Z5721 u107 107) u117 117),Z2417,Z2417⟩,⟨Z3326,Z6748,Z3326,Z3326⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4587 u106 106),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R (R Z5198 u90 90) u106 106),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2642,Z5827,Z2642,Z2642⟩,⟨Z3591,Z6884,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4768 u76 76) u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1821,Z5312,Z1821,Z1821⟩,⟨(R u56 Z2832 56),Z6128,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3784,Z7126,Z3784,Z3784⟩⟩,⟨⟨Z1027,(R Z4975 u117 117),Z1027,Z1027⟩,⟨(R u7 Z1996 7),Z5521,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z6492,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4052 u20 20) u84 84),(R (R Z7593 u28 28) u44 44),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7695 u28 28),(R u1 Z18 1)⟩,⟨Z1092,Z5029,Z1092,Z1092⟩,⟨(R u121 Z2128 121),(R Z5589 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6562 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1369 91),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u80 Z2499 80),(R (R Z5755 u106 106) u107 107),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3415,(R Z6796 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z428 65),Z4654,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R Z5243 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z5956,Z2666,Z2666⟩,⟨Z3649,Z6915,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R Z1867 u104 104),(R (R Z5364 u90 90) u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2936 57),Z6264,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3862,(R Z7217 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4164 u20 20) u84 84),(R (R Z7763 u28 28) u44 44),Z35⟩,⟨Z1123,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1123,Z1123⟩,⟨(R (R Z2294 u76 76) u106 106),Z5630,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3207 126),Z6708,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z293,(R Z4455 u117 117),Z293,Z293⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2576,(R Z5778 u106 106),Z2576,Z2576⟩,⟨Z3458,Z6823,Z3458,Z3458⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4729,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1741,(R Z5270 u106 106),Z1741,Z1741⟩,⟨(R (R Z2718 u84 84) u120 120),Z6006,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3713,(R Z6993 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4910 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u117 117),(R (R Z5382 u90 90) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2953 121),Z6392,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3884,Z7281,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4192 u90 90),(R Z7850 u44 44),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2347,Z5686,Z2347,Z2347⟩,⟨(R u126 Z3294 126),Z6731,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4548,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u91 Z1580 91) 95),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨Z2608,(R (R Z5803 u107 107) u117 117),Z2608,Z2608⟩,⟨Z3534,(R Z6859 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z621,(R (R (R Z4755 u20 20) u76 76) u84 84),Z621,Z621⟩,⟨Z1788,Z5291,Z1788,Z1788⟩,⟨(R u62 Z2789 62),Z6060,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3758,Z7083,Z3758,Z3758⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4933 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R Z5402 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6428,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z3999 u76 76),(R (R Z7527 u28 28) u44 44),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4267 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2427,(R Z5728 u117 117),Z2427,Z2427⟩,⟨Z3351,Z6756,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z361 71),(R Z4595 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 Z1637 95),(R Z5202 u90 90),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2646,(R Z5834 u117 117),Z2646,Z2646⟩,⟨Z3596,Z6889,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z679 80),(R Z4778 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1828,(R Z5335 u90 90),Z1828,Z1828⟩,⟨(R (R Z2872 u117 117) u120 120),Z6142,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3803,(R Z7134 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z1041,(R Z5003 u107 107),Z1041,Z1041⟩,⟨(R u71 Z2019 71),Z5540,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6496 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨Z4067,Z7612,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4138 u20 20) u84 84),Z7716,(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),(R Z5043 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5610 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6626,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z247,(R Z4386 u107 107),Z247,Z247⟩,⟨(R u95 (R u91 Z1374 91) 95),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨(R u57 Z2512 57),(R (R Z5760 u106 106) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3427,(R Z6808 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z446,Z4670,Z446,Z446⟩,⟨(R u65 Z1698 65),Z5253,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2672 56),Z5968,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3665,Z6957,Z3665,Z3665⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R Z4869 u76 76) u107 107),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1879,(R Z5368 u90 90),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6272,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3868,Z7241,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4168 u20 20) u84 84),(R Z7768 u28 28),(R u1 Z39 1)⟩,⟨Z1127,(R (R Z5068 u20 20) u84 84),Z1127,Z1127⟩,⟨(R Z2316 u46 46),Z5636,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3211,Z6714,Z3211,Z3211⟩⟩,⟨⟨Z297,(R Z4498 u117 117),Z297,Z297⟩,⟨(R u95 Z1484 95),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2584,(R (R Z5784 u106 106) u117 117),Z2584,Z2584⟩,⟨Z3498,(R Z6829 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1754,(R Z5276 u106 106),Z1754,Z1754⟩,⟨Z2741,Z6020,Z2741,Z2741⟩,⟨Z3722,(R Z7000 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z864,(R (R Z4914 u20 20) u84 84),Z864,Z864⟩,⟨(R u40 Z1928 40),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2957 121),Z6402,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z3903 u20 20) u84 84),Z7337,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4216 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5102 u20 20) u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u126 Z2388 126),(R Z5704 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3315 u120 120),(R Z6738 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4559 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 Z1588 95),(R (R Z5185 u20 20) u84 84),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2613,(R Z5810 u107 107),Z2613,Z2613⟩,⟨Z3550,Z6866,Z3550,Z3550⟩⟩,⟨⟨Z635,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z635,Z635⟩,⟨Z1797,Z5296,Z1797,Z1797⟩,⟨(R u126 Z2816 126),Z6094,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3763,Z7096,Z3763,Z3763⟩⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z4944 u90 90),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5407 u90 90),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3020 57),Z6448,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4008 u76 76),(R Z7568 u28 28),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4275 u90 90) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1244 57),(R (R Z5121 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2441,Z5736,Z2441,Z2441⟩,⟨Z3357,Z6761,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z366 71),(R Z4616 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1643,(R Z5207 u90 90),Z1643,Z1643⟩,⟨Z2652,Z5846,Z2652,Z2652⟩,⟨Z3617,Z6894,Z3617,Z3617⟩⟩,⟨⟨Z687,(R (R Z4791 u76 76) u90 90),Z687,Z687⟩,⟨Z1846,(R Z5341 u90 90),Z1846,Z1846⟩,⟨(R Z2876 u120 120),Z6168,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3823,Z7150,Z3823,Z3823⟩⟩,⟨⟨Z1054,(R (R Z5012 u106 106) u107 107),Z1054,Z1054⟩,⟨(R Z2024 u104 104),(R Z5549 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3114,(R Z6518 u44 44),Z3114,Z3114⟩,⟨(R Z4086 u107 107),Z7622,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27818 ok27818)
