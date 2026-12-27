import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s19434 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1130525565012131902) (lf 286725) (lf 286725)) (lf 1466419) (lf 6510321693) (lf 3359091)) (node (node (lf 14027202705) (lf 7305577262904345001996) (lf 14027202705) (lf 14027202705)) (lf 96111964126363120197550110) (lf 131407143297191) (lf 136353133035596)) (node (node (lf 10537312397) (lf 1044931881579446308) (lf 10537312397) (lf 10537312397)) (lf 126457663258823) (lf 136905775456473) (lf 119860458373196)) (node (lf 126455515504802) (lf 5436448841) (lf 3440941) (lf 1130514567211335702))) (node (node (node (lf 1409392645) (lf 1130534363252768862) (lf 1409392645) (lf 1409392645)) (lf 1499191) (lf 12986944728738600517712) (lf 3441021)) (node (node (lf 172051) (lf 936849886958714892) (lf 172051) (lf 172051)) (lf 21475369022) (lf 7449894955) (lf 9150503889449974857772)) (node (node (lf 14966579355) (lf 972878685991010346) (lf 14966579355) (lf 14966579355)) (lf 1663051) (lf 1941693) (lf 137998775795720)) (node (lf 26941055131661) (lf 1728659) (lf 3309887) (lf 138004279803930))) (node (node (node (lf 95118293082253) (lf 909811792090447880) (lf 95118293082253) (lf 95118293082253)) (lf 7010591510958326464662) (lf 15504023779) (lf 8486403079600620503068)) (node (node (lf 5972877333) (lf 999900282278887444) (lf 5972877333) (lf 5972877333)) (lf 17248559281) (lf 7449747505) (lf 8486511180285328752694)) (node (node (lf 123158188490896) (lf 1044949475510583358) (lf 123158188490896) (lf 123158188490896)) (lf 1495245659191222346) (lf 3178761) (lf 1130485979237498892)) (node (lf 8707709974640019669132) (lf 1777753) (lf 3490121) (lf 1130514568285077542))) (node (node (node (lf 1433759) (lf 15570763784) (lf 1433759) (lf 1433759)) (lf 105016045559979) (lf 56631493189671) (lf 1409068)) (node (node (lf 102815008792731) (lf 936849887629803542) (lf 102815008792731) (lf 102815008792731)) (lf 1679555) (lf 1859763) (lf 9150566950839874437184)) (node (lf 1351717) (lf 6375989319) (lf 3195163) (lf 1130500273425743892)) (node (lf 16040468655) (lf 51133398212635) (lf 3408225) (lf 138001058758704)))) (node (node (node (node (lf 1161964990027153412) (lf 1130517868967493702) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 417811) (lf 6376087631) (lf 3375481)) (node (node (lf 1812127763) (lf 8191020978444014092300) (lf 1812127763) (lf 1812127763)) (lf 106115691405495) (lf 9076843046387410583718) (lf 1785946)) (node (node (lf 2080595991) (lf 127555698196516) (lf 2080595991) (lf 2080595991)) (lf 44535120453641) (lf 136904835801273) (lf 126457528238156)) (node (lf 1400875) (lf 101553310987325458780586000) (lf 3244337) (lf 1130534358420930582))) (node (node (node (lf 11074117765) (lf 765688905285599240) (lf 11074117765) (lf 11074117765)) (lf 34638307581975) (lf 123710025179345) (lf 3383707)) (node (node (lf 10537312403) (lf 7453160227091591118868) (lf 10537312403) (lf 10537312403)) (lf 12953575613) (lf 15906676941) (lf 119858310889516)) (node (node (lf 12953313437) (lf 936853188446388286) (lf 12953313437) (lf 12953313437)) (lf 6107553867) (lf 17248821441) (lf 138000118136840)) (node (lf 1351106279510409228) (lf 1728661) (lf 3408193) (lf 1130500274499485732))) (node (node (node (lf 774704907479523460) (lf 127554354970632) (lf 774704907479523460) (lf 774704907479523460)) (lf 9076653869361651826838) (lf 15504007331) (lf 8486484144393913319452)) (node (node (lf 153937533632520) (lf 1044949472692011028) (lf 153937533632520) (lf 153937533632520)) (lf 6644359235) (lf 974899) (lf 136351656640566)) (node (node (lf 2886000675) (lf 1044957172628963398) (lf 2886000675) (lf 2886000675)) (lf 15906513101) (lf 3195149) (lf 1130496974353940492)) (node (lf 3288719399) (lf 8120901705) (lf 3457357) (lf 138004279902246))) (node (node (node (lf 1187857) (lf 127557308121096) (lf 1187857) (lf 1187857)) (lf 9224227824150620029098) (lf 13208400242012121219142) (lf 125356540198966)) (node (node (lf 120409073868947) (lf 1044943975268007958) (lf 120409073868947) (lf 120409073868947)) (lf 1646725) (lf 8121147447) (lf 8043699260418551283784)) (node (lf 94569074278532) (lf 14027448519) (lf 3391773) (lf 1130514567077117972)) (node (lf 12819226791) (lf 12765570287955625001034) (lf 3391845) (lf 1130517867491098672)))) (node (node (node (node (lf 1335443) (lf 1130522267282505802) (lf 1335443) (lf 1335443)) (lf 12282388627) (lf 123160269373646) (lf 3473785)) (node (node (lf 14161191059) (lf 6272568601973985820684) (lf 14161191059) (lf 14161191059)) (lf 864796144299327662) (lf 136904835915977) (lf 1867876)) (node (node (lf 6375596055) (lf 891813892429758502) (lf 6375596055) (lf 6375596055)) (lf 14564270279) (lf 1153058409375531192) (lf 125358956118106)) (node (lf 102816082649251) (lf 941365585509941392) (lf 3473717) (lf 1130500273828397082))) (node (node (node (lf 1351813) (lf 101165002031112) (lf 1351813) (lf 1351813)) (lf 11437512784544503578646) (lf 17248821471) (lf 125354795368476)) (node (node (lf 3691241495) (lf 7969732111551181389844) (lf 3691241495) (lf 3691241495)) (lf 141300197744817) (lf 909415) (lf 8486340043499488362550)) (node (node (lf 15100780689) (lf 999907981276201030) (lf 15100780689) (lf 15100780689)) (lf 981897982156300482) (lf 3227907) (lf 138001997414408)) (node (lf 130303739125901) (lf 6376071191) (lf 3522881) (lf 1130514568150859812))) (node (node (node (lf 918828892453707908) (lf 972870983906312200) (lf 918828892453707908) (lf 918828892453707908)) (lf 136352328261814) (lf 23891583012) (lf 136349911810076)) (node (node (lf 50029859659795) (lf 6272631657866327261206) (lf 50029859659795) (lf 50029859659795)) (lf 1630403) (lf 2056439) (lf 8043699252721969889338)) (node (node (lf 12013838499) (lf 1071984268622544976) (lf 12013838499) (lf 12013838499)) (lf 1695823) (lf 3162383) (lf 1130514566540247052)) (node (lf 4228243499) (lf 8120967257) (lf 3342673) (lf 1130507971483648042))) (node (node (node (lf 3288473609) (lf 5534689831825006821388) (lf 3288473609) (lf 3288473609)) (lf 12953559227) (lf 128108608643239) (lf 119859250413626)) (node (node (lf 981886983952621714) (lf 828752501724708890) (lf 981886983952621714) (lf 981886983952621714)) (lf 1026932878649868420) (lf 16712130791) (lf 112163608428616)) (node (lf 125355869642884) (lf 14966972619) (lf 3211559) (lf 1130488178931875862)) (node (lf 4362477613) (lf 1126021967331868874) (lf 3457383) (lf 138001998348358)))) (node (node (node (node (lf 1089541) (lf 1130525566220091472) (lf 1089541) (lf 1089541)) (lf 20669939748) (lf 123160269275294) (lf 3219847)) (node (node (lf 12013756563) (lf 828753600296828940) (lf 12013756563) (lf 12013756563)) (lf 860289795624386718) (lf 1117020816129425608) (lf 9150404810258172526636)) (node (node (lf 1564831) (lf 999900283486847014) (lf 1564831) (lf 1564831)) (lf 128107668906183) (lf 2056429) (lf 136354475212896)) (node (lf 102266125508770) (lf 745555) (lf 3522875) (lf 1130514567479771162))) (node (node (node (lf 9887652997286160605188) (lf 101165136265224) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 101717107859607) (lf 6913040483) (lf 8043618171436002656284)) (node (node (lf 12215050386) (lf 7969759133148945661972) (lf 12215050386) (lf 12215050386)) (lf 12953559217) (lf 131407076245678) (lf 8265042165009354391606)) (node (node (lf 123155906789520) (lf 999913478834339920) (lf 123155906789520) (lf 123155906789520)) (lf 119860593516738) (lf 3350935) (lf 138003608223752)) (node (lf 6936768500368374268044) (lf 7986733127) (lf 3227975) (lf 1130500274633703462))) (node (node (node (lf 1216014783430770704) (lf 111063023042568) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 34638576115739) (lf 15906676901) (lf 123156845821996)) (node (node (lf 10404368998033204142098) (lf 6494019608349008805910) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13624729795) (lf 2056419) (lf 136351925076026)) (node (lf 15235080355) (lf 7449747535) (lf 3293455) (lf 1130485979774369812)) (node (lf 7449600047) (lf 16711885001) (lf 3277151) (lf 1130522265135022122))) (node (node (node (lf 11879456909) (lf 6272559594774731063308) (lf 11879456909) (lf 11879456909)) (lf 12953559197) (lf 135805324288199) (lf 1572928)) (node (node (lf 1279072873654468628) (lf 936849887898239002) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 12027736546106405347394) (lf 206716307161176) (lf 126457259802696)) (node (lf 1324114369164197927) (lf 16040845519) (lf 3326247) (lf 1130500273559961622)) (node (lf 864788446912544912) (lf 6510321755) (lf 3408241) (lf 138004682702958))))) (node (node (node (node (node (lf 548869) (lf 138004280098878) (lf 548869) (lf 548869)) (lf 450611) (lf 6241755165) (lf 3391859)) (node (node (lf 1204243) (lf 7453151215494289850380) (lf 1204243) (lf 1204243)) (lf 11732417495893935505438) (lf 135805189808295) (lf 1671244)) (node (node (lf 12684861581) (lf 891813892295540772) (lf 12684861581) (lf 12684861581)) (lf 126457663250626) (lf 136905775325369) (lf 9150593979034708475980)) (node (lf 126456052375714) (lf 6510223437) (lf 3457325) (lf 1130517865746268182))) (node (node (node (lf 2483134469) (lf 138004683096174) (lf 2483134469) (lf 2483134469)) (lf 34638307680295) (lf 1585320401457348696) (lf 3473789)) (node (node (lf 1946329107) (lf 972878683977744396) (lf 1946329107) (lf 1946329107)) (lf 175926223028272) (lf 7449698347) (lf 112161729380396)) (node (node (lf 12819095703) (lf 936849889374634032) (lf 12819095703) (lf 12819095703)) (lf 50033081294923) (lf 140754267504828) (lf 137999044263944)) (node (lf 24741897609229) (lf 14698569923) (lf 3326271) (lf 1130534358689366042))) (node (node (node (lf 95118293049477) (lf 765702099425329160) (lf 95118293049477) (lf 95118293049477)) (lf 9076653869361651925158) (lf 15369789635) (lf 109961632350236)) (node (node (lf 5972877321) (lf 7674737328758622568468) (lf 5972877321) (lf 5972877321)) (lf 9445602264933595545776) (lf 24696963152) (lf 123157516910646)) (node (node (lf 1335331) (lf 1044949476047454278) (lf 1335331) (lf 1335331)) (lf 14027432139) (lf 3211529) (lf 1130488178260787212)) (node (lf 8707709976289488437388) (lf 6510288969) (lf 3162443) (lf 1130517866820010022))) (node (node (node (lf 1695903) (lf 127556100014088) (lf 1695903) (lf 1695903)) (lf 105015911276715) (lf 65428391780391) (lf 102266795671606)) (node (node (lf 102814874558611) (lf 972878684648833046) (lf 102814874558611) (lf 102814874558611)) (lf 1876163) (lf 1728691) (lf 119859653066816)) (node (lf 6778363941) (lf 7449731143) (lf 3244315) (lf 138001058529300)) (node (lf 11745452199) (lf 52232909905947) (lf 3440993) (lf 1130507971886301232)))) (node (node (node (node (lf 1204357) (lf 1130525565549002822) (lf 1204357) (lf 1204357)) (lf 3959873587) (lf 12913153249393756454942) (lf 3408249)) (node (node (lf 10134659219) (lf 1044916486805815308) (lf 10134659219) (lf 10134659219)) (lf 105015911309487) (lf 9076870068535266164902) (lf 125359358771296)) (node (node (lf 4228112411) (lf 828755801064947750) (lf 4228112411) (lf 4228112411)) (lf 48933166964745) (lf 1153058410315186392) (lf 136353133035596)) (node (lf 3959791659) (lf 114912858317001) (lf 3375413) (lf 1130493676758532122))) (node (node (node (lf 1155205) (lf 792710503452475400) (lf 1155205) (lf 1155205)) (lf 65425170161703) (lf 141302345490649) (lf 94568469331996)) (node (node (lf 10537312389) (lf 6272631656766815633428) (lf 10537312389) (lf 10537312389)) (lf 106115691389105) (lf 15906676909) (lf 126455380754476)) (node (node (lf 15100797085) (lf 909835988728627270) (lf 15100797085) (lf 15100797085)) (lf 12175256455500821782594) (lf 3162371) (lf 138000520839176)) (node (lf 97318390292645) (lf 1777813) (lf 3440961) (lf 138001058660388))) (node (node (node (lf 918820095555379332) (lf 101166210138120) (lf 918820095555379332) (lf 918820095555379332)) (lf 9076653868811560468630) (lf 1876069) (lf 123155772080156)) (node (node (lf 1269787) (lf 8781587009179482718228) (lf 1269787) (lf 1269787)) (lf 5570650179) (lf 811059) (lf 7527136375461634375738)) (node (node (lf 6644097059) (lf 1071984267951456326) (lf 6644097059) (lf 6644097059)) (lf 14027432077) (lf 3244301) (lf 1130500272888872972)) (node (lf 4228259887) (lf 729161) (lf 3178833) (lf 1130534359494672422))) (node (node (node (lf 1140957193) (lf 127557845057544) (lf 1140957193) (lf 1140957193)) (lf 9224227824150620029082) (lf 13208400242012121219110) (lf 126456051843126)) (node (node (lf 837756402579759250) (lf 7969903249436533407766) (lf 837756402579759250) (lf 837756402579759250)) (lf 1876173) (lf 974951) (lf 8265060189303468556360)) (node (lf 125355869642914) (lf 14966989007) (lf 3440925) (lf 1130517865612050452)) (node (lf 16040452263) (lf 12765570287955625000986) (lf 3424613) (lf 1130525564072607792)))) (node (node (node (node (lf 1597587) (lf 1130525565817438282) (lf 1597587) (lf 1597587)) (lf 12550824099) (lf 1008928926708908190) (lf 3506553)) (node (node (lf 10403111059) (lf 6493929530858903093260) (lf 10403111059) (lf 10403111059)) (lf 864796144299327646) (lf 136904835899593) (lf 1884262)) (node (node (lf 6375858207) (lf 909828290939273254) (lf 6375858207) (lf 6375858207)) (lf 15638012103) (lf 2056411) (lf 126458467762266)) (node (lf 837765199746654370) (lf 1008921229322158224) (lf 3522869) (lf 138001058578458))) (node (node (node (lf 1188989885118226436) (lf 909808493555515400) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 11437512780695877238806) (lf 15101272273) (lf 126454307012636)) (node (node (lf 450583) (lf 828753600833699860) (lf 450583) (lf 450583)) (lf 17248559295) (lf 909391) (lf 102266795671606)) (node (node (lf 15101075613) (lf 127556637884486) (lf 15101075613) (lf 15101075613)) (lf 113263389532354) (lf 3252619) (lf 138002265882632)) (node (lf 130304007577741) (lf 5973270551) (lf 3547567) (lf 1130525563267301412))) (node (node (node (lf 253969) (lf 127554757672968) (lf 253969) (lf 253969)) (lf 16644571321) (lf 15638241507) (lf 100067101294636)) (node (node (lf 50031738740763) (lf 6493992586751244533782) (lf 50031738740763) (lf 50031738740763)) (lf 1663171) (lf 2023651) (lf 112162668904506)) (node (node (lf 15235063971) (lf 1071984269159415896) (lf 15235063971) (lf 15235063971)) (lf 5436465227) (lf 3211535) (lf 1130517865075179532)) (node (lf 7449468971) (lf 8120901705) (lf 3408215) (lf 1130512369530224682))) (node (node (node (lf 5435957257) (lf 5682263784414951669772) (lf 5435957257) (lf 5435957257)) (lf 12685107373) (lf 135805726957799) (lf 126456320278586)) (node (node (lf 1286173) (lf 828753601236353050) (lf 1286173) (lf 1286173)) (lf 1630279) (lf 16712130743) (lf 9150566955237920948296)) (node (lf 1368103) (lf 16040714443) (lf 3227943) (lf 1130493676490096662)) (node (lf 11215908654132681342992) (lf 1126021967331868826) (lf 3391851) (lf 138002266783818)))) (node (node (node (node (lf 872488965) (lf 138004280246352) (lf 872488965) (lf 872488965)) (lf 20669939732) (lf 122610177917086) (lf 3375485)) (node (node (lf 14161240211) (lf 1044928581433901068) (lf 14161240211) (lf 14161240211)) (lf 1581121) (lf 136355080093896) (lf 100067101294636)) (node (node (lf 1826975) (lf 127555698212902) (lf 1826975) (lf 1826975)) (lf 15638077641) (lf 2056381) (lf 136354743648356)) (node (lf 102266259726498) (lf 680003) (lf 3211583) (lf 1130517866014703642))) (node (node (node (lf 9887797112474236461060) (lf 972859988789870600) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 105015642841255) (lf 827491) (lf 7527172387765978988572)) (node (node (lf 12215107735) (lf 891813891221798932) (lf 12215107735) (lf 12215107735)) (lf 12953526449) (lf 16040706222) (lf 109963377180726)) (node (node (lf 123158188507292) (lf 127557308973136) (lf 123158188507292) (lf 123158188507292)) (lf 1679437) (lf 3482023) (lf 16846225416)) (node (lf 8707709976289488486564) (lf 6375923735) (lf 3293511) (lf 138001058676774))) (node (node (node (lf 1302673) (lf 114361557975048) (lf 1302673) (lf 1302673)) (lf 34638576050203) (lf 1062977070778040484) (lf 125355869110316)) (node (node (lf 10404369013426501156891) (lf 7969759134248457289750) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 14161600707) (lf 2056403) (lf 109964048269376)) (node (lf 12013887651) (lf 5302214727) (lf 3326223) (lf 1130488178797658132)) (node (lf 11879702699) (lf 136354476007624) (lf 3318163) (lf 1130525563669954602))) (node (node (node (lf 14026940557) (lf 6493920523659648335884) (lf 14026940557) (lf 14026940557)) (lf 12684992669) (lf 135805324288167) (lf 1638472)) (node (node (lf 1279072873654419468) (lf 972878684917268506) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 113263121064130) (lf 25233924214) (lf 136352864600136)) (node (lf 10847144912193109418018) (lf 8781650092566125297862) (lf 3195179) (lf 138001058545686)) (node (lf 97318457409680) (lf 6241869901) (lf 3457393) (lf 1130512370872401982))))) (node (node (node (node (node (lf 286739) (lf 1130534361105285182) (lf 286739) (lf 286739)) (lf 483379) (lf 1826911) (lf 3473779)) (node (node (lf 1543675923) (lf 7674512144379207122956) (lf 1543675923) (lf 1543675923)) (lf 11732417495893667069982) (lf 9076870068535266394310) (lf 125358956118106)) (node (node (lf 846763051944411276) (lf 936849888569327652) (lf 846763051944411276) (lf 846763051944411276)) (lf 1646665) (lf 141303956185305) (lf 123158993305676)) (node (lf 126456052433063) (lf 6510223433) (lf 3178801) (lf 1130522263792844822))) (node (node (node (lf 2483200005) (lf 666609712007053320) (lf 2483200005) (lf 2483200005)) (lf 34638307680279) (lf 1585320401457348688) (lf 3506557)) (node (node (lf 237589) (lf 6051207677487115059220) (lf 237589) (lf 237589)) (lf 21475369008) (lf 6644391979) (lf 8265123224305089069100)) (node (node (lf 14966579351) (lf 972878686393663536) (lf 14966579351) (lf 14966579351)) (lf 50032947060803) (lf 17249018081) (lf 137999715434504)) (node (lf 26941055082509) (lf 14698569875) (lf 3350935) (lf 1130494776941264932))) (node (node (node (lf 112711552835717) (lf 792723697592205320) (lf 112711552835717) (lf 112711552835717)) (lf 9076653869361651925142) (lf 15369789603) (lf 8486421093999130017820)) (node (node (lf 5972860937) (lf 7969903248337021779988) (lf 5972860937) (lf 5972860937)) (lf 1597507) (lf 24696963120) (lf 125356540198966)) (node (node (lf 2617548835) (lf 1044953874094030918) (lf 2617548835) (lf 2617548835)) (lf 114912724082829) (lf 3227913) (lf 1130493675819008012)) (node (lf 1433647) (lf 8120967257) (lf 3195211) (lf 1130522264866586662))) (node (node (node (lf 1695919) (lf 972886377069330440) (lf 1695919) (lf 1695919)) (lf 105015911276699) (lf 61029808136231) (lf 112162400469046)) (node (node (lf 120407060603027) (lf 999900282413105174) (lf 120407060603027) (lf 120407060603027)) (lf 1679561) (lf 1126035161941164210) (lf 126456722931776)) (node (lf 125905692565667) (lf 7449862223) (lf 3277083) (lf 1130507970007253012)) (node (lf 12819226795) (lf 52232909840411) (lf 3490145) (lf 1130512369932877872)))) (node (node (node (node (lf 1335429) (lf 1130534361642156102) (lf 1335429) (lf 1335429)) (lf 12550856883) (lf 123710025195727) (lf 3424633)) (node (node (lf 10403094675) (lf 8781316788803793485836) (lf 10403094675) (lf 10403094675)) (lf 105015911309471) (lf 9076870067985174806694) (lf 1835104)) (node (node (lf 6375596059) (lf 828759099599880230) (lf 6375596059) (lf 6375596059)) (lf 48933703852041) (lf 1153058410315186360) (lf 9150593986731289870426)) (node (lf 10994520702001000833058) (lf 114912724066449) (lf 3391797) (lf 1130494776270176282))) (node (node (node (lf 11074183301) (lf 101164465094664) (lf 11074183301) (lf 11074183301)) (lf 65425170161687) (lf 15101321433) (lf 112160655638556)) (node (node (lf 85771907383428) (lf 6493992585651732906004) (lf 85771907383428) (lf 85771907383428)) (lf 12953575609) (lf 15906480301) (lf 136350985551916)) (node (node (lf 15101075615) (lf 936857586492899398) (lf 15101075615) (lf 15101075615)) (lf 120410416455883) (lf 3187075) (lf 16845832200)) (node (lf 97318390292621) (lf 14497235092) (lf 3473729) (lf 1130507971080994852))) (node (node (node (lf 918828891648401540) (lf 127554489204744) (lf 918828891648401540) (lf 918828891648401540)) (lf 136902151184567) (lf 23891583074) (lf 125354795368476)) (node (node (lf 50029725442067) (lf 1044953870738587668) (lf 50029725442067) (lf 50029725442067)) (lf 6644392003) (lf 679987) (lf 8043645209526441345082)) (node (node (lf 11208532131) (lf 1044953874765119568) (lf 11208532131) (lf 11208532131)) (lf 15906480269) (lf 3293453) (lf 1130507969470382092)) (node (lf 7449485359) (lf 991321) (lf 3211601) (lf 1130500274902138922))) (node (node (node (lf 3288473613) (lf 127558247759880) (lf 3288473613) (lf 3288473613)) (lf 9224227824150619963546) (lf 131407277777123) (lf 1490998)) (node (node (lf 981871590655615122) (lf 1044949472826228758) (lf 981871590655615122) (lf 981871590655615122)) (lf 1679493) (lf 7986798647) (lf 8486421118188385828936)) (node (lf 125355399856260) (lf 16040730831) (lf 3490077) (lf 1130525562193559572)) (node (lf 16040583343) (lf 12765561280206010400794) (lf 3457381) (lf 1130534360165761072)))) (node (node (node (node (lf 1597603) (lf 138004280197194) (lf 1597603) (lf 1597603)) (lf 12550824083) (lf 123160269373598) (lf 3539321)) (node (node (lf 12013723795) (lf 7969669056758351577100) (lf 12013723795) (lf 12013723795)) (lf 864796144299262110) (lf 136355080093924) (lf 2031736)) (node (node (lf 1302683) (lf 936849888703545382) (lf 1302683) (lf 1302683)) (lf 119311039013063) (lf 2056379) (lf 136354072559706)) (node (lf 95669055742114) (lf 1008921229187940496) (lf 3359031) (lf 1130507970409906202))) (node (node (node (lf 1155085) (lf 936830091722391560) (lf 1155085) (lf 1155085)) (lf 105015777091751) (lf 17248821465) (lf 1277980)) (node (node (lf 100066162565266) (lf 7674593213570546450452) (lf 100066162565266) (lf 100066162565266)) (lf 106115557171377) (lf 16040902862) (lf 105565330604086)) (node (node (lf 15101075601) (lf 936859785516154954) (lf 15101075601) (lf 15101075601)) (lf 119860593524939) (lf 3293443) (lf 138002668584968)) (node (lf 103915460010125) (lf 6376022087) (lf 3359043) (lf 1130534359360454692))) (node (node (node (lf 385055) (lf 104465953177608) (lf 385055) (lf 385055)) (lf 1531963) (lf 15906709733) (lf 102266124582956)) (node (node (lf 50031738707987) (lf 7969732112650693017622) (lf 50031738707987) (lf 50031738707987)) (lf 1728707) (lf 2023635) (lf 119859250413626)) (node (lf 11476983971) (lf 5436465223) (lf 3244303) (lf 1130525561656688652)) (node (lf 4228243495) (lf 15101272265) (lf 3359067) (lf 1130514568553513002))) (node (node (node (lf 5436219409) (lf 6051198665889813790732) (lf 5436219409) (lf 5436219409)) (lf 12685107357) (lf 131407277777095) (lf 1523770)) (node (node (lf 15944730714125) (lf 891813891624452122) (lf 15944730714125) (lf 15944730714125)) (lf 4899528771) (lf 16577781943) (lf 119860189937736)) (node (lf 1324087980348203042) (lf 14966972615) (lf 3260711) (lf 1130494776001740822)) (node (lf 106114751783085) (lf 1126021967331803290) (lf 3285391) (lf 138002669437008)))) (node (node (node (node (lf 1409359877) (lf 1130534362313244752) (lf 1409359877) (lf 1409359877)) (lf 169328146415636) (lf 1843297) (lf 3391869)) (node (node (lf 7748434236364146507923) (lf 1044931879968833548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 175926223028272) (lf 136355080077512) (lf 8043681230626878980140)) (node (node (lf 10671579287) (lf 1071957877524906022) (lf 10671579287) (lf 10671579287)) (lf 15638143177) (lf 2105581) (lf 137998104625160)) (node (lf 1417261) (lf 1794259) (lf 3244351) (lf 1130522264061280282))) (node (node (node (lf 9887797121270329483268) (lf 127553415331848) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 105015642742935) (lf 843875) (lf 8043681221830785957916)) (node (node (lf 100066162565266) (lf 936849887495585812) (lf 100066162565266) (lf 100066162565266)) (lf 141300197695665) (lf 131407076245678) (lf 112162400469046)) (node (node (lf 1008911880251736208) (lf 130857454469230) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 51132727140427) (lf 3514795) (lf 138004682096648)) (node (lf 8707655931444491223180) (lf 7986733079) (lf 3342663) (lf 1130507971215212582))) (node (node (node (lf 1433745) (lf 118759604551688) (lf 1433745) (lf 1433745)) (lf 32439015923739) (lf 1892455) (lf 126455380754476)) (node (node (lf 10404369013426501148690) (lf 7969786155846221561878) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 15235342531) (lf 2056371) (lf 9150503900445091135552)) (node (lf 15235113123) (lf 6375989323) (lf 3408153) (lf 1130494775867523092)) (node (lf 11879702695) (lf 1794139) (lf 3342687) (lf 138004279935018))) (node (node (node (lf 1450129) (lf 828743704692031500) (lf 1450129) (lf 1450129)) (lf 1564735) (lf 128108608413863) (lf 119860458373196)) (node (node (lf 10537361557) (lf 828753601907441700) (lf 10537361557) (lf 10537361557)) (lf 1035941177416278210) (lf 206716307161176) (lf 8486484170782192386124)) (node (lf 127005875298467) (lf 1712209) (lf 3244331) (lf 1130507970141470742)) (node (lf 864788446912544912) (lf 6241869853) (lf 3482023) (lf 1130514569895690302))))) (node (node (node (node (node (lf 548899) (lf 1130514570432561222) (lf 548899) (lf 548899)) (lf 417827) (lf 6510338139) (lf 3252619)) (node (node (lf 1812111379) (lf 7969660049559096819724) (lf 1812111379) (lf 1812111379)) (lf 11732412989545260630046) (lf 9076870068535266394278) (lf 126458467762266)) (node (node (lf 1302559) (lf 999900283352629284) (lf 1302559) (lf 1302559)) (lf 48933703852103) (lf 141303956185273) (lf 125358016593996)) (node (lf 1035927981531652258) (lf 53331750363153) (lf 3211569) (lf 1130525562327777302))) (node (node (node (lf 10000375941) (lf 738667307118723080) (lf 10000375941) (lf 10000375941)) (lf 30239992635415) (lf 1585320401323098192) (lf 3539325)) (node (node (lf 172037) (lf 828744804740546580) (lf 172037) (lf 172037)) (lf 106115691421873) (lf 199018987405386) (lf 9150566939844758159404)) (node (node (lf 14966841503) (lf 891817192172601406) (lf 14966841503) (lf 14966841503)) (lf 6107537483) (lf 17249018049) (lf 137999849668616)) (node (lf 1351106279510458404) (lf 1777875) (lf 3375425) (lf 1130496975964553252))) (node (node (node (lf 112711552966797) (lf 101166075904008) (lf 112711552966797) (lf 112711552966797)) (lf 9076626847213796245654) (lf 15504007363) (lf 112160655638556)) (node (node (lf 153937533648916) (lf 7969930269934786052116) (lf 153937533648916) (lf 153937533648916)) (lf 5033746499) (lf 24696717360) (lf 126456051843126)) (node (node (lf 2885984291) (lf 8781623065464292442182) (lf 2885984291) (lf 2885984291)) (lf 13758980237) (lf 3178765) (lf 1130494775330652172)) (node (lf 3288719403) (lf 794713) (lf 3342667) (lf 1130525563401519142))) (node (node (node (lf 113261375897744) (lf 127556636950536) (lf 113261375897744) (lf 113261375897744)) (lf 105015911211163) (lf 65427854647335) (lf 123157516910646)) (node (node (lf 120409073885339) (lf 7969849206241004863510) (lf 120409073885339) (lf 120409073885339)) (lf 1876169) (lf 991351) (lf 136352327729216)) (node (lf 125905692565637) (lf 14027448523) (lf 3293467) (lf 1130512368053829652)) (node (lf 16040452267) (lf 50033349713947) (lf 3514795) (lf 1130514568956166192)))) (node (node (node (node (lf 1597573) (lf 1130517869235929162) (lf 1597573) (lf 1597573)) (lf 12282388643) (lf 123710025195679) (lf 3449251)) (node (node (lf 12013707411) (lf 6051207673089068548108) (lf 12013707411) (lf 12013707411)) (lf 7084410014100092207262) (lf 136904835916005) (lf 126459138850916)) (node (node (lf 4228112407) (lf 855785095410728998) (lf 4228112407) (lf 4228112407)) (lf 1477229061658452038) (lf 1153058410315055288) (lf 123159932829786)) (node (lf 102815948431523) (lf 1008921229322191048) (lf 3424565) (lf 1130496975293464602))) (node (node (node (lf 1220741) (lf 909804095508938760) (lf 1220741) (lf 1220741)) (lf 65424633159703) (lf 15101321425) (lf 119857237147676)) (node (node (lf 1237015) (lf 7305649324896429572116) (lf 1237015) (lf 1237015)) (lf 12953575601) (lf 130307430383788) (lf 8043618185729653817398)) (node (node (lf 12953297041) (lf 972886383511928902) (lf 12953297041) (lf 12953297041)) (lf 120410282221763) (lf 3195139) (lf 138001460477960)) (node (lf 95119232770189) (lf 6376071239) (lf 3506497) (lf 1130512369127571492))) (node (node (node (lf 918828892453732493) (lf 792726996127137800) (lf 918828892453732493) (lf 918828892453732493)) (lf 12886417590) (lf 195719848542244) (lf 126454307012636)) (node (node (lf 50031738724379) (lf 7969687076654419230742) (lf 50031738724379) (lf 50031738724379)) (lf 11880144581317376917571) (lf 1666396739890462770) (lf 9150485882748046737466)) (node (node (lf 11476967587) (lf 1044957173300052048) (lf 11476967587) (lf 11476967587)) (lf 1062963875027697804) (lf 3326221) (lf 1130512367516958732)) (node (lf 3154468903) (lf 6510288969) (lf 3244369) (lf 138001058709546))) (node (node (node (lf 5435957261) (lf 130857453862920) (lf 5435957261) (lf 5435957261)) (lf 9224218816401005428890) (lf 128108608643271) (lf 105565599039546)) (node (node (lf 981886983952629915) (lf 1044953870872805398) (lf 981886983952629915) (lf 981886983952629915)) (lf 1876101) (lf 974903) (lf 9150503904843137646664)) (node (lf 1026915284114751620) (lf 13893198023) (lf 3162407) (lf 1130534358286712852)) (node (lf 1450033) (lf 122610245001371) (lf 3359079) (lf 138001461477438)))) (node (node (node (node (lf 106663500726404) (lf 1130534361910591562) (lf 106663500726404) (lf 106663500726404)) (lf 837769598262853778) (lf 1008928926708908190) (lf 3187075)) (node (node (lf 14161207443) (lf 1044925282898968588) (lf 14161207443) (lf 14161207443)) (lf 864796144030826654) (lf 128108541542600) (lf 8264961094718503436332)) (node (node (lf 1302679) (lf 972878685722574886) (lf 1302679) (lf 1302679)) (lf 128107132035271) (lf 3113052) (lf 125359358771296)) (node (lf 102266259734699) (lf 1728595) (lf 3359035) (lf 1130512368456482842))) (node (node (node (lf 42334217805837) (lf 127553281097736) (lf 42334217805837) (lf 42334217805837)) (lf 105015777091735) (lf 1153045214564909264) (lf 7527109337371195686940)) (node (node (lf 10604437650) (lf 6494019607249497178132) (lf 10604437650) (lf 10604437650)) (lf 12953559225) (lf 16040902830) (lf 8043681236124437119030)) (node (node (lf 105563720745104) (lf 972891881070067792) (lf 105563720745104) (lf 105563720745104)) (lf 119860459299010) (lf 3318163) (lf 138003205521416)) (node (lf 130303739076749) (lf 6376022039) (lf 3162439) (lf 1130496976098770982))) (node (node (node (lf 647199) (lf 108863999754248) (lf 647199) (lf 647199)) (lf 34638576115755) (lf 15638241445) (lf 112161729380396)) (node (node (lf 10404224882845128286226) (lf 828753600967917590) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1859779) (lf 2023603) (lf 126456320278586)) (node (lf 12013854883) (lf 6376005711) (lf 3260687) (lf 1130534357749841932)) (node (lf 7449468967) (lf 16711950553) (lf 3490139) (lf 1130517867088445482))) (node (node (node (lf 1187981) (lf 6124985642184786214924) (lf 1187981) (lf 1187981)) (lf 12953559213) (lf 131407277777063) (lf 119859653066816)) (node (node (lf 51129237020685) (lf 909828290133966874) (lf 51129237020685) (lf 51129237020685)) (lf 6912811079) (lf 2039929) (lf 123158724870216)) (node (lf 1324114368627269666) (lf 16040714439) (lf 3309863) (lf 1130496975025029142)) (node (lf 106114751766673) (lf 1126020317460381850) (lf 3375473) (lf 138003608961118)))) (node (node (node (node (lf 2483101701) (lf 1130534362850115672) (lf 2483101701) (lf 2483101701)) (lf 20669825044) (lf 53332690051153) (lf 3416479)) (node (node (lf 1220629) (lf 891813890684928012) (lf 1220629) (lf 1220629)) (lf 175926223028272) (lf 7449894987) (lf 8265042159511796252716)) (node (node (lf 12819095707) (lf 1044931881982099498) (lf 12819095707) (lf 12819095707)) (lf 128107668971721) (lf 2105533) (lf 137998641561608)) (node (lf 26941055131685) (lf 1728707) (lf 3277119) (lf 1130525562596212762))) (node (node (node (lf 9887797121271134814221) (lf 101165404733448) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 135802505322647) (lf 811075) (lf 8265042150715703230492)) (node (node (lf 1543675913) (lf 972878684514615316) (lf 1543675913) (lf 1543675913)) (lf 17248559289) (lf 131407076245678) (lf 119858981978166)) (node (node (lf 123158188507280) (lf 1044943977952362558) (lf 123158188507280) (lf 123158188507280)) (lf 44535388921869) (lf 3383707) (lf 1130484879725854732)) (node (lf 8707709976289488486540) (lf 12618104422856315781142) (lf 3457353) (lf 1130512369261789222))) (node (node (node (lf 1695889) (lf 122058139484168) (lf 1695889) (lf 1695889)) (lf 1414162721943142426) (lf 61029808365607) (lf 136350985551916)) (node (node (lf 87421711769747) (lf 891813891356016662) (lf 87421711769747) (lf 87421711769747)) (lf 1646787) (lf 1859795) (lf 112163071557696)) (node (lf 8338730055520019054755) (lf 7449731147) (lf 3424537) (lf 1130496974890811412)) (node (lf 12819243183) (lf 52233044189211) (lf 3375457) (lf 1130534359763107882))) (node (node (node (lf 1712273) (lf 7010429357724455305228) (lf 1712273) (lf 1712273)) (lf 35738356244535) (lf 127008828350631) (lf 123158993305676)) (node (node (lf 10537361549) (lf 1044928583044513828) (lf 10537361549) (lf 10537361549)) (lf 126457260597442) (lf 25233924184) (lf 9150566957436944203852)) (node (lf 100067236438178) (lf 53331750395977) (lf 3309867) (lf 1130512368188047382)) (node (lf 105564995960976) (lf 6510321741) (lf 3539313) (lf 1130517868430622782))))))
set_option maxRecDepth 524288 in
private def p19434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfaa53dc07d14f52a2e28a811f03be0a5253dc9af09ba13444e68a7b04952a260308a82950f076c0cd4a858a2a29d2541c05b03fd2a0615d82448ba301f40ff454f8ba216942a74a7f85a20bea2a6c57f0bb6153253ec317060129ee0ee81fe94f327343c84a778c1a16aa53ac15503c6066a539c41d082129c60ee817e94df13ec536c5170c16187c30e4a6b811602e2534c1e114a5299e25d87888bf707742fd49c7823227344e389e50022002c4ef8168936f26dc3dc460d8c1e1832532c55900b1298e3ca89af0ef91dee3bd8a61935e1e4a52fc205043529760cd87d0941f14544d88175141e1e3a2cbc2ab0f2514fe29f859694b7117425a4a59840a08624cfc515133d295e08f8298933f06640cb801100c2267a4d7c11d135d279e03b89e694ab07b4529c36d097529463c784a30f31105620a8722949f0db40334a4d8fb60eec3e94a4b858e0022519c36106ba28ca524c515024608dc14c4a4783da12ea522c08d138d26a602d89a89453018c25d47a78f4e28a43a44a438a261f544c587d2938705244f189c29483079428a8197033606740a189c2947f0524232817a947b01644fc89b09477181c2b94a398eee1d7c05f8728946f01c4036871c8f4f06940d087a68a8b181c2a249b7936e1f843ba87f90a2604644e482ad00ba019420d813f0f8e0ec43e2843309821f0a51ac4a30f8128ce3e0898b0f7d28c628983bb08361f1a517c07500b128b603f8a2b886604fa1a2c51313160cd43a78345101128a60cf8744944f145426e84d1023227241238298944b1f042328806944718642a44a21844226c250fc5130f1a1e64232898b0f2d258e267851712c6180250ec029009127e64fc857294370dd45044a198aa2185c2a345b78a2a1b5a296c01b0a6e00cc0bb8541000e14b42db82f8937f0d9c4df49ef86be0d8c40345398b7a016429c855a8a6f15bc2bb852d0a6e15042dd89ee942f155402c453380b215442aa852d0a6615042dc89ef93de00ca50ac6070b71284e0d781969423073426085130f86202450583630aee14dc2dd82f9058e27644074a0f8286066a506c9b70fed282e0a48176937f144c4df4a098a26106a503c011033528160f2819a94071f9c4c587e493db068403689ec9403262c40549ff8a260d641b287d712da1f6a4fdc79713161e623f0c7e10ff227ec0f4851502320a6411e877b13fe019c26087f506d60da43fb83bb0fe127fe03f84c10fe927f601c81f30a92161e30c85868fc31f844fdc1e9139127e6303855493ef130439a49f589821e6a4f9c9f10f3e04443b849f1821204343c349ef80060be24f6c1cd135927ae251878093d301d4038873493cf04044d445658bea15924f1c515031619d24eec51505560a4611a8290938b088414d89849387072428a8059135a155414d8533052215cc11081748ff304643fc49ab8a2626ac4d6881d134e05c23fcc9e3138a1cf44ee89c3026e04043b787f9017e08dc3c449e581fe03ba4f1c51513860a424c2c1f3130a05d24e2c9c5139a277a4f0c6190ac1277e28d85190a2a06fc0e181e513b527764e2851b0a32145402d805d052a07dc03b81bf0386276e0a7819a93b30dc420d49d78c2e16da4eac355021a274e02c85510a5a172c203838893a318642a949cf8aa601624e6c1190a2a077c4e5c2af052927164e287f881df145428980ee938b27144e4c51502320ab414a49c7823e267a4e2c515136a01744e087df0cc2077c3f6819f0f6a06843ab8029009208dc3c481010ede02fc39e49c3855a1fe24e0c515137126fe1a28334937b14dc2bb45f38c3e17ca4ddc57700b214dc2ac49af8a2a144c4d749b983ca065a0b8c96d104105ae0b5800d02e126de28a8237136b0ab414849b380aa26c60a48174935f024c07849ad83e601642c286170aa126ae289807503e61614296855100b20d4c1aa89a49353009c02449a78a260d841ae89a5901a262c40b49a380b6017414c45fb829a05fa29dc53b0bf5268616882fe8c37186c28b499f8a2a144c078429386ea106a148c29300c20a420acc0630529055e0ab815909c926761ec84910a15266e06780f88b1b187c2c6497b873a0eb2212c517084a25ec30e499989e6149c126850e8a7b179429e85af0541169e1e083ac8a7f14fc2d349978b4e1656314859492f7187c2f0458f8436145c4bd858e846302cc11845d58c521752136c51504d609b410981948ad715ac4cac60f0b1d0efe27783c701660efa4c9c1e5032526460f18194872b0f5c292850a871f0e3c02f839482a305440a78982931f09ac4c1814f131b07940ca498b86de0b6419c49898a4a14424c3c0ad002205b24c2c56f0c2e1612137c51504e609ba4c1c51504dd260613b852292ff017c031813888f30c1c433446f88de11e4272497d8a2e17ac4bdc60f0c41054e0a8815309c925e61b782fa82830de4033413b8282016c09d4977885e25d61b5839292e701f44b8c2bb03fd25be0f084bc882b1ccc1f2873886630b4c1984411882a018c208496d823625ae217836b082d0cc61a18367066125a613d852292cf09e429143e987f60c9c1f489658a2e17544b1c6290c3525860f3819692bf182c2f4c61f0bd12576256852287db0fec19383ec89fb13a427e495b873e0e8400b495983e2131a4abc3f9080e0e641f441a783e2069a4aac2f7061d) (ReplayFast.packedGroup 6 0xd40e08aaf025a07e2557c003150a1fbc0838ad7135601642ab85f50b3e04ec14d82829557137426885fb155325cc1224aa795ae018c2898abd13fd2a9619d8334953f0cec1c44a67894208924f7c06300b6144c19a804b0ea20f943aa49a780062a144d389ee94bb0ee44b149a795ae269c4ff8003150a1fbc08389ab00b2154c30c857b04b6299c0c6819d14b9299e56b89a713fe096c0018a850fde041c4d580590aae17d42cf80af00b601840a18a85135605fc1108ab7050129760578a3380b601840fd4a1d8f0e1db43aa808901ea035a507c5130a2a1b541f28a0187761e024ffc003150a04544fdca510f4527be08b811b13db1ddc4ddc3bb0fb526ae0e88ac8934f018c289880386860cd23f7cad706c60d8408d88208fdb046c08c880086cb27743fb40af80062a1405787cd00c6018428983650fca262c3f384810f57128c3f64365815e0d921dec01502fd0d9608b811b045b1de41dd87ea815f018c03084bb00062a143f08559022a041c03185130f5602bc3d18a9f022e046c3c488210112269c02c85530c32158406e83e5157a205a057c11500061f8454285590f56018c28983bd09461284057822d157a1e62057c51306ca02ba116c25b0a2a144c36a810700b2154c2ab86190bea15842cf8287022e08b404480d707fa0e64112422d95821e02112c22d044a258a1dec1070f1e27fc08b811b00b21ddc3ed85530aae18642fa85610bb20edc1dd8a42876f02241f2849f01ba0364205825908020ef41db8962815f0d8c08d80ae8f5b262c40947ab950a1ea608d88050fa2200408b877d09462b1235ac1f10cf119de4f7880d06b6205a2e2c55100b1159e4df87fc8ab32b440e587d08a6b1e3c165c149045d0a76289835d06c227ea142c28503ae07643de42858f96075440240af9402204a00cc5130a2a096c36a828707ca0f8c1ef84a10f8208ac11189628007045c08d8003020e018428a87750f0e006455480af0eee066c00a8ad70f12075c142822f00e201ac5558778850b018c22e846506061dfa117c9bb02ed02be001806300c2299c0018ac113d500660308515028605240cd87768007137426880af1466000c00c827d04960b2c114829d03aa041c1178145050a05d2165ca330006006411480af09ba134413e824b053a01c456b82cb023620840ea85150a6a1f6c12d86628a6b041c03180610a2614540cd8197002a067419c89ad06be204a165c1d5045201c456b8115020e018456582cb06ca2a92166caaf00b10b2e28a89ab153e06740cb429d83aa04540838061141e0a162b986070b3a0a12117c0611596096c3d4822f05761ad2117c7cf151e1eaa00cc11515c21e5451980af09ba1344125806102362b7c0018ae30fde00641178ad7100908be08a879514ba02bc083806103ae0d941178aa7053a05dc2bb85db0ab20164166806b0ffa1d3454b84a30fa10a7628984650ff6262c3fe83e50ced08be0eb8071044f01642aa86070ae612c40bb4019820e016c030851502520aec553807103922b5c4028365135a06740cb87d113da067c3a68a1d0f59000e057811500c22b7408d8003144e1e52001c061015e2b7456f8a3300c613742688ae104962b3c52e8089020e018c0308513044e1ffc039835700b215442a985550c2e186430385410a5e15842e2857302ee117425f880508ca1fec4c587fd07ca03640798019058a000c17e83050065006602d80090656006400d833b00961d32113cae3045e089c52e8089059605dc2bb85db059a1ff41ae83e505390b362898ac28597018c030845d097e2014232880314fa1fea14ec1070ab214d42b3805901b201c40798ad5053a00242d482cb059a180e30f8603099d2b8e28983bb0ff6262c3fe83e50d7d2b3e0eb8ace95c302bc0308a2695bf289c4004add946602bc26e84d104fa08a4125866c95b710cc18a8392959714543594a33815e0454030851309ba13443c68a270236092c3de87c714662ac41f287c113160eec3df4ab18a261454558827f0da928ce030806314662b2a56cc5130dc528ce03080af144e1ef426e84d1049604543c6851514661edc12d80b30d6528ce08d87c700c202bc51387bd03b228cc08a878d020e018c28985150336065c00a819d06721f041f286e30f760aec3dc807113592b5e0318061097516262a2858895ab016c00c801b15aa1d3252ec0610a2a050c0a48a5c95ab0d2c0254ad388ba12fa568c1d1038e1f8a567c4bb10092b36031806106b60d7c40588210903120425f4acb89761f2a519c51314652b260ec87de958f018c2898abd0f612b1628987fd1587262c1dd87fa9583018c55fc513157b0b4c19c4abb88ba060255cc285156f0a6c0ff4ab580c6018423b84be95670d944d349f993f205e2558c5130d7d2abe2ab8aad8bea167a555ca970e812aa6289835d06c21e044c5877e954f1f8c114877894af14540ef8a5693a3002402c89d10a5d15fe2ed857e93b727343e847a98a2a1ea44ed87cc954b01642ab85f50b3e0a1254fca9f0f452a3e0a78a8e9547076c25d4aa1824a02da54fc25b0fbd06fe0a781be953b022c54c4a9b84b60a1a54cc117016d16f62d285bc952f14540d68196952b078425d4a9394320162548c14f02d10a4628a829094ef29dc1524a8f8a2a06ac0cc4763817e1d8a546c5450a950fae1fc8399080e)) (q (ReplayFast.packedGroup 6 0x75c02c85550c0e15cc0ba8221016a0a644d382290ff900de28987d9006e204c068852b038a07840f581ed03ce1fac3e388010fb601c40a4810b06520db43f6452b94a6034601b8813103201cc1a980d100ca07140f581ed03ce1f1c40087db0292042c3f640d181a212ea1a2c353058e035618482f881a300dc409881906ee202c163830901aa200406887db068a2b344f84345861200dc40982c706a60d14409835300e616e4303855500b2071c56540d18006145414c8221103201cc542819b0f8e050c0a787b3003e00cc2a086170a5600240688a3c81ab00dc1bb880b06120b1c1a98073021603543ed81d100b2155430385b9068b0be418ac45d096d035628a8a8503361f1c0a781d5062a1eca01bc51307ca00dc03281ed068a035440187fc81ab0d1401b806507ca043406a8513100615f23a5c07100d61d2a2bec1e703d607840e280650faa1f9c3e08149096a11740bb85730c0e15f42ce818d03e20a0a1a2c03703da071403283e50a260d143be87fd0ffe0ef619a833b07790d1601b81eb038a01941f2810d0a260d1455e87f6815f02bc02c47f7901e1f04039835702921fb652d822e868b00dc0f383e5021a1fb201bc4bb01aa00dc1f2837706e6201c5628a0e811327343f3403794a62b241a281d110220f9408680d5134e203c044807306ae01642a985550c32181c2b0857b0b72035c25d880f06ae017c1bb880706121fdc01b818c9023294c06a834503a22b2425d83e5101e01cc086835700b2155430385b90aa618642bd85610006017c1bb880706121fdc0c6803701ae020c05b47f78286001c0a482f915761f0201bc0f3033a287428c8515069e1d4401b86d2868b0f94086834515861fb63f68a42868b145440787d506ae2a140cd8345028627fa06ac0d301aa20443fb81ed149620023fbca4b100227243fb48118a261f644084acf833e1982408c81107ca1ff40f689c90fe52b3652487f6947b20641a98acd0fb6073c51e4acd90320d4c5208acb939a1faa525c51504b61f6c54281e71586066c3e388130286053c0ea87b3003e292c5298818949701cc1a9822f00b211742a984bf0c320ddc2978a4b10152b261b984ba958b1ff40f68ac4958f01dc0334ac594921fca408c3e501a6145412d881103f22a140f3819b02862b0c40389ff06d212ea561c51503ce066c00a851306e60ce24ffc807101e1f041bb807306ae075425f89d588ba08ba408c25b07ca033c06980030a260d843f6837d00fe0db42fd87d5076e0cd4035801b00ce0cec01d81c515251fb61b083e50a260d143ecc37315790d1628a87d5101e2a140f38073068917ee1b6856783ce12ea1dec073061227521a2c19b06121f040a781d50f620c5602c801f015f1554002c5450065000e0308063022a0014035807300061d0c3cd89bf097627fa001c3bd0a26145436a800300c2018c00280730bf612ec03583450232096c05788048007018c001800500e617ec08d8117150a1f4c3bb87db0fae0ec43ec83150fda0c021dec00500d601cc03185fb068a046c08b83bd0ace204c56183b110212b0e2fd8063000a01ac03983450ace203c403805b15b52aae21983928bf7046c08c811700062a142898515155627b44d285fa955f20841dd87888bf717ec4004aab8236045c08c800500e601ac0018a85076e0ef4240825b1556159c3d64aab87761fbe3aa89bf10311eb650788128acf000c542800500d601cc08d83b715ae0f942518820890320043ff874d07ca159a1dec9a70e8226fc3c143b78fb61d243eb83e5137e1f52002c003022a018c0308513000a0edc3cb898b090227fa1dbc00500062a14083806300c20ef408b811902361fbc3d680590aa6155c30c85f50ac2176455784810a262abc4c583b7155627ac04480dd04b602ba555c789155620121dbc7d114861ddc3ed83b70fbd2abe3bf87d30ff62aae044825b01b92a9e4ee87ce93df144c28a89a584b61b522adc55b00b10ef60028003150a041c03180610a26045c08c811b0efa1fbc0fc87ad04b601642a985570c3217d42b0859f15ae0ef44c589a5134e27bc533c08901ad27be12d83fd0946204c1f18a67050d269e3c383e50f01269641083e50f510ef654281f904b6144c40583e5100e0a1c19c822107791fbe3f781d103a61fec24088048fdf2a143e887d3090226aa3f6c47d0fb91eb603180610a2612ec559880b159a1eb23d4c51313491df628987fb1002262c1f287fc83f3290c1f287da800b07e400281190fda17ee1dd877c83f3001456b8003150a048c3d440af89461ff2002c7ef15ae02bc0018a85020e018413e89ab00b2154c30c85610af62a9c08b811b134e07e42fd80d713da00140438089031a1d640ce8aab13ce1dcc0d187408bf7046c08b8003150a17ea4d3c5130a2a1b542fdc25b13d907e60798003150a1fbc0838ad713560164553811b022e155c2fa859f0aa618642bd8561015e033c4f681f9134e17ec4f78ac3033a2aba561c05b143b00ac02449ef943a0eec3a045fb950a26ac2fd89a984420a1a4d3c03501ea28741dd875883f301840838003150a02bc3f78ad7135601645538117023627b44d385530c3215ec13e80630a26146455581f9005e27bc557819d13522b0655e834e955f06340a387b509462b1a0fcc061000602bc13e8a85022e2aac02d851b0a32) (ReplayFast.packedGroup 6 0xc1bc841a8033144c01b80190296262c4058223045608944008259141a27c212cc82104b2074c1b18149058b119411742258456042c12d8224845701ac03987ee844b20840e985131316202c1b180590aa2185c2a382250fd6130440c89bf06ce0ef43aa42258a26262c410880b06c6074c02c85550c0e16e42b982250aae17d42cf800303ba1f6440c822b01aa11744d481848457077428982c50672017c14142259042074c40580030f8e0524232817b044208a405d8786844700dc00c88210a26052c4c5880b06c61f6c54287c703ae1194112822b1002042c111422580321f6c0a58071044a076c3f542238446144c4c585331015088e289898b10160c241988818829700dc00c88211026052c038806b0fd61d54111832583b62a5a0a5c03700322084409814b100208ac11142598f8e0d943f0422b8006145454281e513821f1c0cd8299052a06740eb814304420a6c0ba856f0c2e16140f98aca829700dc00c882102962a14111c4a30fb5052e00c87c7006e20841af810b03b201642ab85f50b3e0f841f3814b050e08ac111849f12c5052e08581d904b2052c068c46308be258a066c7ad00720c94044c0cd0011006601b808901a20b2400c806b00e61ecc2404019811200dc00c80d1059220140e98ab3021a144c02c85510c2e151c3de87e10fc613043ff83e309010ef60d083bc8f7b00dc559810d0112006406882c9100a074c02c85550c0e16e42a886170b96000c0ee87d90f7a144c4c589a70fef12c436bc3090a261b5a3dec7ff13ba1fd236bc0d5058a101c54f833687c706841b383bd954a1eb2068c019100600643fb80d100e201ac0398481139a0ef2068c089006e1fdc289801913162acc08680d107c62acc086880503a601642aa86070ae61b5c2328a0a8daf1ef44db87ba87c71fec3df89c30fc9034601b8ab3021a02243fb880503a601642aa86070ae6134428980191316136424680030a2a1f644e486d7021a074c02c83df07c6097406888108fe31fec14a82ab0fe127264e4880881a303444d34811800614543de8811052903462aa86070b72119406849c983a6000c28a87c30ffe05242328299044205ea4d3c9cd0ff51fde04482c984b60b223ecc3670102019a164c5150ce9022601b808905922a143d987d08593006428987d90fee00dc04488050032000c28a822505920a140e681d7052a1ee4408c2ab0f750b2628985150336005419b833b06720d9c0cb819d13162acc08680590aa2185c2a387ad068e0b22402c7f910091fde04485130032262c3e887f70032200e28987d88fef29343bb8a490f9d022600c851301121f660328abc877b1d2c4df87e88113006401b8513044a022454281f906622a144d583df07c6144c3eb87d900be0ef23ecca850fae2acc08689ab00b2155c2fa859f0fbe1f643be8283950a26ac55b82828fb32a143eb8ab3021a26ac02c85570bea167c2aa86070b721f7c12c80d108ba0edc3bec4c10f990ede0c2822115710896001806900e201ac03983b700ce0d9c3f48a970ea5022601b827d050a13442898019131613642468ab3021a145402c85510c2e151c0448225032e066c00a8339066e0d9c3be80cf0daf12c436b47ad803600f23bec33b033a01642a886170a8e134426c848d007e0b2402387518962193a164c7530e8e1d3c18484650a65089601b8ab3021a09f414280590aaa181c2dc85510c2e151c26885130032262c26c848d07be0f8c28a81f90f6e119436b80cf04b203443eb83b706ce006c552803a81a303541648a5c8113144c28a87df032e066c0ce8015029e0cdc3da833b068e007c01e875680330f9401b8ab3021a034400c87d5044a1ff40f481df01121f62112c3e500321f5406881c5006e205c1ef83e315660434001825b09421d440ee87e700e201642ab85f50b3e0a1c11082250ef91d461f280190faa096c06881c5021a000c3e081490ea20884114877d8176269a3a8c2870b3a02d6303857302e9006606881c500ba00dc1f28ab3021a000c0f28a8503b61ff43e087e700e201642a985570c3217d42b0859f00320a1c141822104520a6c4d38137016a03cc04180d6803300dc559810d01a207141f281db0fce01c454287c1102e07943fe806500320f7c1f18259029611745128a7d1029052e02c85550c0e15cc1178179029608ac4b140d18032000c0688750811301c4044475180fe019a068c03707ca205c06887d503a62acc086805f0ea2016403887e703fe0aec3f94751806e0f9440b80d10faa074c00c80030a2a155430385730ea21ff414c822113621ecc3e047518aae17d42cf8369100e205c0e9810d04b60a1c3d68329844202ea068c3e501a201c403587e7152e1d4200cc03707ca2acc086880f00e60ca40e280590aae17d42cf877d0faa00643fe81e903be1f663e089c30fcd00661f2880f102e00640ee857c80330f9400c88168efb203c40b81db0af90ca61f2803700060ca43be47b3939a1f823bec80f102e019c03e857d89821f9a295ca2105310ca61f2880f00e600dc40b8ab3021a000c28a805f06f60bcc06887d503a601642aa85570c0e17d42b9859f06521df414c822113621f0411a87f286530f9440b81d3101e043412d8283053613040ff87e6803304340e9801881a300dc1f28817156604340018515150a066c3e080110286))) (q (q (ReplayFast.packedGroup 6 0xbcc26c848d0a2a0194289800301e200440cd89ab002603bc079807306fa0d4400c87b506f60cdc19d85b90b3e27b402c85510c2e151c36a818b007e1ec425885cb93ca1d5a2dcc2f309a2136424688210f8e1e1c232841e8b3f26ac184807313a514b63ef84650f6d12863db8777083f08a4363428380e60d4402f806500321e8c0ec852d150a1e3c52884a106e21ed43cf80590aa215542ab86170c0e17d42e585b90b3e17643fb82830816095c20f83b9076a258a296c0190f46076418482f300e60d4428984d909a212343c684650a5a29441b886d70e2514b600c83250a5a1d0a36bc0190f461e3423282f303b201cc1be83510f6a0dec3cf80590aa2155430b86070b9616e436b445f88be00643b2ca630f2a144c28a80030ea703c404680bf0ec9117e0f08a690e8a117c25d47458032000c03580730ea627943cd445f80320de43da837706e60d4422f81d114d207843ed87c50e891f6e00c80030a2614543eac797135e03c43bf808d0ecf02fc3b347c5803200dc3cc8813135e280222fca6908be2a143e247cf80fa17ea3e2c0190f1e1f0e4d787770a26145400180f1011a02fc3af47bd93ae150222fca9508be078400c837306f20ddc3e187b90f7a1ed40ea87c488bf01ac039845e8f8b0d440f08019006e1d163cd87450e8f26bc3a347b98032000c28985150f2e1ee43e947c38032000c28985150f1a1ee43db47bd8032000c28985150f321f543dcca0701e11ed608781130f0e26bc3cf45398a720d123d9c1ed149d17fe2ff85b30b620a923d8c5130e251ebe5588ad882e3144c0b847a586a2159a3beca350f951d5602c85510c2e161428a85cd045e08840a18ab1033206740f9474f84b608a4357474d8a26280a3a4c0650a2a066c0cb8143033a261201bc0590aaa181c2dc80368e8f0eec3c1474586f20db440c46d58a26145436a46d38216043440045cd93f201622bec1cf136115be2018962893f0204240c1db00cd118e03e806687cf01642a886170a8200cc000822e877b01f409c43658056012a00cc01901a7144c344408988ca1c4a01bc3150689006600c8037011201c403980d3139a12020e6ca471009022600c85130006022420d40d38a2625b43ff40cd8a260ce2044c03700320dd41bc880501120f9c06684c10fc9033600180650a2a00dc00c83750fe2022601b801906f220141ba836b09b2134404487ff019a1f843e1848d01a3119434940cd8006019428a803700320dac04487ff052a0aac3fa4089806e00641bc8805019a02243f084c10fc5022600c837906d6033401b880501120c241b883750946000c3f38a251421033601b801901120dc403280030a2a03343fe829505561fca066c01906f200dc2518804811300641bc80370112033454287e10fa1033600c837906d6022401b880506e20dd41a884d909a212341de80cd01a616dc23284c10f71033606880cd0af903460e681d70f71022601b8089150a2a9c3e84089806e00641bc880506e20dd41b584d909a21234044836501a2118c19289da88c700dc4e6874c81a3146401a833f069e14543694089806e00641a880650006145406980cf01a200ec04483250fa20a5415587ce811300dc00c8379100a0dc41a8874901121d1a068c03700320de4402837106a21f543e0808983ae022201dc01b067e00ec2a486190b9a03421f3c36b06ea202201bc019006e01ac039856f00e21204231851307ce127c1a383348bf7077403343e780320dc41f3456f8a2625b43a9449f8a262a544b6880f09462072240c51312da1fa2231c51312da117e3a983250fad0f9e01b807300d601c400c836b044a203c3f48753064a128c3eb43e388360f861ba837910190ede02f806503f50d9651285b685930de412cc1eb097500de164803684570de454a422586d60de440e40d18a260c245398388806f006401b85130006276201bc019000600dc115822503b2042c00c80030a2601642aa85570c0e17d42dc859f01a22a143ea8365150a0edc1b58259077b1df43eb43b78006282212cc1dd150a076402f836b0fae0d1422e83b681a3089400c80030a2609641de80d10526201a068c01902160f8c1f383e101a10f8e001851305261efa068c1d900b2000c28983e30a2a066c0a185550c0e15cc0ec817702ea080c06843bd83b2042c02c85550c0e15cc00182f3019a1f045128179044208a405d8780819b01640018513058e03341de83e380ca106a1dec5530c3214bc2a886170a8214540cd8143029e1e9400f80090066021c185875d07561f12066c0030a261454232841b00ca066c0a1822e8113016400c80030a2a076c5478325032e066c0ce81430112286c40385530c3214bc2a886170a8e1ebc3a7801f0199022602c85530c3214bc2a886170a8e0ef400f82c50f821d1c1638088877b154c30c852f0aa2185c2a387b10e8a0b1c00d8089811200e212cc1d9021601642aa86070b72000c28987d50f6e09641b2c2930fa50966001851308ca0d144b587d6844b006401b8003044a08ae50d8676844b1f7c542827d050a042c001851300b2154430b8541044a0a4c40642258006144c112830b0612207c40e836b0852105a112c0030a261454019801b003e106c3ab87b500ca284a111c223100e1f4c1a985fb1011088e1ad83550faa17ec407414b839607543dc40378a26) (ReplayFast.packedGroup 6 0xfc4ec87b4807f144c01b898b0032000c28a87d5031600dc01d85130006145406889af01e2004c19c803f06ce0dc40b8c78307762062068c14b00760c8400c87a30f221e3450f836300e214d455f80190f460d8c1908a1f044e1e3201dc373157d00de01b803b150a0a0c2898515000603c404689af0bea00dc01d8a850506144c28a800301e202344d78a8506f6107c2518a38807700ec01b818b0032000c289828501a226bc0b8810f0f6a0a4c3bf4171831600dc01d828501a2144c28a800301e202344d785f5006e0a140c5803b01a226bc26e84d1049608940d7835d06be0d4c0b8881c835f267c2898515000603c404686d5135e167c1f081af0eea02fc3ae41af80b2155430385730aa2185c2a3819d135a12c4558822f02f20c9c0008145045200f43b981af0e810f863bc80bf0ec108962dc849e81a3006400187a305061e443cc87970f1a0d7c0688a1b0f690346038801900b2154430b858501a21dc411484b10b9903460388019000614540688011011606640cd875b033a01740f980c509820a6c3ce8a2b0f35034600180b6807700dc0c580d1150a0a0c36a82830a26145400180f1011a26bc179867707c217d42898003083626bc2898515000603c404680ef01e6089429c803b0946172a1f0c2830a26145400180f1011a26bc2fa837b1376128c557437b8bb21e2214ec7e70f561f32068c0370032034414e87b50dae00fc112429d806e03442898515000603c40468011135e0a7420d803701a226bc2898515000603c4008808d053a156401b818b050a03444d784dd09a2092c36a82f30cee0dec116899f033a0bcc26884d9091a12844d684650b6e09fc2e6437b81a226bc36a85130a2a000c0788011011a0a74179867708be0dec24f8149144a08ba14ec51500ca0f82068c2f309a2136424680190f4603443c6422780321454032819b028608bc0bb87b50a6e0c241124037806e096401b86d7006e000c289841b031600dc113829d0006144c28a80f10026159c3df830308ea1f222b3c18b006e089c14e89af00061b54289851501e2023425d81e70026052c29c8767060617d40a489d506ba1e1c05f876c853b052c00c80030a261e3420d80190ace1e3c0a4879100e21ed43cf829d0fd9089e01b8259006e089c4d786d703161b542898515000603c404684bb03ce117c2fa46d78032000c289841b0f691b5600189e50e95117e163835b0296000c4d780590aa6155430c86070a5e15cc3e1845f0ab328c43ba445f8a26145400180f1011a020c4d78149001200743ac82c5845226c2113c03700321e6412c818b00321e440018513083600643c684bb03ce1e3c0a4835b039601c43da87ec806f062c00185130a2a0ddc11389af01e202343b3818b0a2a01942898003044e03c4008819b08be02344d7801906f21ed41b680370302117423b82c488bf2b442ac87cc858b1b5440d40378a2a144c001818b044e03c404689af06da0b1401b85f4858b1e0c05f876a806f0d440c5814b00320de43da836d0e8a019401b422780320de43da836d0e8a0ddc1a880650f221e643cd8797039600da0c5c0190006144c28a818b0f2a1d4c531418b8006062c3e7818b0032000c2898515058a089c4c583390f2e004c0784227858a117c142818b0006089c23181db0a26145400180f1011a26bc24f85f50b73144c28a800301e202344d784a30a731d7c05f8776893f144c28a800301e202344d7859e844f006400187970f461e343cc828306be2a3c1928a1b0f161d0c3da814500d6089a162c18b0006144c20d818b0a262af4268845f0316000c26e82c5093e26bc231824b03b60dec25084a31402204a250c9af155d127e00c80030f36127c14142c588be00643da82850316000c28984dd09a2145416289af01e2118c125808d03b60dec2dc859f077627aa162c07305e619dc00c87a30f1a1e642328538850700644fd418b85060b14032845f150a12844d785130a2a000c078801109ba13440c544a18032000c3cd87a30fb22942162c01905060894032845f0006144c28a82c5094226bc0788011011a066c3ab898b0fb22022250c79b06d21e5a112c0650032000c289851506d608941b8879b101e03c4251801103361f5a162c28300ca006400182c50fb21e6c3a38818858b00643da845f050a019400185130a2a0b144d780f1002202341f0c19b0ead0dee26884d905e6123429684a0858b0d4403280190a2a1e8c3c68a51064a066c3a1814300d60b12141c06508be006400185130a2a0a0c1f087b50ede2a144d586d7135e03c4008808d03021da4542837d06f611f43ee8823094620523b7c01905060f843da845f050a1dba1f0c06500060f8450d83710f72128c403476f80ca000c28985150dae26bc0788011011a066c3ab876993161d9e3b3877e8eaf28e42cf84a30be91b5e039835100ca006428985150f2e1e8c4c58a510f322a3c19281970f161d0c0ce8059003e0cfc50c803c8dab01cc1a885390beb1e0405f876885071374268845f050626bc01f85130a2a000c0788011031701945548a70807f14540328513000603c4008819b011a26bc26e84d1049600fc1b8818b021e1e243c085d989461dda0c5c9ab031614b43be84650b3f1e2420fc0bf0edd062e17984d109b2123403983510a721f0420f8780807f26bc26e84d10496)) (q (ReplayFast.packedGroup 6 0xc398432580061c92190c0030e390c562548522859b20cc07a882e859317f42c1429d822e02ea142c5870af50a0e02e84bc84b310241668286845b046c2168138845710b409d4227885a046c20c422580fe0e42111c5db0b4106be2b986070b3903be2d285c680b3022401d851503be0aac541829480af01b40d28023007100ee02b803b00061ccc397811501de03f407989e5135e000c289872b0e4228dc38e871f0396043c01082230072152430c8553035e016439a835d12da1ce2111c003033a06844cf872880af015c01d89af0a2613742688515022a03c40088a71048a0aec53d40578076144c28a811501e2004402b814b8a2a2a1a02bc03b135e1374268824b00061cbc08a89e5135e015c044c0030e59015e15d87af0006146439387330e421ca4114832709461af439e8a69069d00ee01d8a8500ae27ec0f584b708ee1e8202bc0570446096c044803b150a144c28a814b0ce2000c16484148297000c39585130e7a08940a5422380762a1401b4089807601f40ee808903fd034608b80668113000c15d872c810f016c02f841a807f000c39d403b8112015c01f803b0a26021c4b680d1044607e2112c96d0447000c4fb414b80061ca420a89ee810f000c20a80d28077021c01d81e71451021e28c851b007e00ec0f38515032e066c0a781c300ee052c08587a500ce0db41bc81f903ce000c393841513d20c543aa403b80061ccc04380370a2625b4001803b0e7107e6001872a839b155c02c4087807e021a0d7c353145d021e0a5810b00061c9c39a87290e5601d41a9825b029201642a986190ac215ec0c6819d0342067c38e87250052279c03b871f0092021c07980d6807f000c397803f0236137426881af0496000c28987270e42105411486be835f045c01f40d180061cf201fc03f0113000c391403f807e015e001872e807f015c28a803f03b6065c0ce8325151e042c04481af0006034439941af810205c61b4806681a3000c39e835f01a1022608580570cee145401f81db032e06741928a8f011205c4040818b86d6019a044c05709a2136424680030a261c9c39e8731082a022202bc03f15460ddc001872f00ae29a401f81db0a2a065c0ce8325151e0624111817180061ccc068c0030e4e1cd4392871d03aa008c19f806f152600f202bc0570f2a08ac3da405784561b4a01fc003007e03444fd817100ae1cbc26e84d10496145412d818b0f821e0411486b283170bcc26e84d10496062c1bd84a304521f2a0c5c25b0a26145435783e509460f8c410405780061cbc26880d109b212340b889fb09ba00fc125851504b6015c3e08781102e289411486b080af05c4068800300ad05c606889fb09ba134401f824b0a261f443db8777045205c417982930a2607e435f417189b213443e9848d0a5a1b1a068c0030e4600fc01b822b09ba134412580030a26145439387210e5e10543a7403f806e00fc001873300af128c39e403f80fa078426e84d1017625c4121403b87ca000c2898515134a1cba01bc0030e5100660f081fe800700dc4e6800302e20062001c0370032000c542803f044e27944ef803b0cc2271c3d3403b803200dc11387e1000600fc0f480ef0a2a0a5414c812f00ce0de411e803b0ef204443f5403f806e0064001851503d20a6411e8a85007627cc1648282803300dc00185130a2a034400c89af01e2004c19c8065144d0066068803f0076014c02a80370032000c28985150f1a1e4402b878f03ca0a5414c819b0536088400a87490671015e01f80190f1a144c068898b0f2e0c8401d805700a6015401b84d909a2062c3fc848d143e278c32e8a0b13be14dc4df83090f35062e01b81ed1591034601b80030a26145406880f100222814289851501a2000c078800b002200fc01b818b053a27944ef866102d21e9a0c5c037135e07b451340d1807e00ec0298055006e006400185150f1a1e4406889c103ca066c0ce82950532050c4e240d180321e6401d803700061454141878f03da0a6411089b30aee12ec25b85db06da0ddc22e85bb0f360d143cb403b806e062c0d7803b044e03443f041af839a00da01dc18b0006144c28a803b01e2004c19c8065035d00ee0c5803f0a26262c01b80190f1a1e5c3c881c900761fe41b18465148214d20e6c1cd139a1b520c5c037031608945228037000614540f48299046a1d8c01b80030a2a07a414c823500321dea113c9cd006d089601b818b000614540f48299046a00643c9418b806e1374268818b039a26bc36a8a8b14ae0aac12341cd80e200dc00c8a78831700dc0c581c5039a26bc51341cd8a2a00dc00181c5052a00643c681c90b2e1e420c5c18b006e073425987f8839b062c1a88a47006d062e01f8037031606bc0f281ed053a1fe43e184a313861f020d7c9af144e00da0c5c03f006e09f400c87910f321e340c5835106be07320c5c019006e000c28a805914821554141878f0c0e07b42b9852a807f00dc00c800309ba134428a81df052a0a641558a61048d00de00c8765031600dc01f817181a2144c4c583210032000c28a81710f521d343cb80f100260ce41b384c1101105c628980030a2a08940d780f10026023419c836706e208b42cf84c102e106be0d78abe844b000c4d781af019a004c05b41af80321e8c3c8836713e903461b98258807f144c01b80190006) (ReplayFast.packedGroup 6 0x9343ca82428ee70bdc1e484f90c2214e423444ed840613b422f44fd8ee613f23aec5150eb91f763ca879e8fb7058c3ecc20304311f5e138820d051209aa10ec73104391dce10187728fab13c424647d385a6005a3e8c2770c1d1ed627387b48b5f16bc152425f8196097a1c6c38d00cd1f3e29285228f9b29dc27c47cb82ba053c22d40ed823a024c07647c980fe0e4a3e3c77309fd1dde25984a10c1626543bb84fa8f8b123c22087c48e5710e439547c589e2121230ec61d05491f0e007816c8f830bdc23447bf822a019a3dec1db03fd181e213860701f11ee602e805b0336004407547b794da13fa3dac3c50bb9001603980048f6701b44fe454d80da15323d8c1d1153504f603e813c8b9301f42e44551804615423adc10d0eb51c7e0ef871e8f5f074c51f44178242105a3b2c0930ec91eb603587ac8f570b4c19947a988ca14da1fac0e707e91e9e0f380668f4b0dd424f47a3813e087a3d0c3d5086d1e7e10682428efb07740c245d98022002c0b6413d857604f229bc5d90a6d05ee0a4817a8eeb12c437c4577930606ac2bb44798eea21a423c886a8eeb1df43ba479d824202323cdc3fd13351e6627282d50f2f112400b479582aa264220bc37107de105a25bc62b02c618c225ac4b500ca12da3c9c1dd03011d2609c8749026d173e23285ce8e470fcc19c46298c52109a2bfc4290b8506360c6857f0e451e4615284270b5f15542d7478f89aa138c125478d86860e423c5c1f105491e2608185228f0f13541d64551834a00f215ec61109fd0ad615e82b4861f15441874783906222ec18488bc8f030c2449b477f861a24b23bec30b06122532228c163043e1cc4228477b839e282a3bccacf006d1dde264821a8eeb250c18689448c2713e422f86088aa31544309444d887211323b9c60b0b1a08623b8c16308a1176600380010bb11436279824d0a191dbe184886c8edb1cc410c476b90be239405f88c0891712ec24545eb8a2a17aa3b4c441091114de29b81768543265c150476784e609aa3b2c11d016d1d8e0a285cf83ae05da002c389000a173a3b0c06300be04fa141c05f05051d7e0ab817e8ebb09d4291475b87ca03723acc11303b20a1a2a6c1c70a991d5e0888a648eab01dc07f80488ea7023c00680ac8e9f0b4c017801682f7073c0bd474d816e092a30cc2710c311d2e45788b1076622922f3c5150bcd1d2629489808e8f13cc24b850a8e8b10ec22647438232189a253c4b1087a129a3a0c02b00a11cf648589130946247239dc4f10a1b149c28647398702130a39bc62908451cd619389568c2b086c2ab861509f11cce25585228e6314bc2c8472f8406029410d472d8406086a118c4ef046111b623684e48e5712a4297844c8e53078c0aa81808e4307743904727805601320adc15b02ba1392392c4e502ba260a391c1c714c91c860a6818085fb0b4417e471f80fa0464033471d80fa046c03346d783b606ac0a781928dab1144369c95f09f51af621d844e8d6714ec30846b1910e030c43846af8a4a19de127850e8ce301fc03b88848a9b068401c854d031919760848a668c531554267462783ca019a312c031002d188e27a84e4850b071c0f982850319188608e809301790a3e08f826703ca0a3a2d9c26713250a5614a82650b65187e0d98079009918764ca85aa8c330a2410682688c2f10e4227460f8a4e148a046c08d01d5181e2b485e08c0b079414b4601881a0cca2fec3d712f515262a484ce8beb039c1f94443888a110c00b45f1873a0f8a2f7c0e70bdb0e741f945eb84e6148a2f3c2710a45097e102825e8bcb053c0ca45dd94da13e20b4c00b02d1127e168831105f511ae2358539093d176e016816c8bb30be43de80328baf046c03f818a8ba3047404980ea8b97017c02e84ba8b93045c157813e8b8f10d429145c5824602da2e1c3dd08250b761ee841a85b70b6c05f80c511d50b6e45480c311890b0616e82db09c90ae616082b90a45020604081fe85fb0c4c17e45c18246019a2dfc01101590ad615a85228b670a5414b82750b6516ee1fc84a08b73018409b45b783be17422dac25b0216035a2d9c20d1305050609381408b63048c3d9459786f2165a0a0c1ed028116961ba82fa8b430da417d459f80ee04da0dac1b7036a148a2ccc01505e105460a881688b2f07b425e459385a20c0a2c3c15302dd06f622f858a837306f429081b88ac300a403b81b50206012216bc5170ac20a8216ac2d705aa13922c2c029036e0d34026458380da008c0d289fc8493022c05b42418482135c124457b805a261a2bbc515131d03561aa80d488f30c3423c455f8c1e157a2b9c60f0bd512ce30f84b28ad3187c2b440098c0e00222b6c6170b89159e30b85c28ac316cc2d845598b6616622abc5b30b2515562f385e48aa7179c2eb45518bce17022a4c5e70ad914e62fe85f08a6b17f42e445318bfa16fa297c5fd0bd9117e314845e859f18a4167452d8c5217ba295c5a50bb9107e30c841e8a2f189c28b44cf8c4a145a259c61d0a2d12a631185168943188428b449f8c0a133a22fc601099d0b3e2da82ce801314c4004441f8a5e002220ac25b02160744140440989e226721fbc07f12ed09ae28a826a87e7144c1f943f58a260fd21f8c51307ed0f8e28983f084d3145413443e185b225e2001c0030e6d0dee001873486bb)))) (q (q (q (ReplayFast.packedGroup 6 0xeb445f88a309aa0e7c176802105460a2c133870f03fa24840a1854d124902d6106822104ea03cc12a826b0fe6260c47d828b02861e5432e81fd122e158c49281c90169094613a812b01fa17da10ac51504ea08740708215095e148c12884e304020cb41d6809f0e2a163c1fd868084a306f410e80e1042a094413a812b0bee032c07e83ad072e0a52128c27501ce17bc13685f6842b17e41288275037a1754471812b0bee03f445f80bf10b9038610e81bd0a4a038426b820d0ced038610e80e102bb06f413a85150f9e12bc2c0828b051a085429284f30a1e08d40ae841b06f20e3429284df05ca1d1c14987d482bb0d040de40e1837a149413a85150f9e087425783c50682039c070841b00ca0de41ba829704d203f43ca8195075a057417287f70faa125a14ac71505ae1c2a131c5ef0c020fc210ec1bd04ea145419785f904ea06f410e83d70ba609ac13480e10f2a02dc13182ed037a0f5c13a821d04a20f5413482e10e1e053c24e865f1211098e1298240843b09d410e820d04ca0a5413185f90e4e0412131c1bd04ea1454131832f895e171a14ac05d00b60a5a131c21d042602ac0b7809f037a0f5c106825104ca080419782630e2a163c356816311e20f7c483426384c609b420d806505290cbe271832f07e108760de83d704390f160de8275025617da10ec6ad02c608721e1c6e1034e1a9a10ec6ad043a1b9a1a0c349086d0cb60de84e3086217d216fc4b10f8109b613a80e10b55087635b86bc842b06f40988067065a10341fa41bd837a0d0438b81bd0d3a0d0410a83f90e2108563da8341037a09b438d41bd878606f410a82130402138c1e283d107820eb404f80ab043a005c1e982df0d3d0f461e2843b078606f410683ed07a21a5c35283990c250f460b184fd0d850f1613683c30e3108760b1821d0d790f0e2b381bd041a138c1e183c50d520f4421d83990d350f1627383c50d75159e21d81bd041a0804271826d0786159c34c86a7077f13bc20383990c060efa2b3c26d037a10ec27183c3042a084c0b187ef09421bfc176844f85c2005a1f6c56703790b5e1fd83ec837b06f432c86d505ad111e223879685af06f41368718837b06f41e882d7037a0fe43db438d875a03f439242bd857a113a16bc69d0d1106f635f82d7037a0e343eb41bd8d7e09b435686c9073210ec0b1820303790b5e13686bf07f20b5c1c6c0cb07190b5e13a826b0dce09f416b46bf84da1a7438a469b8c261a6a2b3c4e30785151e2b38546857b14bc15e418d838e0632309c4e90c251aee0b184f912be1af230bc12f00cd17a610687f50f3d09b6136868c8ba709d40088704837b13bc0de87d88843058c330426d84da1f7c1a084210d3a1c443628399080e0fe425983bf8ba60efa210c26d0fbe1a7440b8527096612a425085d30bc214bc2f48399080e0f1c1df84210d360e140b186bb0c2e102436345e98d521afc0b187e68bab188405c8011042a1fca136c26d0d3a1b8c2f487010baa1a8a380c1f107f21fea2f4c69d04da1fc42f446e38dbe175437145e98e020f1c29a426d84da032c34e87ff0bd21fa440bc3f90d111ffe1c686a88fd312cc30dc5a90f1517a6371838d87f20e32136c3410d221fa4136809f041a080434e82e50bd109b613a826d0c3517a62c783f90dc617a4354426d80c2046413647e984ea09ac3f9898302ba1ffc3f481190bed1ffe1d487fe8e4b145439287f28d3b0e741e1c0e704ea0f0c2fa432f865e1bd22fcc2ed05c21bd22f4c16303e21a741c289590bf217a435e469d8c3a1a723edc2030edb058c2ffc76d0d79131e2ff84c68abb16342ae46b78ae6069a1c6c96507d50e2e1c5838c8d3b1adc3ed869c8bab0e642ea481583d61d7a3b9c4e70ee5204e04b80b89023201c407c02b020920363ca8801846a09a2302c80107e117de4c1860504d513160f884c48a5b14b42fb480b86e20cca404c1eb02fd201e08280770099188e2208622835f06bc1404773887a12c43b948058dea09a20c8c15f0322019a401c0b7048120061b884188fff09d430d811904d51cde37a826a8e1f09d437a80170e0b038c3f946f58426085400b461b820a01dc09f45d5880e0fa21f6c61b0baa0fb21a0c27506820e742f780e707870fc41b885ab08310dfe17587aa86830d0417582e70fe21c1438086f506fe0f0c31447058e0a0b9c175840707320f0c1f486f08e0b101c39b4535870618a21a0c70f05d60b9c3f887050dee12a4193853507020d023fec4e709f51fde26a83a70a151d36144820d0e99121e244848706ee0bea2d5c061024e09b22c0c4f3041a0a8e13a87f6834f07c413a85810b56069c0c4826904fa0a8a3fdc4b30b520a923fcc54901f51fde135826901c2038c3fb45e78a4e179a3eec61905121f723b8c1a5043d1c3616983368dab058c36a877109921db207cc40101f1181e20086068e07058c32c46ff8dfe0fec1fc87028dff1c341ff86fe8fef1e543a6465f82c6197a3fac79504d11fce4c1898d04d51fc63f883f907fe1c023f8c70507f61c3a3f7c573089d1fb64af84f88fd700bc178464b8fd61c14201864a8fd70ffc20086468fd3145410684f309c91f9e4ca87d88da71b4c3a247e583de0a923f0c97d0e89155e2ab87e08fc715cc2d546138406184a3f0c4c90431012603b80488fbf083430c828909e6) (ReplayFast.packedGroup 6 0xd6c34cc3dd0672220a2d0c4bd05b115d634c88808717025416c809310e6042c0e281d910ee0e2c0e683510aea09f400884bd08ba1dec1af438b820e01a438d806706da221216cc09304fa02540088107111a0b64034871b00ce22141b3888309460d7e241887885b322341c5809310e6071408581d910ee0b6453289bd00260d7c232870f11010d7e13e81d910ee02540498011020e120c43c832902f50b661b1835f05b10e2e22e888d012621cc085827d03b221dc04a81c50022120c43c84a311060b2c009810706a20d641b18333110a22041c585a08907066c3b3819483b31a840ec447f88fe120c27246d984aa066a2bbc10701750986008818083b300440bf41c584c20714008817f04c215dc44681d90e2915de13081c500221b6225dc41b111109860e2887703ae223425d8877039e21e40e280110336075c446837311060ddc44082c706f222240e78879039221ec0ea887f0106004c00582550dea099c13088730eb6158c2bb8875028a002400f88248e6f044c239823710fd1b0e088810d0d851c9605b88708e230054387c2ff0e0b0c4c4454703862e168224ac49511151afe1ac81d9142d1aee43f8697821e21c408586be8a9b041c05b453390fa25cc0ed887909460c362a6888283a7074c089887f0d7616da0e9c3090e360d8c0e9856d0a820c34299846510ee1c8443a801f006514ce0e983630e360c24299430d8e360c2422e853285fb117417e887703ba1df40ff81fb04ee1a5c2558495049a21f217ec45d08ca22341bc896e820f20940838705110a1c444408063061a127c44341078e0a221408383570e1d041e38288850e360bf43818877020e0464412887f03aa0f9a38dc07310490bf622e87111102018c17e888a86330c6444547118e22046c38cc3bb11111c16412888b00c6016c38087048e2f01c44124715846a21fa385c47d03011c0e385888d0e062092388c11710e11c3e08d88888db31b640c0470b956a222a381c7030e0b045c3584703911621f4031805b00c225cc43d84c1110a1c0618f8aaa835706ac0fd46ff844205fa057c073015d1b9e03e80d08dc721c411ec23d10fd1b862cb888c85b3220c16c88808dbb0eec35b46d988ee222a36ac31711151b26184830b110a10a444346c783a2285a312c2d50c491b1643e823910e11b0e43886bf8eca21ca34ec111021a1a7443846bd898221ea35dc2ab10f91ade05e88708d5f0aec43e46ad89822232354c4c111091a9e03980328d4b0c2441246a1847221f211ac23510f901d603a81d7061216aa23ac47511151a7e1f088828d3b18844394473820e02ea236c47308d91a6e34d81a3033e224a34dc88f0342234a34cc37706051a5e394872103811a2e20087908b5f026407544238b5e108a29ac3ff0a691a061c184268cdf068c0d088ac8cbf12b44b440cf819e23da242c4d709c2121232ec01b0f65185630a865d104e067c415465d8342068c422461d880218a230ac829108606944274613880612ca301c7ed0e89180613985f9031e20122fcc01701d21cda104c1c100f2012a051c2090146086a2fbc401096517d6381868a8bdf0d2c1b241af83aa08a40d78178843b13d412541238486091c091821d016d17561f8879d07c508ee272848d02ae08ea2ccc00d0b3108ee0f4823b02fd174e255845a840f081c10d45c7802a003413a88048b8b144c29145ab86c61ea22d4c06b00650c061b483008b1f01fc21b4589803600e20c9c15b032515361a1854c8b0300bc056457382b6264a0f9c58903e515ae23884e48acf0bc400980ac8aa3016c03183908a9b0d9c3d5428580161532090c12101d505be018801705c605ba0a3c147033e0a122a6c01305e113f60e3819f135912a60aa81e302fd0b661b782d9060512861f883f305a6202a0c2c1eb030905be018816e861f0c3c27c4469822a03aa218c115158d0fd608c89ca87db055c0c142a985660aa429143df870610921e9c52d08d10f460388032878b042c3d843c380da154216bc4ab05ad0e5e30e8a5e854b12cc25085a9132a1dc4152438d87f612821a7c79b0ad6297a1a0c205014a1852197c8bf10ba02fc471432d838607040fa819a864b135426b809c86431384269824485af11140b2845a857b1f2c0cd42a3822a03c2145c28b0dcd07e600b80e30e6d00de0fc803706410a560fc803b052a0c9214fc1db032d00de4e08661034200da0b4c01102d10a564dc8778819b033401d4293848e1714121428d83d2060206fc0df022e0272145c6d904fe1b22136c3a501ca098c40583f084c70fcc072801684a313d40fe84e4843b091c04b84e4842b25243b7894e83fb083c1088016834f256c00b80a907590576023834e82630e044aa412b89e60382048ca590cdd023e047809109c903861088242804302d401083cd00420f04070812b0d5a08340ae412b8256008417280e103e204c41e586fa826316040b1827d053e1f8c35e412b80420b941e586da81c300841e680e100420f040de812b09aa135c12883ac825706f41e086ae804306f4099802081c31ab43ed86c8816b04cc0de4021804210ec21082bc804308541068021016a038432f86bd0a5e15cc25483c307f61a840d386dc816b06f413a839d01ce1fcc00a82628043038410a821d04a608342e981bd025602dc09880f304aa238c05a80fd01fe)) (q (ReplayFast.packedGroup 6 0xa6c4d6887a8307117423286e082f303544448179030622341bc8ad3030d07660198881000e21c404d8877038a08a450b85451476061c17b8001800220920c3c1c50136173443b4183813621dc0198881038a07620bcc09b10ee071450b8a3b02f222340f3857d10f105e60198881038a11940bc409b81aa222404d81e310f207ac446817f00ca041c20d417f810621cc1f784a31105026e04188730136004c00580110e7e05fc0c0825108e2222a084c379044d035e08380690e36019c1b5888481ab001c438803307762202041c0331102001c4388719030e21ec06a81070456019c019888101060d54338408381ae21fc0c3887b01aa041c38b822b00ce001c4388109038a020c4e789e10306088414c825503d203720c1c18310ee001c4388109030e21ec38b822308ba07142e640d7830e21ec0c18877000e21c411480d6830f061c446810703c2118c115c187111a001c438803304562202111c187111a001c43880331102088c115c3790e31088e0838187111a21ec06a828300cd07962cb888881af035438b801103ca08dc06b86d910f107a61ee808683cb00cc440810706a20d54338806681ab1c5c0c3888d030621dc0038871021200cc44081c50106041c03281ed03ce21fc43c822904b6035411b80dd06c20f7425d4187830621dc0038871021200cc44081c508ca0d8c0c3822310f61c5c0f4822903ca21fa111c18700ca00cc440818310ee001c43881090106041c0ed81df10f221fc12d822907760ecc3d781e91112221c2b8871b13c222142bf80dc830f061c0038871016607a6019888106c6001c4388109038a060c43b81d988ca17320c3c0331102001c438810700d21c6c033888506d61c620c1c01103b2060c38b879310f5060e06581d9030e004411181e303d221e443f8183046d088e0ec8260830f00cc44080070022041c1a8836306c2223444481eb030e019c108809d074a021a0ecc01103b207a411a817e83b3001c06583250022076438d8717110a21ec53881dd0102084454041d990fe222c23b888d03b200cc4408363046e21e406b825514e9035e0198881000e21c40848083038a0ecc44383bb1112299411189cf13c20a0411580d6846f00cc440800710e2042404181c50766221c1dd888914ca088c4e789e10b6a1054115c0f3053608aa0ecc033110222341b1800710e204240e28083002600440838221046e21ec38b817f0952273c032887913c2096c06e83dd0672220c3ad84ba8163026404d847e806700cc00388710162001c4388033060621dc43e822910fe08e4162845d0442071408381e503b221ec155829683b3209411c82c508ba0714009871706320ddc0ec82fa8633222c446801309821c0c44241e583be079443d88790e2e0b2a181c2c508fa222a11cc2c5047222141ac8475111908e6009835104710b6643f862710f10b160098303000e21c41ba888900260ec417f8311110d00ce0038871002600cc1ba88890762221c162831905fd0b1601983751112001c438835102220da4442871b038a29944de845d111611f40bc88768067004c38282fa80030004019427d87a20006000817484731b5417d423783ba004437f41838442060a06ac56314760b12003c013046e223411c8575000e08dc44681eb10ee03540f388790afa08842bb40d5800e08dc446809310e607b443f81e710f2096c0f0887b0e2e035403281c50106004c2b88a3b13c21a8450b4239846e223404b80950e7e1c3a11bc0d5012e02540e2873f046e21ec11c827d11160b64237888085b30d8c4e7871b0a66221213ec2390ae2001c11b887b03ba21dc0ed8879029209f42e7888084fb001c0328013060508e60498873000e08dc43d81df10fe076c43c825b01aa0194041801313c203742518698846f08dc43b887d047215da12ec47b0ad508de009823706b20d8c44288810e06222a11bc717104a03540e2800700ca004c08382371102119419485cc846f0c0c17d845d03b30c141f340d5800e019402e809310e6025c04a81c50026014c086810b111221fc0a0871f03d22234412887b10ee035444085ab00ea0c1436483931109035639f888b08de0c0a003c107000e019c33880d5111a1b9c35e40ef87ba0ce206ac0071116025c04a873f08da12f2003c237000e21e406a888106de0ddc44180d98946223206ac27d110a076443b8237000e21e40a48351012621cc0e2808301aa22341bc83731112220c08683e5058e07342ad822f0aca03bc23084670eb60364195825d076a15ba06ac14906a2024c43981c50b9e11942bc82cb0b7a043406a8889058e0dc4441427d846e001c43c835100be09f443f81d910ee024c43981c506d216c41b58881111a2224232810d059508de13e887f020e1c6c442836906d62204444882500e221ec1578a2d075e221a003c27d10fe001c43e823708e5001e1a881d910ee024c43981c5039a299450b8565137a285416c888d068a0dbc1b38881110a119406a80070b9d035606a8824868b024c43981c506a2076443b81cd0aca0b644468a17142a020c0088883033609543ad888906ea0dac440888508ca0d1441242d9810600441bc83731112220c36c875a84fb024c43980950106004413e82d9071615942d0837906e62224441875b04b60d7a2d0c2d9012e025439f85a10e1f11b444546a181ba) (ReplayFast.packedGroup 6 0x1db213fc2a3020904764bd83ad07420e7c151811c84fb101c212417384fe0a840b9411d823a0bc2136c7e50425095e13d8256820f137c27181068293139c53740f9819603e2010c1490041098625687d084af12b402381c0847b126c22d42398a7a109a11bc07d0f7908d627c86b30e7108be21e82de845712c42624223895625a2109c27b008e12b40e1421189e2143a08ec02f101d024e2e880930c4204743a6420b89c2135c26e84e309122054242414d888a053422d41ff86a60cfc1c4854f0079036e08583c504b6166c4f080da83f7144c27281f9874a0e8c00b41ed823610da0bac05f02e907ae35c82f70d8107a602d80630725079e3378000838f071c50b40f981f210042a44107820e12320f2c27b0ca101c62908ac0809701c402541e38b1e04da0f0c27704a507460ea81d11215077e3dc81b881af084406b41c580220712010c44b004100de4ef803683b3006c2d441d383be0fd2013c101004d01ee03d85ee8323084c0c841cf84ea07e20e4c27706590716005826c8357145414a41a380ee0d920cfc1a10b11063601582d3068e0bc20c5c2a70562148a0c3c1e70bc906161eb8525086d060e1ff868082ff06f40bcc4ad0eb905d602d841882bf05f40af4173841608c20b8c3d7075905761eb80b70116025c1d64149895a17aa0a3c58f072210da01ac0350d362242063c0b3018d050e22a849682830f5c4c44127863e0e3a088c2050bfd042623b8184806b00d434d88d1034a2362083c2c105f5036602e85b88097096c0a3402d805a00a4082402780ee009c02540c7814a031c2ae872c81af1f5c30c828901261ca412540d58026003c0564007800e227444b819f1135030628e8521058502f647088bd017e216a04dc32f0136229c06288388137030c0608830810713cc3b2824480eb12c42614067824e1062019c4ad02b9001e003891f03462402003c1a5034223fa000c00710f6000433880010982172c4464019829a1892003c07d000300040038885003200cc438810f022221fc44481410d59000605e800111020064033887703921c5c1688a170002220403a82fb000e2214000888100320ddc3564075904a006403388770002220418283110135001e04180d511062234000888106d2041c06b800700ea189c0bc4007800222041b480bd0032019c43b81c90e2e041c06c82cb000e0b6206cc0011102035c22e8300800f02f400c806710ee072438b8007020e05fc2e6407590fe044c03a40d780021b5444040d58002220436a83e0817b209401986b106a2000444080bd11120d5c56d8884817b00043d2888080eb0fdc4444001800e041c05b8001110a01d4041888c80eb209400c806710ee21c4000888503921c5c2d5830506160eec4438889085225d2000c2f30032019c43b8825020e01d4000888d017a1e9c43c40bd80ce21dc412801903920d5438b83090a6e117403a888d05e6000405e887f03da035406b85c110e1035e08881e481ab019c43b814906aa00640e48717000e041c50b8a3b02ea02cc39240bd80ce21dc0a483550032072438b8007020e1a5c50b8a3b02fe05d2033c01900ce07ac44686a9061a019c0f1887903d60362033c067017a2202033c067110a041c0b840bd80ce221408380bd0316222205ec007020e0eec08440679116006403384770d59019e05e8881003207bc08386bd03020354033401990f6222c00c80d710ee077405ec47d0179035e0b988850e3621ec00c8143020e21f40c1848101ae0d441ba837710ea222444681450ec6075c4de8187045d060e43e8173110a1c6c43d80190286041c43c81cf0ef628ec4de818300ce0d441ba8a651112061e39b875710e1060e38d81e103be223443f86bb0d7d035e06b887a82e721ec083888b00320da42408879062e020c44684a30d3d0066357888b003205cc0c1888306361e320c1c019010622340ff81db02f3128c43c4019910222141aa871b02e6001c08385fb10ee1abc0bc887903fe00640ef888d10fe1aec3638a3b0f5e05fe11082290d6d05e6083848082e701944b9887c82ab0c2435341438d5e0064446814310ee1194440845d0e0a26820a1c45d1116077439087290efa050c442808103f609dc0e084ab092e125418f899882871174445872910f212d44468143110220940e982fd1111050e0ee80bc82131b1436e40d783b606aa000c88110ee072438d8351000e041c260888d06f2222435286c314ca15b44de85410dba088400040d5911a0dcc441837911121a9416381430e360d44003810702e605340aa887510f2071c0cf80d5142e063450a82f9094a1b741dc83b5077611ac43882570479035634e811102261b8a05ec88b0e221c2a04dc1c9000e041c2a28a3b04fa1ac411080bc8107222c04d8083110d026e03f836d0e01020e4128007020e0f0405b86b080671534003c0331102020c439800706c20d6c1aa8889110622141f7896c800f035444480331102001c43881070766221c04d871b0e2e035c442887b00ca10a40f081db082622340bf8878813700cc440800710e20ecc443809b10ee03544448179021e21fc2168109104a22340c185d7110a01d443d871d055e1d820c1c065044d05e604d887702f208840ec887f0066220406a88890306026c43b808310e6071400882cb045e21e40a282670b660a3c43a86d7033a))) (q (q (ReplayFast.packedGroup 6 0x184c53782df045e193a028c2e709fe184429c805100b31c2411786f080a3139c27f860b0c260c3a027c39d04e60bbc17184a10412099c300404381d20b0201bc06502b1001e1738006802f0bcc4bd82d302ed001e1e6804304f2001c05084f700a200dc1b882ef05c6013c0d680170022016200bc1c9002e174c060849a809f12ac0fa81c10126126c15e403789ee010c028800701420e3c1db8037066a013c03c8726809f28cc0de804f01e20044005801300b30f6c0d3404f837a0a7c13c810500b202ac0548443009d00de1db812905c600da027c107009d01460998043800e0284021805103ee0d94049c4ab04ee070422084f505de0b8c07681fd14ea0ac438680590315014605080430882001c028829f01820aec04482c68087001c05084f7008612ac13b81f703ea126c1b282ef0ba60b5c0e084d30336035c221404389ee010c1c7828f093604d2021c0a10086024c2738007076e0abc03e812d0bf609042e882c10519024e1068271051218643ca832480870aec003403788320ccc2f840078142001c22084f5006e09e404984ab0376070c021837105c629d40fe82b10e1a044c044812282270afc156803b0445024e01b80a1000e04cc0de82ef05c613d422081fd05621c340d58092806f02840038441006e12ac13b81bb03860d9401582e301da29d427a805f0b960bec24640ed8a2a063c155403786de028400380ed0a5201443a081130a3600da089c0a10882024e049810781820b1a076c0070142014407685190126028422080c10a320b1a076c2b70a52148c0aa870d03550306107815e812713d43ca819712c20a8c032810680a313d410682890c321f5c3ca80930439001e00384f702660e3c027c49b096a0b8c1ed82ff12a611e43ba4007814213dc00384ab04ee06ec0c084ab04ee01440e140078142139c08984f703ba126c14680a1073a12842e8804f01da03044dc80070c560d0432a411389ee126c089838f051e04d61ed89a108f1044e15b8243022613dc24d84e709f2184429d860b0be60e74250804f08d200440cc800714de08d432b41138142139c25a84f70936088410682890fae07ec3b281350496134c33d89a105c60bbc146811504aa10741ee80e90bf202b40c8897b06a210342198317042a0d1c3ac81130b4614ac205424389ce038c537405180a2134c11ec49b0ba5077613882890bd20304269823c8303126c16b81dc81db091422d40518c32063c25580d704e20a24106818101da00ac028418b83160ad41214125824a17b2187c64f0c86191c1c082f7061d0dc625582790a2a25a417182ef0082063c0dd818b1009010637a81a70082005a098c6e50dbe04c436d4041815201020e4c4ab088a110c02181c886df192c3db436b861a19ea1b4c3c9052908d62018235033e190211ac75104690a3627c860d0bba0a541b4877305190da6201838d046a12c4324432f865e1bda1b1c92712520c2442a428f851e1eda1acc683071a1a22076c0ed0ecd07760e481dd033509fe35186df04561c220fdc7291001055629485c480530d8c13f802906b1014622181fa809f0144027800b02a908a6114886286c700b44034361887610f4347435f83e2195214bc27f052e2042046c43b08bd018e2ea83331016018c04683f2810f021c21b415580b603aa00fc01f02a90c9e0f388aa864b0c941354087810e0d6a14bc02b06b109a637783270de5047e134829704d2047c4c14035806a02fc30a435b83da04da1acc27f009a016c078434790c62504184893e841308240dd43458c0a0fca18bc94b062e21ba19ec77512790ce61c2832f870219fa114c83d04522132192c76504810c2e185832486370c6c425432d817e237a194c2610939084629382108187245c06188d6864b24bc3c0885c863724441848914863301740308138806f00dc161431786122542185c30b10b60c1c42b430b86161dfa186c86112760c24499430392fe1f22180c5130e6508c637c86ab04621c22146c28d0c890bf60f6859e858b0b1420183fb0c710b1636883fd0c6d0b061ce84a085670e6427640a1879a02843364237842608dc12b40a189d213e415982eb05ce1844298867b0d0604c405042b38d2213a4301426f870a01d20cfc4a7067a01d2050c60b0b1a18243ec80a10e59037e05c80bb012a037a035c06b033d071600981c48297146c28c81c302960702041c24d010508ce4e0857283af075c2d541af821e06ba117c4eb045d02860128203014108c61c0895882ef0b041998063011a0b12050c0a102ed073e201864c82ef16540598231046605140ea81770ae2107c21f839b08bd038e071862d07f618ba071c40307fa19f2020c27b01c6073c082826f008210d415987610e850be60ab848685e70b044bd42df8c86100c37842d985c6069a0c0c72903010b2e220876905a2121a163c2e3058d077602e8364830306040ee81ba858f110417782aa851b0ff420186fc848b13842698247048a053414642c58bda0dc4160c39d0ba90ac6289839d09c90aae4ad8250854f00bc1d642998eca092a14ac299052a18f2140c3830dd9047608e804705010a8e0ad819881db03b412542a1878e031a14cc3fd08061ba214ac3fb0c75027604e82ed002d0a3e147840308021baa147c63f07fe18ea141c05f00c604da140c97b075a0e8413f4205840a) (ReplayFast.packedGroup 6 0x1e3c33b4045838a0e52000c03904e6147c290851b12d209dc14180d9017e04ec20e819d00e22af402283d505d21e841ad806900fa06e453a819b00222a8405680010047094c04d400185ce0c1420484b90b26038c04b804d014a00043a5802300a2232c46188b503ae20d2026c2db059a2102022c2770a3e148428d8969007209cc14180d9017e04ec55e807101ae29fc022804d03c1012636781c90de50116290851f0a3625a413b807104e601340f28049008901361eb808680930c2c1eb83ab00920792022c2690d9e033c37940398a3e148428d896904ee0364141813b04e601dc56380d10232046c06181e103460b94170804505f601ec21b83a7018a0c841288039009a0c3419e40c5814219ec1458362818709dc28f85210a3625a409d807b030902fe3df843100fa077a007c00f019902be22b803e812f18c43958632811f0674257402f805e035405687eb08a6023a04ac683012a0fec34440958bfa1a0c201863501fa0b02049c1090299022e1ff84ce80ff02fc476407380e6058c0f881a900fe087c07b87e880ff163430d4073859216b43c5406b901a024a02bc8bd0a12231a02ac279016a0702029c48f03cd013614184be809305dc0be80f50f0500e617582e50931009e535881301bd007e13d80470312095a00ec5470655001642581d1003a245400f8005003a2454219802703d204e2013c01d122a10cc00287bb00ae06041c9838f00ca0d9c1b6891b0e7a065c1758328803f0c7c48d401d803a00e4026884b0092001400e807f009a04dc035805300aa14a414d87bb0072009c488819d0e9206d40d9890d03e6007a026c027009a2442035c07f003a00e4096884b00d601264f380491166002c05f80b711ad01ae3dd80050072007403f812d109601cc294829b004e24441aa81b50e9223f40d881b300d501fe0138911000a007409c804d822e235c08d83bb12310076013891106aa00e41be8005020203fc45988f310960c6c05f801d11ae045c026813f00fe045c08689191542025c098841080ff0a6c42580730f7601fc15482b9121e24340e580ae80ff00ac0028585069a23f4393861f036201ae48684fd1215013601c81011166212c062891700e603fc4798103004e24441aa80050f7610b421a89190a4604340158585069a187c026801f121a06c42a281c71215009e4258039000a1eec01388b3017e031446b8917022e07dc18880bb024a2684237891a804f009c08089e7069a1d2408b83ab018500e601c88d70342212a01cc039113201bc0028117153a02ec05b876511660884008809511e603d442580c500d6245c03f83db085a2464086808b047e243c06d81db0905022e07082af03a604dc13a810480ff045c05d812b02ba1722035ca9d1166031448b8057863a246a01cc84b03a20df43dd818711ae045c01c83050636246c16881f705fe02ec092846e807301fc07988991096006c486803911fa015c54686a6807301fc07988991096006c486806f006207642a18a2300d600e4485819d152101fe425891b011607ec03f88d683f70c7400287bb022e04e40ae80bb1532127424d8011058d022e425891701860314459808b0b01074648b80c3018a2a7445940db9216074412d825901b507de04a8a98834301fc0614187909601fe05f81f6800b212c002891700b6030c06281fa800b001402f8226800b001403f89150706016c02e805f00fe2454563889900fa24340ff819d034a068447e890b030e083a0ffc05b00ba017c5638899109607fc3d6854b0a8a0762002c91900ee2264002820912250016425801b00fe24541ab81ff000a017c19d87aa841f130448e401f9096007c47e42099096006c03f891506ae07fc19f800483ff01fc48a805f060a07fc48b830714fe24420ffc1ff00be127a0ffc07f063507ee12488b283ef0eac459414d829a20220c4c1050312097a0fac21303de0e5a0f3c4f10a1501c61418070826b0d0c198838f0b320a143a785fc806b00d409a832683bb00342df401587ba1042007c0890a2a07740078013002a1f4a0eec9b50075073e28b855714dd0726052834e838b093c2798252838325ec1d683a1052d065e0de81968377216442f83e5107d06b6018816c835705840cfc2eb000d0666216846907e5064645c8851017e236a0c5c0b30ccd06063b087c882fb20fc47c830911e905de44f882d06122282092c4d5024902760c7809c82bf2b1c0e1415985de256a0aac3bd058504d600081e7034a22da041c20d0512020c3eb412b8256200a098c7650689049626f84e30245044e3b2812502250476137852d045d044e1ce8344820f05f414940ed89a2148a074c0150f85035e06b800701821c1a06bc0c1000e073c00380c10c9a02943bb40c189ce1b4a055c3ad054e159a04ec449018101e6170809c809f09ec08e400789ee0284003804f05de0b8c0fe84f50882094c0448078815309ec1804079824605f4163405985c60bbc0fe81c508860ac2027c2e709ce13ec30586110c1a17cc29c853b009e0f342ee80a900b1013e27b804f00f20bbc0e28443047902a60cf838d0e25024e106829904d501e600384e709f6184429d83cd0a62182c2f98a6f026209fc0cf823080a301bc0ff404f85ce014400384e709f6184429d83c100f229bc1b4801704fe12ac027407989ce13ec30885390c16)) (q (ReplayFast.packedGroup 6 0x1d940ba806f81421c8c072406780be0174023406580be016c02e80b7009e011c075404f80be29fc1d3804f016a0244033823b09c2112403c87aa809f017c53f805b0b8600de07282d301dd00ce05780890a2a124401983e1006e29fa019c50900061364247849109e20d74066837b026a00ec1488a550919004600082e105da098425684f10a461f3c2828033075a00440d3813a802300440ad81530f32095c3a94033895a148c282850704c21f3c0198237027500ce170806f09220ea400c804f00ba01941c980ef006604ea027c14f091e12441d084e309e2041c08f804f0275039e1a582fc8087010c072c1bb018e24c447a83e51255038e00c85a680e30eac03840db87fe0f7a023c1290c2d010e06d89348083010417581ad02f2149c256804704f6063c02185b70b8d0386063890281bf228449181a51209036e49c83e511f1035e05f809101320482049c4f10ed21f14220820b0126146428e87f709c9035600c83ac81a30bd433d40cf870e19ea066c3070cf5031e184867a818b0e1433d40c385ee19ea060c3dd066d02a61ee80f081430fcc344409187e21a2200ec3530039023620080fa80470b44011406b87f209f2025c153035900b60728688800f001c34a4019873a1a22003c02d000e107400c81bd0c6a17dc046402d805a02843fe86110a760064062804b0cf6001c1378692805b001c17283cd09fe182c34183ff0965006606287fd0c1616340638674800f03141758019000e035c0b087fd0c161634052821e803318d4003c0c10d221a3409982eb0ffa18341ac80190d1a0bac003816502ce07e405482e304c610ac16c4019814200641758007005a001c0b087fd0c16163403580c3012100b63fe860d005a039c1ac402d84ea00b40a840c783562962062c0c10d21030e3fe86110a7608ac3304041895a17ac12b818f05c2010205fc3e30d1102d62f686888167046438f815e815f0034056c5090111027615287f880830bb4020404b841a1454025405594b2297c0b08054806300c42c3409b879e19ea00fc01f03e901661c0867a80970164025401f813e007a04bc0e70d11023630587fc810f0ce433d407f837200a2038c8c900fe21a2035ca590ce501160228140805300d4329862b0542196200cc0290a2a110427a820d09ca006402c8158803300a427a806b0882067c28a84f5041a13941d084f704a60064038406b80d61f7202cc165013900a622084f50ffa182c2c6819f02c200a410c820105620bac3fe860b0b1a058452c8086805300a40cf8165015e0b1a014c2eb079a1ff4305858d033e058452c84f500b200a43e384c906be1f32014c7fd0c1616340cf816114b2183404687a302d200a2046c2790d960e343664087858a073a035c20d051209c4035406786f2019a038c4f5088201c2040c6b50cc101c61068515024501be176895a806f00dc01d406990ca1424433401f803e14fc1364063909a219c232886e80ab027c00f4051855a04ea025c1590c4500f61eb800c803b01bc19f801d0079010e0df81c280470c4c2d2400d80a20f2c33d82e51332149c02883cb0cf6102402582e7001a008c10180430c6a029439685910b1614bc02a868f0d0e0e64046405580a20f2c33d82e70a4e10243a2868506c20aca021c04312f501464cc8051018e19b2021c00d01aa16041ce804300c5014631a800d801a0f1c099868c801b149c4cc8051001a014c173867b0006259c1118055013e01a4059866b023a04cc333406988aa23bc53588cc809713ac277866a801b0034028852713320a6c15682bb053a04bc099807100d20674079878511ce23740e5804b11aa20ec040865d112902060db87888097072c3c280f30b06225408080ff0f1206c441d88cf00960642038c29d01e605ac03488d511ce23740e585830e4e2252034c0b3031614d4332405184f2003429389990536009c02880030cbe183c15682bb016a01a405986690cc60814329406982d603cc46a88e711ba072c2c1834d1129014613c852700060c52026c45902d5005e1c28280801b005c2938511001a124c01186910872080c02680b302661a341e383bf11c6044c344404d8c6a1a443978731089901261a4838e801b00e4011800d133222fc53580b311c500e61e5867a80472664336401784221a4a006c5270a1e027c3c340018a3e148428d896904ee0a0c09d8273000200342168017073a00c40cc85f100220dfc0b6401784ee147c290851b12d204ec00683d700020f542198561050609cc038801705f607840118457061a0a540a4804903c9008e13b813b050610cc2b0807103c20bec24e830d052a052437d401780020b8c074400d8002147c290851b12d209dc09d800d002e0eb426a84e30742021c13b813b0a3e146c21781e3022e046400c824b049e026a00bc0010a3e148428d896904ee04ec011842f03c6005c2bd82eb0aa1005e28f85210a3625a400b40238a3e146c290896904ee0a0c006813b086e07b420d401785ce15ea006c0010a3e148428d896904e6005c4bd82eb0af5000628f85210a3625a413b80d9050604ec13980bf000217b4207871d085a2b1c0dc897b03ba066a000c0390a3e148428d896904ee036409d8001086610bc0f18117023209cc28f85210a3625a413b800d14ea2a240dc400d810206e40cd800d002202b41d6802309aa) (q (ReplayFast.packedGroup 6 0x1c001868d05ca010404d80c50c3a18d2001c0030d22003c3f0400385ce001c00186830a4a0024029869300b213ac061800c801f001c0018094801b12c421e801c80130f5c0034003800e0f5c00385250006014c34982e5096a12c434989a100720032001c69100030b9400480030c6a0004002867900e61982001c00700120f5c01c80030a4a008432f867508420442004c007000a19e4346800f001219b40b986750082031400b400f800a19e4007863480131a3406280050cf201ac0698019000a001c279844b001214941eb804502e2027c228866100221d1a004c68d0136002431a844b0096001426381ef0426020200bc081098d003e3468039018a002620080a5084e08e434586070bc2178c2ef81cb021615a42c6855f011a1cbc051821f0436081c52f80c900da006c14384cb099a16742cd8aad0012278451181cd01a20b3c06e83230785003606189468017027c07c4005800e008c00683d9000a1424281824d074e005c01e805112fe0c64005800f0ebe122a011c007001a0f640028509007a009c011803f00921f42011c007004e09dc00683d9134200142848503049a0eac1d38017007a0f04293803f12ba1ccc14280b9004601440124027804e28cc003800d074e001428180270a120934030803f005a005c02d8a1d075600f4015829d0051009e0138007000a005c01e813d000e179c0268515002e00f418c8007000a093400680bb0a060eac1d38017007a25fc56380290057056c0ca4027800e0014126800d0176142428183ab074e005c01e80270e8200fc015802d00520c640c9402d82d2054c0b7402b800e001400b803d0279009e0038005001a14240138349007e0adc3074027800e005c01e8139000e0014126800d0a060e9c1ec8509134200fc1d580bb05d600f41e089a3004a001c002824d001a0f6428480bb00750016003800d004e005c015874105d601ec1ec802d000a125a015c02b000d009e0038027005709dc0068089005e183a002c007000a1cea013c007001a00ac00b80268057001c00683a707b202240168501000a125c22982e305de13940fe8007001a0f640168005092e115c17583ab007a00c4015867f0cb2016406f4031800e00341ec8089005a00140a182b8805b001c00683d90e7626841b5402b818a0a7405e402787b200f41814017800e09e400680170c1e02b40038279002e00fc3074017800e00341d583a704f20f6401e85270a3200ac28680310a06005c01384ab08820c541658093102206f427281570162085a013c007002e00dc00683d904f200c4281802b0a1a009c28c83ab074e00f4293804b006605fc32f834d05da0a8c0828043005a00d432d865907f21f82021c2e1089e111c17c4033800e00341ec803d009200ac2868027010e01c200bc007001a0f6401e8049000e00cc00b800d0056143401383d9007700f40114037857600c2011c9a1004601c4062818a80670ab40184017800e00340188503074e1464015850d07da0f644d08279004e0eac01e83c10a4e005c012c3ed006600dc0ad884d106e20f4114886910c606b404281eb06aa043c0ea8849019e00940a280d113a1005e4d080270a320c5425a8063045221a400b86c0806f00cc426883d045221a4431885303d60d5408781d5019e29944de80c302f500ce03480068063001c006802f87b200ac39d89a1007a01241b5402b800e001400683d90285008e47480c711d900060008007007a149401184ab05d61ccc17180ed01a603041ca803b08ae036414180b28047001c1eb803d0a4a008c01584db02e202ac0ee80e70bb6052a015c007072a149401e83d712ba00bc06a8283044a051c0f682dc8047001c29283d709aa13444ae80aa80270314009401d87a601d200ac383030601ac0714013813618a2002c03d09220014019800d0a4e049c181834912cd002e4bf8a7e800b002c248800d0a1200f41d583a7000a04e44bf822d022a045c53f80a1006e02f2002c00d074e0eac248848f0066142401e85270536117413c89670252004c0828765002a008c23e83e108de02fc0028099015209540bf8265003a23840d78928803b1dac203832e802b003413c83ab0922123c01e850900660e9c2938967002604143b2801504c205ac05e801d01c2211a00ec0c50be90056006827907561244247803d0a1200cc1d3852712ce004c0828765017a1d942478491005620c441c8857105a029c1dd80d110be005420b8859011e0072015c0c7065a22ea009c34d031a00ac07f809105e200541688042801700341d5800d09e212440198527007a1424247800b074e011c1388277006209e41e08013009e019402b404f80ee00cc0068527007a1424023852105720e9c13884f100ba09dc0c9848f006209e402f849114fe016c03c804f04ba16bc113806e809f0904014401380be29fc00683a700b6004c16982d501d6089c02180d6808f017c02d805d008e0552005c00b001a1424041829d007a13c4248848f00660e9c05e804f04ca099c2728449035a01f4097807700fd002e02d8491091e00cc00685090782002c02b8067016e02f2033c2850bb209840338065920a029425b400b892213c4019803d001a142424783a700b601940058013050a1764130823300ce01e40278099077a1d5412e8247005101e602f849114fe00341d38509007a) (ReplayFast.packedGroup 3 0x286790006001c0048635000206f404f867501020e5a000c0030d1a002c06a83c10a6a1a0c00082eb0d21002e00280030d1a101c1fc80070cf20f1c04084228013001400386610cf2000c3468401014a0272003c0030d1a001c31a84010016004c1728682800f001400380090cea19e4001868d001a034c00c83c702e614d4336868309e6007c175804a801b002433a80030d1a0fe420385bb0732145c1f489950ab20154341400980061a3400486830116154c0058635001a1cd405a840501b5003606583eb012d002e045855507060ffc1ef806b002a101400580b48013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19434 : (runProg 6 (evenMask 217) (s19434,get4 s19434 0) p19434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h98 h106 h107 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90) u127 127)
  have u43 := (R (R (R (R (R Z5164 u20 20) u63 63) u84 84) u107 107) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s19434 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6592,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1235,(R u62 Z2364 62),Z3833⟩,⟨⟨(R u71 Z370 71),Z6894,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1574,Z2658,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u80 Z689 80),(R Z7520 u52 52),(R u80 Z689 80),(R u80 Z689 80)⟩,(R (R Z1816 u67 67) u107 107),Z3105,(R (R Z5731 u63 63) u127 127)⟩,⟨(R (R Z966 u67 67) u84 84),(R u56 Z2042 56),Z3530,Z6212⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6708,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1341,(R Z2475 u64 64),Z3876⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z6996 u28 28),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u53 Z2732 53),Z5266⟩,⟨⟨(R u71 Z746 71),(R Z7648 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1871,(R u126 Z3208 126),(R Z5964 u68 68)⟩,⟨Z1079,(R u121 (R u106 Z2119 106) 121),Z3611,(R Z6288 u52 52)⟩⟩,⟨⟨⟨Z287,(R Z6773 u68 68),Z287,Z287⟩,Z1388,(R u121 Z2535 121),Z4997⟩,⟨⟨(R u12 Z550 12),(R Z7134 u28 28),(R u12 Z550 12),(R u12 Z550 12)⟩,(R u80 Z1652 80),(R u56 Z2888 56),Z5489⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z7789 u52 52),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,(R (R Z1945 u34 34) u54 54),Z3351,Z6036⟩,⟨Z1127,Z2242,Z3658,Z6428⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1475,Z2629,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z628,(R Z7252 u28 28),Z628,Z628⟩,(R u106 (R u98 Z1743 98) 106),(R u121 Z2962 121),Z5630⟩,⟨Z864,(R u7 Z1995 7),Z3443,Z6128⟩,⟨(R u71 Z1165 71),Z2304,Z3759,(R Z6496 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6636,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u57 (R u26 Z1245 26) 57),(R u43 Z2412 43),Z3858⟩,⟨⟨(R u1 Z398 1),Z6898,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1580,Z2663,(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z7529 u28 28) u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1825,Z3117,(R (R Z5746 u63 63) u127 127)⟩,⟨Z1023,Z2052,Z3547,Z6232⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6719 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1358,Z2485,Z3881⟩,⟨⟨(R u106 Z473 106),Z7047,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u80 Z1635 80),(R u126 Z2815 126),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u80 Z787 80),(R Z7736 u28 28),(R u80 Z787 80),(R u80 Z787 80)⟩,(R u53 Z1885 53),(R u126 Z3306 126),(R Z5984 u68 68)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u106 (R u98 Z2171 98) 106),Z3615,Z6360⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6804 u52 52) u68 68),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1392,(R u121 Z2548 121),Z5031⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z7165 u52 52),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,(R u1 Z1675 1),(R u57 Z2941 57),(R (R Z5508 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z7830 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u98 Z1962 98),Z3373,Z6056⟩,⟨(R u7 Z1135 7),(R u43 Z2250 43),Z3675,(R Z6444 u52 52)⟩⟩,⟨⟨⟨Z334,(R (R Z6876 u52 52) u68 68),Z334,Z334⟩,Z1495,(R Z2634 u52 52),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z644,(R Z7276 u52 52),Z644,Z644⟩,(R u106 (R u98 Z1753 98) 106),(R u57 Z3022 57),Z5655⟩,⟨(R (R Z911 u84 84) u90 90),(R u71 Z2010 71),Z3452,Z6148⟩,⟨(R u71 Z1172 71),(R Z2316 u61 61),Z3776,Z6516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6660,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1277 121),(R (R Z2448 u107 107) u127 127),Z3862⟩,⟨⟨(R u65 Z422 65),Z6905,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1601 u127 127),Z2700,(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z7590 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u98 Z1846 98),(R Z3123 u122 122),(R (R Z5827 u63 63) u127 127)⟩,⟨Z1060,(R Z2079 u120 120),Z3568,Z6252⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z6738 u28 28) u68 68),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R Z1364 u28 28),(R u80 Z2490 80),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u12 Z499 12),Z7091,(R u12 Z499 12),(R u12 Z499 12)⟩,Z1641,(R u56 (R u53 Z2826 53) 56),Z5426⟩,⟨⟨(R u80 Z799 80),(R Z7751 u28 28),(R u80 Z799 80),(R u80 Z799 80)⟩,(R Z1919 u69 69),Z3321,(R Z6004 u68 68)⟩,⟨Z1112,(R u43 Z2196 43),Z3619,Z6380⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6825 u68 68),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1443 u76 76) u90 90),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z612,Z7203,Z612,Z612⟩,(R u98 (R u65 Z1689 65) 98),(R u121 Z2954 121),Z5534⟩,⟨⟨(R u65 Z845 65),(R Z7848 u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1977,Z3382,Z6080⟩,⟨(R u7 Z1143 7),(R u12 Z2261 12),Z3696,Z6460⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6884,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u126 Z1530 126),Z2643,(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R Z651 u69 69),(R Z7310 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u98 Z1761 98),(R u121 Z3046 121),(R (R Z5662 u63 63) u127 127)⟩,⟨(R (R Z916 u84 84) u90 90),(R u71 Z2018 71),Z3500,Z6172⟩,⟨(R u56 Z1197 56),(R Z2342 u110 110),Z3789,(R Z6544 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6680,Z35,Z35⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z2452 u107 107) u127 127),Z3868⟩,⟨⟨(R u65 Z430 65),(R Z6961 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1605 u127 127),(R Z2716 u84 84),Z5220⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z7594 u28 28),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1852,(R u126 Z3197 126),(R (R Z5852 u63 63) u127 127)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u57 (R u43 Z2095 43) 57),Z3596,Z6272⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6754 u28 28) u68 68),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1375,(R u57 Z2509 57),Z4971⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z7114,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,(R u80 Z1646 80),(R (R Z2874 u117 117) u120 120),Z5447⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z7760 u28 28),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,(R (R Z1923 u69 69) u117 117),Z3328,(R Z6020 u68 68)⟩,⟨Z1123,(R u43 Z2206 43),Z3645,Z6408⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z6842 u28 28) u68 68),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1459,(R u98 Z2605 98),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R Z621 u5 5),Z7227,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1698 65),(R u121 Z2958 121),(R (R Z5586 u63 63) u127 127)⟩,⟨(R u65 Z853 65),(R u7 Z1987 7),Z3388,Z6104⟩,⟨(R u7 Z1149 7),(R u106 Z2282 106),Z3754,Z6480⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6889,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1542 126),Z2647,(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z7357 u28 28),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,(R Z1788 u3 3),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5701 u63 63) u127 127)⟩,⟨(R (R Z942 u3 3) u20 20),(R u71 Z2023 71),Z3506,Z6192⟩,⟨(R Z1229 u84 84),(R u62 Z2351 62),Z3827,(R Z6568 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6596 u52 52),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 (R u26 Z1239 26) 57),(R u62 Z2368 62),Z3835⟩,⟨⟨Z387,Z6895,Z387,Z387⟩,(R Z1577 u63 63),Z2659,(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u80 Z692 80),(R Z7524 u28 28),(R u80 Z692 80),(R u80 Z692 80)⟩,(R (R Z1817 u67 67) u107 107),Z3107,Z5736⟩,⟨(R (R Z967 u67 67) u84 84),(R u56 Z2044 56),Z3531,Z6216⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6712 u52 52),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1352,(R (R Z2477 u16 16) u64 64),Z3877⟩,⟨⟨(R u26 Z446 26),(R Z6997 u28 28),(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),(R u53 Z2735 53),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z7692 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1873,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5968 u68 68)⟩,⟨Z1082,(R u121 Z2126 121),Z3612,Z6292⟩⟩,⟨⟨⟨Z290,(R Z6794 u68 68),Z290,Z290⟩,Z1389,(R u121 Z2541 121),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u12 Z555 12),Z7153,(R u12 Z555 12),(R u12 Z555 12)⟩,Z1654,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z5493 u63 63) u127 127)⟩,⟨⟨Z811,(R Z7825 u52 52),Z811,Z811⟩,(R u98 Z1951 98),Z3352,Z6040⟩,⟨Z1128,(R u43 Z2247 43),Z3661,Z6432⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z6854 u52 52) u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1484,Z2631,(R (R Z5088 u20 20) u84 84)⟩,⟨⟨Z631,(R Z7253 u28 28),Z631,Z631⟩,(R u106 (R u98 Z1746 98) 106),(R u121 Z2963 121),(R (R Z5631 u63 63) u127 127)⟩,⟨(R u26 Z882 26),(R u7 Z1996 7),Z3445,(R Z6132 u28 28)⟩,⟨(R u71 Z1167 71),Z2308,Z3760,Z6500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6644,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1248 57),(R Z2425 u63 63),Z3859⟩,⟨⟨(R u65 Z415 65),(R Z6899 u52 52),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1590,Z2664,(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z7568 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1827,(R Z3118 u122 122),(R (R Z5752 u63 63) u127 127)⟩,⟨(R u53 Z1032 53),Z2057,Z3563,Z6240⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z6720 u68 68),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1359,Z2486,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u106 Z484 106),Z7083,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1637,(R u126 Z2816 126),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u80 Z788 80),(R Z7748 u28 28),(R u80 Z788 80),(R u80 Z788 80)⟩,(R Z1893 u5 5),Z3317,(R Z5988 u68 68)⟩,⟨Z1103,(R u106 (R u98 Z2177 98) 106),Z3616,(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6808 u28 28) u68 68),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1393,Z2560,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z599,Z7166,Z599,Z599⟩,(R u1 Z1677 1),(R u57 Z2946 57),Z5510⟩,⟨⟨(R u1 Z827 1),(R Z7832 u52 52),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u98 Z1963 98),Z3375,Z6060⟩,⟨(R u7 Z1137 7),(R u43 (R u12 Z2251 12) 43),Z3689,Z6448⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6879 u52 52) u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1496,(R Z2635 u52 52),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R Z646 u69 69),Z7279,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u106 (R u98 Z1755 98) 106),(R u57 (R u43 Z3032 43) 57),Z5656⟩,⟨(R (R Z912 u84 84) u90 90),(R u71 Z2012 71),Z3454,Z6152⟩,⟨(R u71 Z1174 71),(R Z2318 u61 61),Z3778,Z6524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6664,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1279 121),(R Z2449 u107 107),Z3863⟩,⟨⟨(R u65 Z424 65),Z6906,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1602 u127 127),Z2706,(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z7591 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u98 Z1847 98),(R u126 (R u121 Z3156 121) 126),(R (R Z5831 u63 63) u127 127)⟩,⟨(R Z1070 u69 69),(R Z2081 u120 120),Z3570,(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z6742 u68 68),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z1365 u28 28),(R u80 Z2498 80),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z7097 u28 28),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,(R u80 Z1642 80),(R u56 (R u53 Z2828 53) 56),(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u80 Z800 80),(R (R Z7752 u28 28) u52 52),(R u80 Z800 80),(R u80 Z800 80)⟩,(R (R Z1920 u69 69) u117 117),Z3322,(R Z6008 u68 68)⟩,⟨Z1118,(R u43 Z2198 43),Z3620,Z6392⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z6827 u52 52) u68 68),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u98 Z2589 98),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z615,Z7204,Z615,Z615⟩,(R u98 (R u65 Z1692 65) 98),(R u121 Z2955 121),(R (R Z5541 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z7851 u52 52),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1981 7),Z3384,Z6084⟩,⟨(R u7 Z1145 7),(R u12 Z2262 12),Z3718,Z6468⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6885,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 Z1535 126),Z2644,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨Z652,(R Z7322 u28 28),Z652,Z652⟩,Z1765,(R u121 Z3048 121),Z5685⟩,⟨Z917,(R u71 Z2019 71),Z3501,Z6180⟩,⟨(R Z1203 u20 20),(R Z2344 u110 110),Z3803,(R Z6548 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6684 u52 52),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z2453 u107 107) u127 127),Z3873⟩,⟨⟨(R u65 Z431 65),(R Z6980 u52 52),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1606,(R (R Z2717 u84 84) u120 120),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z7595 u28 28) u52 52),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u98 Z1856 98),(R u126 Z3199 126),(R (R Z5862 u63 63) u127 127)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u57 (R u43 Z2097 43) 57),Z3608,Z6276⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6760 u68 68),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1378,(R u57 (R u53 Z2512 53) 57),Z4991⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z7130 u28 28),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,(R u80 Z1649 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5453 u63 63) u127 127)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z7761 u28 28) u52 52),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,Z1924,Z3335,(R (R Z6024 u52 52) u68 68)⟩,⟨Z1124,(R u43 Z2207 43),Z3649,(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z6843 u28 28) u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1461,(R Z2608 u122 122),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R Z623 u5 5),Z7234,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u65 Z1700 65),(R u121 Z2959 121),(R (R Z5597 u63 63) u127 127)⟩,⟨(R u65 Z854 65),(R u7 Z1990 7),Z3390,Z6108⟩,⟨(R u71 Z1158 71),(R (R Z2293 u76 76) u107 107),Z3756,Z6484⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6890,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 Z1546 126),Z2648,(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z7358 u28 28),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,(R (R Z1813 u67 67) u107 107),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5707 u63 63) u127 127)⟩,⟨(R Z943 u3 3),Z2024,Z3519,(R Z6196 u28 28)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u62 Z2356 62),Z3829,Z6576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6600,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2401,Z3839⟩,⟨⟨(R u1 Z389 1),Z6896,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1578 u63 63),Z2660,(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R Z703 u110 110),(R Z7526 u28 28),(R Z703 u110 110),(R Z703 u110 110)⟩,Z1818,Z3114,(R (R Z5737 u63 63) u127 127)⟩,⟨(R (R Z968 u67 67) u84 84),(R u56 Z2047 56),Z3545,Z6220⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6713 u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1353,(R (R Z2478 u16 16) u64 64),Z3878⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z7039,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u53 Z2738 53),Z5285⟩,⟨⟨(R u71 Z749 71),(R Z7693 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1876,(R u126 Z3302 126),(R Z5976 u68 68)⟩,⟨Z1088,(R u121 Z2128 121),Z3613,Z6352⟩⟩,⟨⟨⟨Z292,(R Z6795 u68 68),Z292,Z292⟩,Z1390,(R u121 Z2542 121),Z5007⟩,⟨⟨(R u12 Z561 12),Z7159,(R u12 Z561 12),(R u12 Z561 12)⟩,Z1659,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z7828 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1954,Z3353,Z6048⟩,⟨Z1129,(R u43 Z2248 43),Z3663,Z6436⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6865 u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1485,Z2632,(R (R Z5091 u20 20) u84 84)⟩,⟨⟨Z632,(R Z7254 u28 28),Z632,Z632⟩,(R u106 (R u98 Z1749 98) 106),(R (R u121 Z2964 121) u122 122),(R (R Z5646 u63 63) u127 127)⟩,⟨Z897,(R u7 Z1997 7),Z3446,Z6136⟩,⟨(R u71 Z1169 71),Z2310,Z3762,Z6508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6652,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1274 121),Z2429,Z3860⟩,⟨⟨(R u65 Z418 65),Z6900,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1591,Z2665,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z7578 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1836,(R Z3119 u122 122),Z5821⟩,⟨(R Z1044 u5 5),Z2069,Z3564,Z6244⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6721 u28 28) u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1360,(R u80 Z2487 80),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7084,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u80 Z1638 80),(R u126 Z2818 126),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u80 Z794 80),(R Z7749 u28 28),(R u80 Z794 80),(R u80 Z794 80)⟩,Z1899,Z3318,(R (R Z5992 u28 28) u68 68)⟩,⟨Z1105,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3617,Z6368⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z6816 u52 52) u68 68),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1427,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z606,(R Z7168 u52 52),Z606,Z606⟩,(R u1 Z1678 1),(R u57 Z2947 57),Z5513⟩,⟨⟨(R u65 Z840 65),(R Z7844 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u98 Z1969 98),Z3378,Z6068⟩,⟨(R u7 Z1139 7),(R u43 (R u12 Z2252 12) 43),Z3690,Z6452⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6881 u52 52) u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1497,Z2640,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R Z647 u69 69),(R Z7285 u52 52),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u106 (R u98 Z1756 98) 106),(R u57 Z3033 57),Z5658⟩,⟨(R (R Z914 u84 84) u90 90),(R u71 Z2013 71),Z3456,Z6160⟩,⟨(R u71 Z1175 71),(R Z2320 u61 61),Z3780,Z6532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6668 u52 52),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1280 121),(R (R Z2450 u107 107) u127 127),Z3864⟩,⟨⟨(R u65 Z427 65),Z6913,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1603 u127 127),(R (R Z2714 u84 84) u120 120),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z7592 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1849,(R u126 (R u121 Z3157 121) 126),(R (R Z5837 u63 63) u127 127)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2082 u120 120),Z3572,Z6260⟩⟩,⟨⟨⟨Z247,(R Z6743 u68 68),Z247,Z247⟩,Z1372,(R u80 Z2499 80),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z7102,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1643,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5442 u63 63) u127 127)⟩,⟨⟨(R u80 Z804 80),(R Z7754 u28 28),(R u80 Z804 80),(R u80 Z804 80)⟩,(R (R Z1921 u69 69) u117 117),Z3325,(R Z6012 u68 68)⟩,⟨Z1119,(R u43 Z2200 43),Z3621,Z6400⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z6839 u28 28) u68 68),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1447,(R u98 Z2598 98),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z618,Z7211,Z618,Z618⟩,(R u98 (R u65 Z1694 65) 98),(R u121 Z2956 121),(R (R Z5565 u63 63) u127 127)⟩,⟨(R u65 Z849 65),(R u7 Z1984 7),Z3385,Z6092⟩,⟨(R u7 Z1146 7),(R u106 Z2279 106),Z3733,Z6472⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6887,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 Z1536 126),Z2645,(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z657,(R Z7355 u28 28),Z657,Z657⟩,(R u43 Z1767 43),(R u121 Z3059 121),(R (R Z5686 u63 63) u127 127)⟩,⟨(R (R Z938 u3 3) u20 20),(R u71 Z2021 71),Z3503,Z6184⟩,⟨Z1210,(R Z2345 u110 110),Z3823,(R Z6552 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6688,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2454,Z3874⟩,⟨⟨Z436,(R Z6990 u52 52),Z436,Z436⟩,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z2718 u84 84) u120 120),Z5250⟩,⟨⟨(R u71 Z742 71),(R Z7596 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u98 Z1858 98),(R u126 Z3201 126),(R Z5956 u68 68)⟩,⟨Z1076,(R u121 (R u106 Z2115 106) 121),Z3609,Z6280⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6762 u52 52) u68 68),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1384,(R u57 (R u53 Z2518 53) 57),Z4994⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z7132 u28 28),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1650,(R (R Z2876 u120 120) u127 127),(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R u80 Z808 80),(R (R Z7768 u28 28) u52 52),(R u80 Z808 80),(R u80 Z808 80)⟩,Z1926,Z3337,(R Z6028 u68 68)⟩,⟨Z1125,(R u43 Z2208 43),Z3651,Z6416⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z6844 u28 28) u68 68),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1464,Z2613,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R Z625 u5 5),Z7244,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u65 Z1701 65),(R u121 Z2960 121),Z5606⟩,⟨(R u65 Z856 65),(R u7 Z1992 7),Z3433,Z6120⟩,⟨(R u71 Z1161 71),Z2295,Z3757,(R Z6488 u52 52)⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),(R Z6891 u28 28),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1553,Z2649,(R (R Z5140 u20 20) u84 84)⟩,⟨⟨(R u80 Z679 80),(R Z7491 u28 28),(R u80 Z679 80),(R u80 Z679 80)⟩,(R Z1814 u67 67),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5727⟩,⟨Z958,Z2030,Z3521,Z6200⟩,⟨(R Z1232 u120 120),(R u62 Z2358 62),Z3830,Z6580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6632,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u57 (R u26 Z1244 26) 57),(R u43 Z2402 43),Z3854⟩,⟨⟨(R u1 Z392 1),Z6897,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1579 u63 63),Z2661,(R (R Z5167 u20 20) u84 84)⟩,⟨⟨Z705,(R Z7528 u28 28),Z705,Z705⟩,Z1823,Z3115,(R (R Z5742 u63 63) u127 127)⟩,⟨(R Z969 u67 67),Z2048,Z3546,Z6224⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6717 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1355,(R (R Z2480 u16 16) u64 64),Z3879⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z7043 u28 28),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,Z1634,(R (R (R u53 Z2740 53) u54 54) u61 61),Z5290⟩,⟨⟨(R u71 Z751 71),(R Z7734 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u53 Z1879 53),(R u126 Z3303 126),(R Z5980 u68 68)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u106 (R u98 Z2164 98) 106),Z3614,Z6356⟩⟩,⟨⟨⟨Z293,(R (R Z6796 u28 28) u68 68),Z293,Z293⟩,Z1391,(R u121 Z2547 121),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z7163,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,(R u1 Z1672 1),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),Z7829,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u98 Z1957 98),Z3372,Z6052⟩,⟨(R u7 Z1132 7),(R u43 (R u12 Z2249 12) 43),Z3670,Z6440⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z6867 u52 52) u68 68),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1487,Z2633,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨Z635,Z7261,Z635,Z635⟩,(R u106 (R u98 Z1752 98) 106),(R u57 (R u43 Z3021 43) 57),(R (R Z5652 u63 63) u127 127)⟩,⟨Z909,(R u71 Z2007 71),Z3447,Z6144⟩,⟨(R u71 Z1171 71),Z2313,Z3763,Z6512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6656,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1276 121),Z2431,Z3861⟩,⟨⟨(R u65 Z421 65),Z6903,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1600,Z2694,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z7588 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1839 u34 34) u52 52),(R Z3120 u122 122),(R (R Z5822 u63 63) u127 127)⟩,⟨Z1054,(R Z2077 u120 120),Z3566,Z6248⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z6725 u68 68),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1361,(R u80 Z2489 80),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z493,Z7088,Z493,Z493⟩,(R u80 Z1640 80),(R (R Z2821 u117 117) u120 120),Z5423⟩,⟨⟨(R u80 Z798 80),(R Z7750 u28 28),(R u80 Z798 80),(R u80 Z798 80)⟩,Z1902,Z3319,(R Z5996 u68 68)⟩,⟨Z1108,(R u43 Z2194 43),Z3618,Z6376⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6818 u68 68),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z609,Z7184,Z609,Z609⟩,(R Z1680 u34 34),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5530⟩,⟨⟨(R u65 Z843 65),(R Z7846 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1974 u110 110),Z3380,Z6076⟩,⟨(R u7 Z1141 7),(R u12 Z2260 12),Z3691,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z6883 u52 52) u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1498,Z2642,(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R Z649 u69 69),(R Z7288 u52 52),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u106 (R u98 Z1758 98) 106),(R u57 (R u43 Z3034 43) 57),Z5661⟩,⟨(R Z915 u90 90),(R u71 Z2016 71),Z3498,Z6168⟩,⟨Z1182,Z2336,Z3784,(R Z6536 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6672,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R Z1282 u90 90),(R Z2451 u127 127),Z3866⟩,⟨⟨(R u65 Z428 65),(R Z6957 u52 52),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1604 u127 127),(R (R Z2715 u84 84) u120 120),Z5215⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z7593 u28 28),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1850,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R (R Z5842 u63 63) u127 127)⟩,⟨(R (R Z1073 u69 69) u117 117),Z2083,Z3589,Z6268⟩⟩,⟨⟨⟨Z267,(R (R Z6746 u52 52) u68 68),Z267,Z267⟩,Z1373,(R Z2501 u110 110),Z4968⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7107,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R u80 Z1644 80),(R (R (R Z2873 u117 117) u120 120) u127 127),Z5446⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z7759 u28 28),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,(R (R Z1922 u69 69) u117 117),Z3326,(R Z6016 u68 68)⟩,⟨Z1121,(R u43 Z2202 43),Z3642,Z6404⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z6841 u28 28) u68 68),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1458,(R u98 Z2602 98),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R Z620 u5 5),(R Z7217 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u98 (R u65 Z1695 65) 98),(R u121 Z2957 121),(R (R Z5580 u63 63) u127 127)⟩,⟨(R u65 Z851 65),(R u7 Z1986 7),Z3386,Z6100⟩,⟨(R u7 Z1148 7),(R u106 Z2280 106),Z3739,Z6476⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),Z6888,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u126 Z1541 126),Z2646,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z670,(R Z7356 u28 28),Z670,Z670⟩,(R u43 Z1773 43),Z3071,(R (R Z5692 u63 63) u127 127)⟩,⟨(R (R Z940 u3 3) u20 20),(R u71 Z2022 71),Z3505,Z6188⟩,⟨Z1222,(R Z2346 u110 110),Z3826,(R Z6560 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6700,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2456,Z3875⟩,⟨⟨Z440,(R Z6994 u28 28),Z440,Z440⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u53 Z2731 53),Z5251⟩,⟨⟨(R u71 Z745 71),(R Z7641 u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1861,(R u126 Z3203 126),(R Z5960 u68 68)⟩,⟨Z1077,(R u121 (R u106 Z2117 106) 121),Z3610,Z6284⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z6769 u28 28) u68 68),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1386,(R u57 (R u53 Z2524 53) 57),Z4995⟩,⟨⟨(R u12 Z548 12),(R Z7133 u28 28),(R u12 Z548 12),(R u12 Z548 12)⟩,(R u80 Z1651 80),(R (R Z2877 u117 117) u127 127),(R (R Z5487 u63 63) u127 127)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z7780 u52 52),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,Z1928,Z3341,Z6032⟩,⟨Z1126,(R u43 Z2212 43),Z3656,Z6424⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z6845 u28 28) u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1472 u30 30) u61 61),Z2626,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z626,(R Z7250 u28 28),Z626,Z626⟩,(R u106 (R u98 Z1740 98) 106),(R u121 Z2961 121),(R (R Z5607 u63 63) u127 127)⟩,⟨Z859,(R u7 Z1993 7),Z3434,Z6124⟩,⟨(R u71 Z1163 71),Z2299,Z3758,Z6492⟩⟩,⟨⟨⟨(R u80 (R u71 Z369 71) 80),Z6892,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1554,Z2655,(R (R Z5141 u20 20) u84 84)⟩,⟨⟨(R u80 Z680 80),(R Z7510 u52 52),(R u80 Z680 80),(R u80 Z680 80)⟩,(R (R Z1815 u67 67) u107 107),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5730⟩,⟨(R (R Z964 u67 67) u84 84),Z2041,Z3524,Z6208⟩,⟨(R (R Z1233 u84 84) u120 120),(R u62 Z2362 62),Z3832,Z6584⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19434 ok19434)
