import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s16520 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 828744804740546580) (lf 155653) (lf 155653)) (lf 12953559227) (lf 8121032807) (lf 1867876)) (node (node (lf 14161207443) (lf 882795691481792544) (lf 14161207443) (lf 14161207443)) (lf 40136939708425) (lf 13872496543863466164312) (lf 666607519493423112)) (node (node (lf 990895282651824268) (lf 130854232637544) (lf 990895282651824268) (lf 990895282651824268)) (lf 102762974726248130400632852) (lf 3457357) (lf 1130522264866586662)) (node (lf 102266259726498) (lf 1008927827197329564) (lf 126454307012636) (lf 6493992579054663139336))) (node (node (node (lf 13221601413) (lf 909808493555613716) (lf 13221601413) (lf 13221601413)) (lf 139650863153310) (lf 17114718439) (lf 123157785346106)) (node (node (lf 1237138) (lf 999910174259494944) (lf 1237138) (lf 1237138)) (lf 119310502109321) (lf 1941725) (lf 1130534357481406472)) (node (lf 53330676293661) (lf 66526963769429) (lf 3490145) (lf 1130534363252768862)) (node (lf 8707709976289488486540) (lf 1144037465621381278) (lf 9150566931048665137180) (lf 8191120055436793167880))) (node (node (node (lf 85771571798148) (lf 7969903248337021779988) (lf 85771571798148) (lf 85771571798148)) (lf 14161584323) (lf 2023669) (lf 9150566955237920948296)) (node (node (lf 10404368998033204142098) (lf 1071946878650482724) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1495245658788495372) (lf 3178765) (lf 1130493676490096662)) (node (lf 94569074278532) (lf 136354006204616) (lf 3252619) (lf 7453151213295266594824)) (node (lf 16040452263) (lf 15504007363) (lf 8486484153190006341676) (lf 8191237149027105013768))) (node (node (node (lf 3288604689) (lf 738672809240461334) (lf 3288604689) (lf 3288604689)) (lf 125907571875973) (lf 958565) (lf 125359358771296)) (node (node (lf 981886983952621714) (lf 8781650069469870669862) (lf 981886983952621714) (lf 981886983952621714)) (lf 1695945) (lf 3408169) (lf 138000520839200)) (node (lf 7046832167) (lf 1810525) (lf 3539325) (lf 8781325793804024987656)) (node (lf 170432221560870) (lf 61029942616135) (lf 1638472) (lf 6125012663782550487052)))) (node (node (node (node (lf 1335443) (lf 8191029990041315360788) (lf 1335443) (lf 1335443)) (lf 12953559197) (lf 7047258185) (lf 123159932829786)) (node (node (lf 1220629) (lf 101166210138144) (lf 1220629) (lf 1220629)) (lf 57730333745221) (lf 136905775325369) (lf 137997836353544)) (node (node (lf 6375612447) (lf 972885278631592004) (lf 6375612447) (lf 6375612447)) (lf 117112149942421) (lf 3424597) (lf 1130500274902138922)) (node (lf 24741897609229) (lf 105785658228184424664121374) (lf 9150449837458353291292) (lf 7969732104954111623176))) (node (node (node (lf 1122313) (lf 828752501322055700) (lf 1122313) (lf 1122313)) (lf 1581121) (lf 17114718383) (lf 123158187999296)) (node (node (lf 5972877333) (lf 7453232293481722200100) (lf 5972877333) (lf 5972877333)) (lf 6107553867) (lf 1720444884563640414) (lf 1130493675819008012)) (node (lf 11208532131) (lf 8120901717) (lf 3424613) (lf 6124949611188743929864)) (node (lf 3288719403) (lf 12986944728738600517664) (lf 109962706092076) (lf 7969786148149640167432))) (node (node (node (lf 1216014783430770704) (lf 999880488116797460) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 15235342531) (lf 2056439) (lf 123159530176596)) (node (node (lf 120407194837147) (lf 8191147093527231856678) (lf 120407194837147) (lf 120407194837147)) (lf 6375989319) (lf 3162383) (lf 1130522263792844822)) (node (lf 1026915284114751620) (lf 52233044189259) (lf 3449251) (lf 5682272789415183171592)) (node (lf 11215908654132681342992) (lf 13134604255219359170628) (lf 123157785346106) (lf 8191246156226359771144))) (node (node (node (lf 11879456905) (lf 7305703369191469744150) (lf 11879456905) (lf 11879456905)) (lf 1026930679425286276) (lf 2007253) (lf 139653412798566)) (node (node (lf 15944730714125) (lf 891809490222497840) (lf 15944730714125) (lf 15944730714125)) (lf 1843345) (lf 3408183) (lf 138004682096672)) (node (lf 7046733833) (lf 6241869853) (lf 3441023) (lf 7969687068957837836296)) (node (lf 16644571321) (lf 108203214782563847118798886) (lf 126457259802696) (lf 891789696731185164)))) (node (node (node (node (lf 1409392645) (lf 7305604288900155785236) (lf 1409392645) (lf 1409392645)) (lf 12953542815) (lf 199018987405354) (lf 126458870415456)) (node (node (lf 117108525670533) (lf 111063023042592) (lf 117108525670533) (lf 117108525670533)) (lf 12101532535098123517960) (lf 136905573990584) (lf 1130500272620437512)) (node (node (lf 10671579287) (lf 1071978764487688286) (lf 10671579287) (lf 10671579287)) (lf 121510330671253) (lf 3359067) (lf 1130534359763107882)) (node (lf 103915728511141) (lf 123710025195679) (lf 8043735265026314502172) (lf 828753600028393480))) (node (node (node (lf 109960827576452) (lf 792714905257377812) (lf 109960827576452) (lf 109960827576452)) (lf 12953559225) (lf 1941681) (lf 116561655005256)) (node (node (lf 2214764553) (lf 828759099465662500) (lf 2214764553) (lf 2214764553)) (lf 13826089154) (lf 17114783967) (lf 1130534357749841932)) (node (lf 11476983971) (lf 8120901705) (lf 3457383) (lf 5534689829625983565832)) (node (lf 11879702699) (lf 123709958095064) (lf 125355869110316) (lf 891813890416492552))) (node (node (node (lf 1433759) (lf 101165136347158) (lf 1433759) (lf 1433759)) (lf 5704851525) (lf 2056419) (lf 8265123246295321624660)) (node (node (lf 102815008776339) (lf 101166210678822) (lf 102815008776339) (lf 102815008776339)) (lf 1827023) (lf 3522841) (lf 137999044313114)) (node (lf 126455515504802) (lf 121510733439179) (lf 3187075) (lf 6272568599774962565128)) (node (lf 12953460909) (lf 125909316706469) (lf 1572928) (lf 1071931485487693832))) (node (node (node (lf 1812111379) (lf 999900282413105174) (lf 1812111379) (lf 1812111379)) (lf 113263121064130) (lf 8523800679) (lf 9371981937213971415130)) (node (node (lf 103914386186389) (lf 107764488405060) (lf 103914386186389) (lf 103914386186389)) (lf 14698586323) (lf 3473723) (lf 1130514568150859812)) (node (lf 32438747504683) (lf 761941) (lf 8043555121041219354652) (lf 792708304429383688)) (node (lf 1531963) (lf 1108016365720846502) (lf 119860995244116) (lf 828755799320117260)))) (node (node (node (node (lf 11074084997) (lf 747678904554356756) (lf 11074084997) (lf 11074084997)) (lf 17114292399) (lf 1941677) (lf 136354743648356)) (node (node (lf 116558232961156) (lf 891820483057057824) (lf 116558232961156) (lf 116558232961156)) (lf 13490512009) (lf 25502318684) (lf 1130514566271811592)) (node (lf 14966579351) (lf 9003002017000365523092) (lf 3490139) (lf 134704671424600)) (node (lf 130303739076749) (lf 140202699612319) (lf 9371900838335818137628) (lf 8191102041038283653128))) (node (node (node (lf 3020136461) (lf 7453376399873705295892) (lf 3020136461) (lf 3020136461)) (lf 4765294659) (lf 974931) (lf 126457259802696)) (node (node (lf 1261056276323008520) (lf 101166076461092) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 5033730061) (lf 3252619) (lf 1130494775867523092)) (node (lf 1351717) (lf 136904298930377) (lf 3457387) (lf 6493920521460625080328)) (node (lf 11745452199) (lf 843875) (lf 116559775957036) (lf 101164197412872))) (node (node (node (lf 1187857) (lf 6125057705276382412822) (lf 1187857) (lf 1187857)) (lf 125907571876035) (lf 1859763) (lf 9372062998708729348180)) (node (node (lf 837756402579759250) (lf 891803992664358950) (lf 837756402579759250) (lf 837756402579759250)) (lf 16040714443) (lf 3178785) (lf 1130534358689366042)) (node (lf 3288653861) (lf 9224371956933029675162) (lf 3416479) (lf 7453160220494521352200)) (node (lf 483379) (lf 1099004218327990436) (lf 126456722931776) (lf 7305577262904345001996))) (node (node (node (lf 10403094675) (lf 972859989864153110) (lf 10403094675) (lf 10403094675)) (lf 126457663250626) (lf 16712130791) (lf 9372063005305799114848)) (node (node (lf 990878240020267148) (lf 972888582535184458) (lf 990878240020267148) (lf 990878240020267148)) (lf 14698569875) (lf 3522881) (lf 1130500274633703462)) (node (lf 102815948431523) (lf 14832853149) (lf 1277980) (lf 909801896485847048)) (node (lf 12550824107) (lf 66527500755045) (lf 136353669906516) (lf 101164465848332))))) (node (node (node (node (node (lf 1204357) (lf 7305586274501646270484) (lf 1204357) (lf 1204357)) (lf 12685107373) (lf 7047274569) (lf 1884262)) (node (node (lf 12013756563) (lf 972867685371379744) (lf 12013756563) (lf 12013756563)) (lf 57730333745223) (lf 1693419988264583272) (lf 1130484879457419272)) (node (node (lf 1302559) (lf 7453376426261984362564) (lf 1302559) (lf 1302559)) (lf 102762974726248130400518164) (lf 3490125) (lf 1130525563401519142)) (node (lf 1417261) (lf 1826911) (lf 136349911810076) (lf 828752500516749320))) (node (node (node (lf 11074183301) (lf 972858889278324756) (lf 11074183301) (lf 11074183301)) (lf 1144019870952046750) (lf 16040911055) (lf 8412724206189379584058)) (node (node (lf 1294487) (lf 118754235842592) (lf 1294487) (lf 1294487)) (lf 14564270217) (lf 1941693) (lf 1130484879725854732)) (node (lf 6510092321) (lf 6510288981) (lf 3514795) (lf 5460866824533992112136)) (node (lf 8707709974640019669132) (lf 1144036915530023070) (lf 8412724189696705167388) (lf 828759097586614280))) (node (node (node (lf 94567664820356) (lf 8191264177221939052564) (lf 94567664820356) (lf 94567664820356)) (lf 15235326147) (lf 2056437) (lf 9371954905720602493000)) (node (node (lf 10404369013426501156891) (lf 828759099599880230) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 182525104783372) (lf 3195149) (lf 1130494776001740822)) (node (lf 125355869642914) (lf 136354476007624) (lf 3375481) (lf 7969660047360073564168)) (node (lf 1958063) (lf 15504007331) (lf 8412724198492798189612) (lf 882780300735184904))) (node (node (node (lf 9731940489) (lf 828753600967917590) (lf 9731940489) (lf 9731940489)) (lf 125908377182341) (lf 958549) (lf 136354475212896)) (node (node (lf 1286173) (lf 828759099868315690) (lf 1286173) (lf 1286173)) (lf 1843407) (lf 3162411) (lf 16845832224)) (node (lf 7046750217) (lf 6510321755) (lf 3359103) (lf 693629111553441800)) (node (lf 170432221560854) (lf 61029942616103) (lf 119860189937736) (lf 7305604284502109274124)))) (node (node (node (node (lf 1597587) (lf 675621314945531924) (lf 1597587) (lf 1597587)) (lf 12684992669) (lf 8121032777) (lf 136354072559706)) (node (node (lf 5704491029) (lf 91266444738592) (lf 5704491029) (lf 5704491029)) (lf 48933166948361) (lf 136905708437720) (lf 1130493675550572552)) (node (node (lf 2080595991) (lf 972886378143219782) (lf 2080595991) (lf 2080595991)) (lf 121510599237829) (lf 3473749) (lf 138001058709546)) (node (lf 26941055082509) (lf 12913288357932668928030) (lf 7822320292945868685340) (lf 738665112659066888))) (node (node (node (lf 598025) (lf 6494001592850987663380) (lf 598025) (lf 598025)) (lf 21475369008) (lf 1144045712428351662) (lf 8265123235300205346880)) (node (node (lf 2214780937) (lf 7969741127546529169444) (lf 2214780937) (lf 2214780937)) (lf 745547) (lf 210015244697710) (lf 1130494775330652172)) (node (lf 11476967587) (lf 66526963769417) (lf 3457381) (lf 6493884492663606050824)) (node (lf 3288719399) (lf 1585320401323098144) (lf 116559775957036) (lf 8191147077034557440008))) (node (node (node (lf 1302673) (lf 7969687076654419230742) (lf 1302673) (lf 1302673)) (lf 14161633475) (lf 2023651) (lf 125358553464916)) (node (node (lf 102814874558611) (lf 792724800862027814) (lf 102814874558611) (lf 102814874558611)) (lf 7449731143) (lf 3244303) (lf 1130525562327777302)) (node (lf 125355869642884) (lf 52232909840411) (lf 3473785) (lf 675614713043927048)) (node (lf 11879702701) (lf 13134604255219359170596) (lf 136351925076026) (lf 891787499989942280))) (node (node (node (lf 1187977) (lf 7969786155846221561878) (lf 1187977) (lf 1187977)) (lf 1026937276696404100) (lf 8523817079) (lf 139654620758136)) (node (node (lf 18143888187405) (lf 972874283515314224) (lf 18143888187405) (lf 18143888187405)) (lf 123159128375440) (lf 3359035) (lf 1130496975964553252)) (node (lf 7046832137) (lf 6510321749) (lf 3539327) (lf 8191047997842755108872)) (node (lf 2031801) (lf 131407143526567) (lf 136352864600136) (lf 828752500785184780)))) (node (node (node (node (lf 2483134469) (lf 7969687075554907602964) (lf 2483134469) (lf 2483134469)) (lf 17114341563) (lf 199018987208746) (lf 136354475212896)) (node (node (lf 85771907383428) (lf 118759604551712) (lf 85771907383428) (lf 85771907383428)) (lf 13490512069) (lf 2089211) (lf 138001058430984)) (node (lf 1302683) (lf 9003002018649834406084) (lf 3391835) (lf 1130514568956166192)) (node (lf 97318390243469) (lf 140202833862863) (lf 8265096193911231774748) (lf 7231871349203642138632))) (node (node (node (lf 13422895236) (lf 999900282278887444) (lf 13422895236) (lf 13422895236)) (lf 12953559217) (lf 15973843120) (lf 8486457146985404858440)) (node (node (lf 5972959253) (lf 792723701350400036) (lf 5972959253) (lf 5972959253)) (lf 14631420107) (lf 17114718431) (lf 1130488178797658132)) (node (lf 12013854883) (lf 123709622493385) (lf 3359083) (lf 5682263782215928414216)) (node (lf 11879702695) (lf 1859683) (lf 136350985551916) (lf 909828288926007304))) (node (node (node (lf 1695903) (lf 891795194289324054) (lf 1695903) (lf 1695903)) (lf 6778593349) (lf 2056403) (lf 8486511196778003169364)) (node (node (lf 120407194820755) (lf 1071957877524906022) (lf 120407194820755) (lf 120407194820755)) (lf 1958095) (lf 3162395) (lf 1130496975293464602)) (node (lf 15436406946) (lf 121510733373595) (lf 3219847) (lf 6493929528659879837704)) (node (lf 11879686289) (lf 130307497435301) (lf 119859653066816) (lf 6051198665889813790732))) (node (node (node (lf 1812127763) (lf 101165136936982) (lf 1812127763) (lf 1812127763)) (lf 1035941177416278210) (lf 1040503) (lf 8486529217773582450784)) (node (node (lf 121506572230805) (lf 972886383511928902) (lf 121506572230805) (lf 121506572230805)) (lf 14295916739) (lf 3375425) (lf 137999715991588)) (node (lf 3959791659) (lf 761885) (lf 102265050841116) (lf 101164196823048)) (node (lf 172627285393450) (lf 1071983720075411622) (lf 123159530176596) (lf 828759097855049740)))) (node (node (node (node (lf 13221568645) (lf 792714901499150356) (lf 13221568645) (lf 13221568645)) (lf 17114292383) (lf 15906676909) (lf 139653278580836)) (node (node (lf 116558702747780) (lf 107759119400992) (lf 116558702747780) (lf 116558702747780)) (lf 119310502125705) (lf 2056429) (lf 1130522262853320712)) (node (lf 1826975) (lf 9003002018649834291348) (lf 3162463) (lf 16845832296)) (node (lf 6936768500368374268044) (lf 1144037465621479630) (lf 123155772080156) (lf 747672311913824264))) (node (node (node (lf 9887652997286160605188) (lf 7969885233938512265236) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 5033746499) (lf 811091) (lf 136352864600136)) (node (node (lf 1269787) (lf 882795693897973796) (lf 1269787) (lf 1269787)) (lf 6241738765) (lf 3318163) (lf 1130534358286712852)) (node (lf 6778363941) (lf 1117015867454554312) (lf 3285391) (lf 828743704423596040)) (node (lf 1433771) (lf 15504023779) (lf 119858310889516) (lf 7305793433487435923464))) (node (node (node (lf 2214731789) (lf 828752501456273430) (lf 2214731789) (lf 2214731789)) (lf 125908377182403) (lf 1728691) (lf 125358956118106)) (node (node (lf 981871590655615122) (lf 972868785957175334) (lf 981871590655615122) (lf 981871590655615122)) (lf 14966972615) (lf 3211553) (lf 137999715434528)) (node (lf 2617548809) (lf 9224371956933029609626) (lf 3441021) (lf 7969669054559328321544)) (node (lf 12550824099) (lf 9003074083391570215076) (lf 136352327729216) (lf 666609717644263436))) (node (node (node (lf 14161191059) (lf 738675003700281370) (lf 14161191059) (lf 14161191059)) (lf 1646665) (lf 17114783975) (lf 9371981942711529554020)) (node (node (lf 990895282651873428) (lf 111063023288394) (lf 990895282651873428) (lf 990895282651873428)) (lf 981901281160872082) (lf 3547567) (lf 1130511269750145062)) (node (lf 837765199746654370) (lf 15101305045) (lf 119857237147676) (lf 972852292208558088)) (node (lf 12550824091) (lf 57731273498697) (lf 139652204838996) (lf 5682272796012252938260))))) (node (node (node (node (node (lf 1335429) (lf 7453160227091591118868) (lf 1335429) (lf 1335429)) (lf 12685107357) (lf 66527500738633) (lf 2031736)) (node (node (lf 14161240211) (lf 90166933094432) (lf 14161240211) (lf 14161240211)) (lf 48933166964745) (lf 1693419988264583256) (lf 1130485978969063432)) (node (node (lf 2214846491) (lf 7969885260326791331908) (lf 2214846491) (lf 2214846491)) (lf 121510599237843) (lf 3375445) (lf 137999850209318)) (node (lf 26941055131685) (lf 69825498701915) (lf 139648446742556) (lf 7231862342004387381256))) (node (node (node (lf 13221666949) (lf 81370840039444) (lf 13221666949) (lf 13221666949)) (lf 139650863055006) (lf 16040911023) (lf 9150485886046581620800)) (node (node (lf 2214780949) (lf 6494001601647080685604) (lf 2214780949) (lf 2214780949)) (lf 972888033719779464) (lf 1810621) (lf 1130488178260787212)) (node (lf 87046201075363972919820304) (lf 66526426865737) (lf 3375461) (lf 5682227753418909384712)) (node (lf 8707709976289488437388) (lf 1843297) (lf 9150593952646429409308) (lf 7231916385199915925512))) (node (node (node (lf 94568470126724) (lf 909808495569223700) (lf 94568470126724) (lf 94568470126724)) (lf 13624729795) (lf 2007267) (lf 9371981927318366765128)) (node (node (lf 87421711769747) (lf 7305703377987562766374) (lf 87421711769747) (lf 87421711769747)) (lf 6375989323) (lf 3260685) (lf 1130500273559961622)) (node (lf 1026915284114751620) (lf 1117015867454554312) (lf 3408249) (lf 8191020976244990836744)) (node (lf 1450033) (lf 1035953273856082082) (lf 116560715481146) (lf 7453376393276635529224))) (node (node (node (lf 11879456909) (lf 747680008495218710) (lf 11879456909) (lf 11879456909)) (lf 1026937276696404162) (lf 2040053) (lf 126459138850916)) (node (node (lf 18143888236565) (lf 972878686393663536) (lf 18143888236565) (lf 18143888236565)) (lf 1843401) (lf 3309873) (lf 138003205521440)) (node (lf 3288637449) (lf 6241869909) (lf 3383707) (lf 7231817306008113594376)) (node (lf 1573049) (lf 57731273252903) (lf 123158724870216) (lf 738667307118886924)))) (node (node (node (node (lf 1597603) (lf 6051225691885624573972) (lf 1597603) (lf 1597603)) (lf 864795044787617948) (lf 7449698347) (lf 139652607492186)) (node (node (lf 10182981046450943836164) (lf 96764002959392) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 57729259970569) (lf 136905708437688) (lf 1130494775062216712)) (node (node (lf 6375596059) (lf 999907975907491910) (lf 6375596059) (lf 6375596059)) (lf 121510599237781) (lf 3490133) (lf 1130514568553513002)) (node (lf 97318390292645) (lf 123710025195727) (lf 109961632350236) (lf 8781388844198808289288))) (node (node (node (lf 9664798852) (lf 828753600833699860) (lf 9664798852) (lf 9664798852)) (lf 21475368992) (lf 1958125) (lf 9150593972437638709312)) (node (node (lf 5972959255) (lf 747687705076613156) (lf 5972959255) (lf 5972959255)) (lf 6107553867) (lf 210015244697694) (lf 1130496974353940492)) (node (lf 12013838499) (lf 6510288969) (lf 3506533) (lf 7453115184498247565320)) (node (lf 7449485359) (lf 15101321433) (lf 1409068) (lf 792708308187611144))) (node (node (node (lf 1433745) (lf 738672804677025814) (lf 1433745) (lf 1433745)) (lf 15235375299) (lf 2023635) (lf 136353669906516)) (node (node (lf 120407060603027) (lf 882806693175001126) (lf 120407060603027) (lf 120407060603027)) (lf 1695947) (lf 3293455) (lf 137998776467478)) (node (lf 843815) (lf 12765570287955625001034) (lf 3506553) (lf 6051207670890045292552)) (node (lf 12953460911) (lf 13134604253569890156580) (lf 109964048269376) (lf 8191264170624869285896))) (node (node (node (lf 1450129) (lf 909828289865531414) (lf 1450129) (lf 1450129)) (lf 1630279) (lf 8121147495) (lf 9150593986731289870426)) (node (node (lf 51129505521677) (lf 1071953475720249392) (lf 51129505521677) (lf 51129505521677)) (lf 1728595) (lf 3391803) (lf 1130500274499485732)) (node (lf 1333122666856742920) (lf 794717) (lf 94568469331996) (lf 738665108095631368)) (node (lf 16644571321) (lf 135805726941351) (lf 139651399532616) (lf 6494001588452941152268)))) (node (node (node (node (lf 9463472261) (lf 693635713455046676) (lf 9463472261) (lf 9463472261)) (lf 17114341551) (lf 199018181902378) (lf 139653010145376)) (node (node (lf 954848892909928580) (lf 122058139484192) (lf 954848892909928580) (lf 954848892909928580)) (lf 119310502125765) (lf 2056411) (lf 1130511267736879112)) (node (lf 14966579355) (lf 9003002018649834406036) (lf 3440987) (lf 1130525564072607792)) (node (lf 130304007577741) (lf 140202833862815) (lf 8412670146501176623132) (lf 7305658325498614562824))) (node (node (node (lf 13422952585) (lf 101165002719252) (lf 13422952585) (lf 13422952585)) (lf 12953526449) (lf 974965) (lf 9371900862525073948744)) (node (node (lf 5972860937) (lf 8781442902787499622436) (lf 5972860937) (lf 5972860937)) (lf 14631395522) (lf 1148555360443678942) (lf 137998641659924)) (node (lf 15235080355) (lf 136904298930389) (lf 3391851) (lf 666607513789169672)) (node (lf 1450159) (lf 6913040483) (lf 139649520484396) (lf 972878683709308936))) (node (node (node (lf 1695919) (lf 972859988789952534) (lf 1695919) (lf 1695919)) (lf 6778691653) (lf 2056371) (lf 9371954912317672259668)) (node (node (lf 120409073901723) (lf 7969885243834116915238) (lf 120409073901723) (lf 120409073901723)) (lf 13893198023) (lf 3195163) (lf 1130500273828397082)) (node (lf 15436464295) (lf 122610245066907) (lf 3375485) (lf 828744803935240200)) (node (lf 12953460881) (lf 1099008066820260036) (lf 123158187999296) (lf 6124985642184786214924))) (node (node (node (lf 3422773267) (lf 882787997316579350) (lf 3422773267) (lf 3422773267)) (lf 126457260597442) (lf 974951) (lf 9371972933313251541088)) (node (node (lf 121506572230797) (lf 108864000032838) (lf 121506572230797) (lf 121506572230797)) (lf 14295916691) (lf 3408193) (lf 1130534359360454692)) (node (lf 10994520702001000833058) (lf 15101305051) (lf 109961632350236) (lf 882780298318970888)) (node (lf 172627285393434) (lf 1108012517094375590) (lf 125358553464916) (lf 792710507210866700)))) (node (node (node (node (lf 10000375941) (lf 101165002129428) (lf 10000375941) (lf 10000375941)) (lf 105565599940766) (lf 1957999) (lf 136354877866086)) (node (node (lf 10604437650) (lf 909835981346619424) (lf 10604437650) (lf 10604437650)) (lf 14564270277) (lf 2056413) (lf 1130525561388253192)) (node (lf 4362346525) (lf 1777753) (lf 3408225) (lf 138004682702958)) (node (lf 8707709976289488486564) (lf 1008928926708908190) (lf 125354795368476) (lf 6494019600652427411464))) (node (node (node (lf 95118293082253) (lf 8191246162823429537812) (lf 95118293082253) (lf 95118293082253)) (lf 13356277955) (lf 679987) (lf 139651399532616)) (node (node (lf 50031738724379) (lf 891802893152731172) (lf 50031738724379) (lf 50031738724379)) (lf 182525104832580) (lf 3449251) (lf 1130488178931875862)) (node (lf 125905692565667) (lf 123159866671304) (lf 3482023) (lf 7231790284410349322248)) (node (lf 16040452267) (lf 15369789635) (lf 123156845821996) (lf 7453367386077380771848))) (node (node (node (lf 3288473613) (lf 7231862349700968775702) (lf 3288473613) (lf 3288473613)) (lf 125908377215173) (lf 9224480056518695862450) (lf 126458467762266)) (node (node (lf 981886983952629915) (lf 8781623047872106397734) (lf 981886983952629915) (lf 981886983952629915)) (lf 16040714439) (lf 3244321) (lf 137999849668640)) (node (lf 7046750245) (lf 9224362949183415074970) (lf 3473789) (lf 8191029983444245594120)) (node (lf 12550824083) (lf 1099008066820014244) (lf 139650862661696) (lf 8781316788803793485836))) (node (node (node (lf 10403111059) (lf 747682203089240090) (lf 10403111059) (lf 10403111059)) (lf 48933166964805) (lf 139654621749478) (lf 9372063008604333998182)) (node (node (lf 990895282651873420) (lf 999917876880851032) (lf 990895282651873420) (lf 990895282651873420)) (lf 1744981) (lf 3227975) (lf 1130512369261789222)) (node (lf 95669055742114) (lf 15101304989) (lf 123155772080156) (lf 74773770272776)) (node (lf 12550758555) (lf 7047274597) (lf 1785946) (lf 675621310113693716))))) (node (node (node (node (node (lf 1597573) (lf 7969669061156398088212) (lf 1597573) (lf 1597573)) (lf 12953559213) (lf 8121032805) (lf 2080894)) (node (node (lf 7748434236364146507923) (lf 792724797103849504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 57729259986953) (lf 1693419988130267224) (lf 1130488177992351752)) (node (node (lf 2214846487) (lf 891820485338775620) (lf 2214846487) (lf 2214846487)) (lf 119311307530437) (lf 3391829) (lf 1130534359494672422)) (node (lf 26941055131661) (lf 12913153249393756454942) (lf 7822284264148849655836) (lf 7305649318299359805448))) (node (node (node (lf 13221798021) (lf 6125057704176870785044) (lf 13221798021) (lf 13221798021)) (lf 139650460401822) (lf 17114718415) (lf 116561118134336)) (node (node (lf 1543675913) (lf 828753601907441700) (lf 1543675913) (lf 1543675913)) (lf 1663051) (lf 1126034063100707004) (lf 137998104789004)) (node (lf 2885984291) (lf 5973385289) (lf 3391845) (lf 630578716770140168)) (node (lf 1433647) (lf 1585320401457348696) (lf 9371954881531346681884) (lf 7305703361494888349704))) (node (node (node (lf 385055) (lf 972858890352525332) (lf 385055) (lf 385055)) (lf 14161600707) (lf 2007251) (lf 9372062992111659581512)) (node (node (lf 102815008792731) (lf 7969786164642314584102) (lf 102815008792731) (lf 102815008792731)) (lf 7449731147) (lf 3293453) (lf 138001058545686)) (node (lf 125355399856260) (lf 1794139) (lf 3424633) (lf 666607518621007880)) (node (lf 4362477613) (lf 1876069) (lf 1523770) (lf 7969885227341442498568))) (node (node (node (lf 1187981) (lf 7969759134248457289750) (lf 1187981) (lf 1187981)) (lf 954873085387358340) (lf 2007269) (lf 139653278580836)) (node (node (lf 18143888236557) (lf 101166881767472) (lf 18143888236557) (lf 18143888236557)) (lf 1646737) (lf 3359031) (lf 16845176864)) (node (lf 7046832165) (lf 761947) (lf 3408255) (lf 7305604282303086018568)) (node (lf 16644571321) (lf 61029808136231) (lf 125357748158536) (lf 747674506507845644)))) (node (node (node (node (lf 106663500726404) (lf 6125012668180596998164) (lf 106663500726404) (lf 106663500726404)) (lf 12953542831) (lf 199018987405386) (lf 125359358771296)) (node (node (lf 117108525670547) (lf 108863999754272) (lf 117108525670547) (lf 117108525670547)) (lf 57730333745161) (lf 1121531563521802424) (lf 1130496974085505032)) (node (node (lf 6375596055) (lf 8781650087062056714310) (lf 6375596055) (lf 6375596055)) (lf 119311307415701) (lf 3539285) (lf 1130525563669954602)) (node (lf 95119232770189) (lf 140202833862875) (lf 9150485866255372320796) (lf 6494001586253917896712))) (node (node (node (lf 109960827576452) (lf 747678908983590932) (lf 109960827576452) (lf 109960827576452)) (lf 175926222913568) (lf 1958065) (lf 8486529200181396406336)) (node (node (lf 5972877321) (lf 828755800930730020) (lf 5972877321) (lf 5972877321)) (lf 119860593516738) (lf 17114783983) (lf 1130500272888872972)) (node (lf 15235063971) (lf 8120967257) (lf 3359079) (lf 630578721601978376)) (node (lf 3154468903) (lf 15101305049) (lf 123156845821996) (lf 8781442887394336833544))) (node (node (node (lf 1695889) (lf 792716001010778134) (lf 1695889) (lf 1695889)) (lf 1613893) (lf 2023603) (lf 139652204838996)) (node (node (lf 120409073885339) (lf 972878685722574886) (lf 120409073885339) (lf 120409073885339)) (lf 1695943) (lf 3227925) (lf 1130534358420930582)) (node (lf 11678310562) (lf 12765561280206010400794) (lf 3539321) (lf 6124994647185017716744)) (node (lf 106114751766673) (lf 13134604255219358924836) (lf 116561118134336) (lf 972852293282758664))) (node (node (node (lf 1204243) (lf 972878684648833046) (lf 1204243) (lf 1204243)) (lf 1468229558850871362) (lf 991351) (lf 9371954915616207143002)) (node (node (lf 10478164982626875817996) (lf 972885284000301124) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 6107603027) (lf 3440955) (lf 1130511269615927332)) (node (lf 1400875) (lf 6510321693) (lf 94568469331996) (lf 747672307484590088)) (node (lf 16644571321) (lf 1108016365720846534) (lf 1736788) (lf 747674510937079820)))) (node (node (node (node (lf 10000343173) (lf 738671705165398036) (lf 10000343173) (lf 10000343173)) (lf 17114341535) (lf 1941733) (lf 126459138850916)) (node (node (lf 116558702747794) (lf 12348882976) (lf 116558702747794) (lf 116558702747794)) (lf 14564270279) (lf 2056379) (lf 1130512367248523272)) (node (lf 1302679) (lf 9002984002601856041108) (lf 3473755) (lf 1130534360165761072)) (node (lf 103915460010125) (lf 140202699612367) (lf 9150539909450900865052) (lf 7969741112153366380552))) (node (node (node (lf 1155085) (lf 7305793440084505690132) (lf 1155085) (lf 1155085)) (lf 106115490054320) (lf 974947) (lf 123158724870216)) (node (node (lf 5972959241) (lf 972878685588357156) (lf 5972959241) (lf 5972959241)) (lf 119860593516738) (lf 3187075) (lf 1130493676355878932)) (node (lf 15235113123) (lf 136903762026697) (lf 3441003) (lf 6124985639985762959368)) (node (lf 16040468655) (lf 827491) (lf 9150485875051465343020) (lf 999900281473581064))) (node (node (node (lf 113261375897744) (lf 82470351667222) (lf 113261375897744) (lf 113261375897744)) (lf 117111478853827) (lf 1859795) (lf 9371981933915436531796)) (node (node (lf 120409073868947) (lf 8191246172719034187814) (lf 120409073868947) (lf 120409073868947)) (lf 14966972619) (lf 3522845) (lf 1130525562596212762)) (node (lf 126455515504802) (lf 9224371956933029675210) (lf 3391869) (lf 7305586267904576503816)) (node (lf 864788446912544912) (lf 1099008066820260004) (lf 125357211287616) (lf 6493920523659648335884))) (node (node (node (lf 10134659219) (lf 8191264178321450680342) (lf 10134659219) (lf 10134659219)) (lf 126457663258823) (lf 17114800375) (lf 9371981940512506298464)) (node (node (lf 846763051944411276) (lf 1071965575314260038) (lf 846763051944411276) (lf 846763051944411276)) (lf 14698569923) (lf 3440961) (lf 1130496976098770982)) (node (lf 102816082665643) (lf 14832853205) (lf 116558702215196) (lf 891787497707929608)) (node (lf 1414162721943142426) (lf 1108016365720617126) (lf 126458065109076) (lf 972878683977744396)))) (node (node (node (node (lf 11074117765) (lf 891794094777696276) (lf 11074117765) (lf 11074117765)) (lf 139650863153326) (lf 8523735143) (lf 139654620758136)) (node (node (lf 10604437650) (lf 108858631045152) (lf 10604437650) (lf 10604437650)) (lf 13490495625) (lf 2056381) (lf 137997836943368)) (node (lf 6509830173) (lf 53332287332425) (lf 3440993) (lf 1130534361910591562)) (node (lf 8707655931444491223180) (lf 1144037465621479582) (lf 136349911810076) (lf 7453250292487068925960))) (node (node (node (lf 95118293049477) (lf 891794097059708948) (lf 95118293049477) (lf 95118293049477)) (lf 13624713411) (lf 13651122103079349665842) (lf 8412697192288196706376)) (node (node (lf 10404224882845128286226) (lf 972867686445547556) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 182525104832524) (lf 3383707) (lf 137998775877654)) (node (lf 125905692565637) (lf 136354476007636) (lf 3391859) (lf 7305577260705321746440)) (node (lf 1433767) (lf 15369789603) (lf 136350985551916) (lf 7969876220142187741192))) (node (node (node (lf 3288473609) (lf 7969732112650693017622) (lf 3288473609) (lf 3288473609)) (lf 117111478853765) (lf 991349) (lf 136354072559706)) (node (node (lf 981886983818403986) (lf 999890383721447462) (lf 981886983818403986) (lf 981886983818403986)) (lf 16040845519) (lf 3277089) (lf 138000118136864)) (node (lf 3288653833) (lf 9224371956382669815962) (lf 3506557) (lf 675614717875765256)) (node (lf 102266595197074) (lf 1892455) (lf 116561655005256) (lf 6051225687487578062860))) (node (node (node (lf 12013723795) (lf 891797393312579610) (lf 12013723795) (lf 12013723795)) (lf 57729259987013) (lf 2039929) (lf 1130480481410842632)) (node (node (lf 8117414155484147122316) (lf 118759604682840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 102762974726248130400632900) (lf 3457353) (lf 1130514568285077542)) (node (lf 102266259734699) (lf 14832803997) (lf 125354795368476) (lf 6125057697579801018376)) (node (lf 9224218816401005428890) (lf 66527500755017) (lf 1835104) (lf 6493929535256949604372))))))
set_option maxRecDepth 524288 in
private def p16520 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6e352869a8d7711fc0f5454788be151a35bc42308a2112435b46b9801225fa35bc2cf07dd1ace24b86b289db156427646b5859e08f413844f78a0e13da359c13103720602357c1b3029d1aae24186a7893215142ac85568d4b1a9435f80b70d091a9605780ad0d111a6e36486e501561a6a050c0770141158e0d989648a8f11ac241405f80be1be2289c5590a25141e2a4854689fb0b441d144e38ab2141a0bfc11102fd07d60ec81f4873f15942b1895a84730e7c34341a985a6015a085c1a903561bda02cc239038a017c35281c30d4e042c4bb84950926125c10f82270452046c27186f700b21c0c0d484bb05920b1435544e3829e001409484e309fa1a7c0b286f28d4f124c24b8117044d1a960e2805f0386124c24b8113044d1a8e03c897e89fb059c0b5868d0d1604a40a044cb899613f435180e50d4913f607580e70d65132e35a86d101d21a9a11cc4cb09c6000c00b8019047202740ac86b7014a1b02271c06b0059027608b809c8997057c0b0869e8217042c35e81050d7d12e60e285528597154427142c782360e8a14dc06b053200d2137c15902be1a2a11cc01902b21b6a111c117014506b624a869912761a5a02fc2230886125c249805f022e089c02a81bb0dee027424a800b056e103437f405f8886016436181ad020e1b7202cc05900bd06b622186c304460b1c0d68049099612e427e86dd058e02ac05280ad0d1a1ae4380801700660a6c15086fd0df61c1411c83e104dd0b1e24a82c705961aae37f893b0df9017e02f805d0d1a25d435544eb8aca13aa356c053044d0186030805f0d11042e083810b0da1154e24d84328987154c26144bf897e12b22b8c2cd0ae11a862a084fc8ae31254159423b847609ba266c1bb0301110e11184430999139600b802c899b260c4bb81bf093e127424b8495092625ac113814f00a6046c0898005001a04a407e82b7099a1b8436a86af0dda1c2438a871301ce0d2c0c48570899b133420686a10de1133624f849d01fa125435686eb0da61b7c386870f0316039c1a58570888706fc4b284428977012426681c9021f12ec272410d821a1b5c08786bc821b042c08686ca8887110c0df814e8d430594206802d0d31110e24f849b037e110c0ce86a08d63127c24b84930096258a350c00509a7019c0214443892e1a82111c49f0936125c221822300e606fc269819d0d4304c40c044d5892e124c11a821e80e7088c37a80730e3a1c1c0ad84d489a7125c24984d289ab25d435044d392f2087a111c0730e3a110c0c9801f0e2e259c383815f12f501ce22189830dd2127c24d80730346088c08b86cf0156029426942238886260c0da84970926088a269c6bb0d42008c49e422392f2088a25bc55309a901ce358844313061ba402d8973036a060c24b8495092606340c086f500120034009897f0db2039c01d84c1096e134c4c2822300a6046c08b82b70e421b3c38f8073069603024c2c44312f2260e24f849b092e06840d281bb0e211c76221849f0936125c249804b009a088c0e7806703420694388c12b0301110e38e84970926110c3888717046a088c4b8c04b03ad1c464bb871112e2061437a81870d62110c37489830d42261408b80ab0d9d261624b8493044d260e00f898180c600b24bfc113044125f603b809c92f700b4350497192e2125c2498443044d25c64b8897a8887110c0df81b50e0e1c5c0ac81430de925ee24a85ba92f308d438e4977892e052a4b8c49500a6046c08987210db20d2c4b84975802a00b22b3c5670a6b156429a497185661c7a0bfc497092a25c20a5c1bb02fd050e0a18005029525ce0818497092a041408386d90d9e25c603e80e092df03f44b6c0fb003a010a221c49b088606d4219444392d6125c249821f08861a8438e82350e2e057c0b2870712ca1bd2221c443005925ae24b849312d3012c026822692cf06fc4b2c129029d258e11b82228887126c22884430032006c1ed4961800e257e0068140805f006c01744bf8ac612fc2aac5550931088624b849501c1087e1108051043d257624b8493038610ac0298222826b04cc09a845c8917119419b848a92b711ac25644bd8a8e12f427b822a92b304bc007495788e612b2273c56509cd25561d385070ab214724a9c1210459121622f84848a13152428445058a0a14462b2851092a3119424543c5878a11724a7c1d5039a015a1e2c00900160f124a6c209094d252e2258445066a122a4a4c3a70a3f151c2a4851e928f119c1ea84a106252516001800b04cd250e096812b126d250649b812b127f06ec0be493d80d200b249dc2d5048a0ada49cc0930012051a0ffc497040607fa49bc49703fd24d6025804f073924ce2498931840e129a497c4990a5215242ad412f825a04bc22e42fb88ee0a7a16fc2df00ad01ee03d82fa8a37154428d449188ca12421cfc69906961a72157c23f055d0e6e1678273852608f4139429f873e014c1cd402f80d60a7c01742af859a0aba496c2cf053209c2495c4990456155c2ac84f492530d9c155834d093214442b28554924f117c24183cb124b1514293c5590a4d248e1b382ab069d2486255891f8a8624762b285629237021406d491988ae11341fa83ef0382053a48bc45f08160cac243491588be11bc24242f385e60bd4007491383b207ca0abc1310372055a240c45f0901) (ReplayFast.packedGroup 6 0x23d23b1c76310fe03a43f4476381d603943f1472788ce2632392c7250e6a1c8c07387328e4b1c9439380e90ec51c9607580e50e4927fe20b83d493fb081c0e8823693f702943b74911814a1df2487c41b094d21660578858921b1ed4056875491c302943aa48df91be02ac058880091bf20740538850912b02ac44a48338f6e21c4053883291af243446f88d707c22382486c911121a0f8c487491187ca0f9c48847ad82b21eb24fcc4a706fe099a4fbc76f02c21dc2443c16302d6221a4fac379094d20c6418873902c620aa4f9c15f02b622c24f8c3bb07e927ae00a89ea911b22340af888a93df04d40a749ed849a11724f5c06300610b6622e82d9049a0ac24f4c55d0a72103a4f3c5390a2d27962bf808b0be9278e172826893c3151429383c893bf11dc4a849dd892e080425349db8842276623d84b48ac311b424042a58ac20a924ebc017006527561db83c8880b094c20283c893a711ac240496f894612844b749d187760f524e7c3fb076a0f2415e85030a5926261eb83d5004e26224e6c363070a0d324e5c25904c2003a4e4c02100891fc60c587f0879f04ec1e749c788ee12324e2c47909190ea64d183a881ff026407f49c386660c4a4e0c81701ce1f4a4dfc3b7079513c629c84f0930f261c17f49bd894a08da4ddc1b3136d26e60b9855509d607ca4dbc12902a126d6269820b008126ce08981fd01b112ae23884aa93630abc1ac830b075e0d124d7c2dd04ed0e7e1cf8542935b249424143cd876e0f324d5c45f0d4f1a9c48a448f83ca123a4d4c0230131269e0da821c934b06d40eb49a38a42157a0bac027001d049e093818902e901f6088807d013d268625080fa933f245448f84ac933b132411b499b876a0f2a297c52f0a4926661bd84a6932f0dec189409b80f2036204bc09b0006025a4cac24f05fd264e22b83d493230e34158498f85e20c4a4c6c417094d262e232826b84161064253426584ca001c1354989847e099a4c3c50d0abd26161bb82f1062926062718527079210ec17f497b85e20c62209c5550a66104a20ac55d0a7210524bcc45707ae0f54013824104cd25d61c1895a92e70de40678358928f09744a3496388d612124a1c3bf077a003a49ec2f106ad24ee22683568d9f072c36749398406129a1a7c365069d246e21484270e2913de2148056845b13dc11647218d4e120238fc6a7090903be09080ee8e3b141c242471785a21c5617480568e270edc20a434f85de0d3a387c00302811c3611e829504e11c2e01080408e130df4080435586aa246a042c0d901ba02141ab4707854600d2382c2d107411c0e1bf84a684930924123845c8e03090c13346ff884e12d237ec11700ad1bee29d86f98012024a37bc1b703ad1bd621884a68de7075c376c05505d51bae08d821c8dd3084402b44c9836a046c26442df82360b7a373c2db04f10b7e0e182de8dcb0b6c13b46e384d200340a34199859e09c20cbc199032e129a370c23d04cd1b7e23284a68dbb250c0a046db8aca0872358c01f008115960e184b48ac30b3c13c419f802a01020cdc19f0946066a2acc4b3038608922abc01f0aa3019c0204549893213e411642438486090422e4541857a140c2af423b858a08ea29ec023127108e602f82388a77008c0a04529809a1ac21e6c46107990c0e23183028603118c180448388be120a243c45f090d0bfe23182fe879f11841e743c988c20f221e5c4610795148e2a4852889f715642ab44cf8a82133a024c551009113e627d84f889af13ec26b44d189f61342290c5230a41146629185188a1b148c28645038a46140a29cc53d0a7114c629e85308a0314f428044ff8a7a13fa295c53d0a5514ce2b285328a5f159429744df8a76137a24cc5610931157e2af84988aaf155c24c455d8aba12622adc55b09311b4e0dd8213030102fe08280be87af119c1eb44b5892612d218ac46906290d6624a835886b712541ad435d892a0d721abc49506ad0f5623383d487bb119c1ee43d988ce0f621edc46707b50c6e234831a862f11a418b431388d20c4a18cc46906311236232848c891f1194247435f892a0d7a0d6c05f03591a7e23c89508d3b017c34e469980be1a6234bc05f0d2d1a5602f86948d23017c348468f80be1a3a346c05f0d191a2e02f868a8d13017c344468580be1a12341c05f0d0519fe02f867e8d0f017c343440d80be1a7a05fc07101ca02fa07cc207033903de07c84a501ed01ce2498497043e1b4c26a870b081a10bc039405d80ba062c009803a8db30454264469380be1a4a36bc04b009e0e8a36ac1bd08551b4602883a28d93006401846c7802a2602361c01912791326036844385a2015a02fc4c90d8e1b0c221805e8d8f132436184430df21c5c0ad86c7081a15c438946c78e1206ec364405f82be017a264c4c9092606d436346cf83a6015a366c1b300ad1b2e16682b28d8f125c11346c5830a0162361c4c90926125c0e182268a7f0b4c228844909261acc0de83f50855132608b84c909aa1b8c05586c6899314fc08b86e101561b12024c4c9009114fe29f86cf0d9514fe08b853f0d86058c366453f815614fc36846d383a225da29fc1630dcd10fe2ac853f087d1b4605586dc8d9f01444b246cb82ca05ac37946c9892e1bb438887088d8301dc08c809e8d7f04ac0d046bd82560502352c1c10865)) (q (ReplayFast.packedGroup 6 0x3be0d8844705aa03bc1b8857685ab0dcc077c1b1088e0b542bb80ef082a0b540778498808b007c0224499854e16ac2fa803908c20d4a16ac1b1088e03bc16a856d082a0a9c2bf82c184aa118c2af855b1452140c29182c10312285a223c379040a2892125c24b13d91106190866085ab03bc16a841594d608be0068007045d0fe61dc841f081d0b5607782a705aa118c44642d588c60a9c16a43538abe140c15f42d58abe16c42818039057d03fe16a8a2d144603fa0d8c0ef036103fe10280cf01fd0d46226835883630b34158800d02fa06c451a42d58012002c515422f849a08fc48440ef81de080c24b8447045e086c10c83f9048b0dc41b9836d0b2508be2238497040603bc1b086df048a08bc1b8835105aa080c1b9859906da164c20a84670b2a0d4c203854686a7153c27c822b038a06740d082e90d61091622380ef054e05bc24b820306c21b7c1b8824506a30dcc2cb42d586e6161a122c37306da164c20a84670b2a0edc38985370a461014172858a81df080c24b844705aa135c07786df06a624dc22c81db048a0d44524852a86a3135c1178224848b012c02982b1000e08fc02081a307aa051a077c0ef0406111c16a84d7092e0914109821b07f217e422f85cf0aee17cc0908548848b111c0778577088e03bc10182d5045e091415385cf147a17ec24c83510be61054220844508ce17d44f4841d083e0fbc2fb435189f2254a16cc1c5033903be24b820305aa111c26b80ef04360fe416c89db06a2119c49c8353126e113c37f852b8d9e015c28fc06703410d462c1857f06a216021fcc375148e1c5216cc0ef05aa080c10989db088e135c16c83f908ce24e40aa8353126e113c0ed81dd0dfe0ac411f8a6303ce17642e6814d04a223321fcc5db0baa175c2ec832104aa0fe4522856085b3080c4ed82a705b2119c49c8353126e076c0ee8a6308c6147c3098121139e268a28fc4630a3e18442f2846d064a1c7a16cc2030a560b6428fc321147d03be10182d501de10542338463054e14ac28f89e1064a0b942f0451f88c60a9c4e940ef8bfe080c16a8447045e0e94077857889af013402a81cb056206840038040845f07440ce8557034103be16a851f01de176c2ee846b0642118c38f40ef88c608bc30f84990aaa03bc48e81db03ba2654534861c845f0c840908463134503be26b84f90242080c0ff80bb01de08bc01b81c50341147e16a82a70a3e080c16cc46305b2183a28fc2d5054e147c101852b88c6186416cc55f0aba0954281852b05820b641e6451f888e0c8428f857f124a161228fc3210a3e17742eb8925876e095420389248a3f0c841538a3908d6147a51cc46313a7223430d4925879224944e944138a1a0c0a16cc139006e068a16ac16f04060a9c16a8467082a28e44ed82d9149a05e40bb816f048a0a9c2094a3985aa05e451c4a4d947a29342fb4a3994aa28e40c683d7049a29aa531c9cb07aa0f74126813f001d147e090851f090929564ca800b14d526561dd83d707aa04fc11f800e88772954158441586ea24e2209c463149a104c20a841d14a11056231855f0a1a105421d861d0c220c844ca8a6294db0be406b835894d70b341584a3988660b3436a488d84aa15021a8c25511190b6624b846508ee1b7c25a81f906a20b6216ac2a702de28e42318a290c01091612282d5056129a620f84aa888f0de4067844694cf119c49c492f876e0f2e49783ca93d30edc4f44a6585e60c4c18a823f011e003a49cc4971271298e22f841507660f52530c523079928be0078093145d297e029822494bb01e40494a5b88be118430c4a3f824228fa52cc00b000e026252bc0bb069d2956126823f07a9287e2358a1f0a6d294e1dd8a4e94a3053c1f94a4f88f20fba526c3b90829292e17789cc946f28dc2ff4a4988ee1bfa282c2ef069e141417f4a4794821bfa522c9810a89290e00381469483110425341cf839e069228fc51f0755111e1ac8447092a24e251fc22d122928f622f84630bf128ee27d85450a8d28e62fa8461145128de18f85e0946b06f42194a33852e0fca514c3b708292786235871e939f0c7c19085ea933f11cc4cf488d87f22782443c88711191fa612989ce85171fa414549c386f6270a50ec379145126d61bb8a1c8ab3046c2ac452980ce26d2032c0650a5128c624a849701bb044c06e4355822a0d52511ca23145a010a517c23f063128b60028007145705f402a82b09453033c1ad4a2789461284512c0cf06b2116c49b4a23809a013c0be800d0561288616d870c943f141c2414a1d819e28324cdc3fd0276266a270c1b302a905b61fe813b02da266c29384e0943700240018146943304a40a94a1784aa0f3250ac8df0f69284e1bd8314942324dc0c68940833f018c0cf4a0f86ea283617883589417045404d43c38786003a504c227044a080449b4a078ada04ec2bf426b86fa09aa4f0c46d076a27842414a0586961d62501c36505de0bfa48fc4a9123e12124d1c9a3075528061d784a6921305041ed49078d26129a3cec457063106be0d581af0f39241620b89d090ff05cc48947bb87060ec2144c28305121eea145c28b120a0a3c483428b85160a3448547e985020a1c1428908873f0e7c2a3427d8f9609f43e146c58d8a1a3a039c0730d311eb61dd83d687ef1eb43cd43f387ee112c1f947e3850a) (ReplayFast.packedGroup 6 0x7ec079837d0b0e150422d844f03b60c54048848f03d2299447c8a2b0b77033c1ae45418a82161c0fd85b901e60df41d8811b05c60e8a2dcc0f3040a0bc4067866f001a0df44da899106b9161e0fd80f3066a18122b4c04d009608922a0c21b01e60864171871486cb0d9c4f041fb83f60d9229cc1e5091907ee0ee80f306fa08140fd849887530e3c4b943658752033c10285fd06ca17ba1d4c0f3040a0df41d442ef85de19321a9c37f062903ce1a980f30bfd12fe4a7823681e703cc4f6836d097e03ca1e1c3c1078514de23780fe8a4711ac2b440ff876e03fa28ec4050bc5146619085b881ff101c07f451184aa0b0450b450b8842276c282c4c9086512fe23086a681e703cc3024473867a277a17fc1e5138d03ce2ff80f30c02142c17f85fd08c21c7217fc50b08e6118417f8505143a0db41c184be8a170bfc303446383ba19ba209c3850b75103e1db841082db05340b643e9829a0fa21d4c51d0cdd0d8e4f3840e85ff084c17f835381e6180217fc36d05fe1744230899485ff0d8c17f83530b9a11842f185df136a28941c183a886a711842f082530556150215ec2ab05790bfe1b182fd01e614441a982ff0ba6104c31f42ff86d60bfc2f3435386a6174c2f1841386d6118c4ca435384aa0dac191835286cb0aac12a8a0306ca142c05d8539082624da1b1c51906c6277c19b85110be114661b182fd0bfa144610280cf06f21464288897306ba19bc1cb81dd130d0d8e079836313be0cdc2f7436393be0c741b182550c010d8e1b183528a2f092413c451588c224ba288c005001225ba24cc0fb01fa007404c4471838227ba1d9c3d5004e0502079c20501e60de424b898107650fe6490848481e703cc10980f30766277c18e8417131a126410284710c120fe42f94471876603cc4c6849908e217ba287c05305d511c64ef831d08c611c429185d288e3277c1778463063a105c10283530aaa093c288850f08e10fe6155846306a61554127851114ae11c2040c08101390c0622f89e081e717f4079898d09320fe410285f308c60bbc4a440f386020a7c5118205092e1b2c4c0851701e601f415588a11086029443b43f98a2a0c021a4c34907f10ea609183a88a2b263410285370bca17cc3048251146e0aac28a83648a6f12642fe853705fe0aac4af85868a6f17b41c282ab0a6e257c2f449a1867a12424c3c2b1000e25be04c80fa92ab094418f89551405145605d85168a1314542848a0292bf105c23c890512be1eb228cc0cf06f2081428c495f804e25e44d181408dbb009c2afc95f04cd1476002800913a5146622d82f90cde00144e94517946a105c23883d7004e1b72289c04f07410ece1808379130d0e9e16b82b0869f01344b743018bfa181418085ff131a12642f7820505560c841a785150a2e144c28485390a3a280c12789ff0766112c207841d096a0e0c1d3434f882e0d3c05d8471049e0d4a180c98d147a17fc24c89a106420c0422c8353049e27fa180c98d147a268424c855f0a1a146418049a18e3a17ea4a4c55f0a3227a405d8417147211c40ed81dd13950f661dd83d88ac3105c3d6449986e2126217fc2ef05560c7c128856105fd250620b83dc924725242424301840a0bbc4918353060202ec1278089146a25044d083da92470bbc4914651800a0034133464584a2191224cc36d06ce194221cc439093128e651a894107ad18ce200863289a30c842684633881618ca32ac3bf028118d632a832b0c6928d622c83bf0cdd274e04c89d2945f071c1154a278bd6184c18f85f88a0b03bc08d8a2701dd0d961b28504939f28bc4e7832f0c9928be32484d10cc528b623585dc94570aac3054a2986860c4a513c2d70741289619685e09447181c50fc3850bf927b619785fe93d3248c30449d3840a03ea31bc3310c6d27360ed81dd001d26b611f82b08e3b0aac38e49a388ce125c0ed83bf08b926561968522931b0dfc4c3c20508ce125c4c64981882e1b7a4a9c44d060e2542287c0bb124511c61ea850f07b90d261ff85471476150c48e834908e124fe1fa83f112730b74138471d86c615542888385139a10e425f412f825e05022b4c71d0ad1249e20c8938924b105c21dc2cd087524260d984328cdb0d9c1b6866c919b0e1433140ef81de1b2a446c3670c111c8620c83d48cdf24fc49b46698cd215f62be83690c1119a61b1836f0af519861b683670cdd18ae1b683670c55177623686688b63117c39043f987fe287c1fc4415882e1052077c0ef136a0bc41bb8a6d059a0ac40068007145d169e1b9836d0b49168e1b683730b4516661b683730b4d165e1b683730af916561b9857e8b270ddc178858b804e008c18c4569870a15a44ad422f882e08ba2b3c41f07f2159c25545878be217ec2f985f7070a14da25ec4bd090515264d689d48a6f0fe42b38471883e11c4254435385de126215fc255130103fe09d892681df1b2c077841901fe0afc2d5857706e600e420b85f508c20a9c1a9441382de1c4a160c4130a590afe077841901fe105c1538549058215fc01c83710a6e140415f45498a9203ba2b0c50b0a020af22a4c4190b5903fe25080ff144d14de23183710ab90b061b882c08a570c8430845238246268a287c4591281135e19e895089a30c9431b449988c6261a05cc50f09a202e216ac61f083e18720d8c4770969))) (q (q (ReplayFast.packedGroup 6 0x12b421a86370bb619b430f861307f2182a1a4c8c903af119c20b811103ae0b5418e85670ad613d41a484150c3e0e7c255456b8692076c16a439f85e22614078835c8693181c2b382d5063a075c088841708ce0e7c27a834905e226144c780f104b61adc5074349882e04440eb82d5063a159c1a482e307620e0c4ad856b09f208ac0e284330da210aa27ac0f509ea114c4cb434988be17642e983490b990e7e2b382d5063a075c2dc87bb073d16e63198325080218e22b3c6050c6e0b5227ac6f70c7d13ce46f877311c21cea16ac111082e119c16a84ad840a087a255c60b0c3a0aac2b340598d22016433f4205892e081407a436586e216aa16ac6f306ca241416a86a7086a187c22f88430a8a16e21b2c2d50de6075c20b84ab0c3e0d94178831907aa0f74048865489570b54379861f06ca1a9c21a436588be19842ee871e85ab1bcc08882d5120a1a9c1b284358c8e1e8a1b2c3650bb6182c336861307f31eac1c284f509e613ec48e843509590d964b1854f09f218ac51789630a86247431a895a85ab04441b285db0f5613cc48e861d05aa12aa1b2c3f90de604440eb865f06c90fe630286f30222258c2a1891d0d4e0d944ba87a286cb18ac1b289630a9e13e4517436588be0fe41b285c08c57117c31589e08fe3238c3f888ae8de72324379841710a91836348860d0d15252600c80328de704443794921845e0ac2347c0550d1d232620b89050dba1eb237bc01b0065143e025850e83af075c1be837f082e1bdc36e890510ab1964374c6e908651bde46481d7007e105c3d6837d06fe215437486588bab01444b841d78dee1c3c1bf88c902220de401f81d7009617520ebc37f06f21c3c0eb80510ba91bce03686f28def0dfc464811106fa00fc20b87ad10aa1ba437b48c986fa03ca3bdc41707ad1a3e02781d6822300fc20b811106fa1dea088c03f0222105c1bf877a80b325dc02c81870d1d1dee233820911910446104803f082e119c3bd8111094e24840e889829243082407e81010d7214ea1d9c459025a0eca088c77b041200fc20b89210222074409e84cd034104464e781108ddb0134376492f82260382088c77b0e1e26a43bd870f12420de401f80f701c2012c08886c9068a14fa387c0090e1d24861cd80f2923f009c1ea477b841200fc20b84670ef62326253882381fa1a8c08044d189a218ca3bdc03f0ef6215420b87ad0dd20de41eb83dd0cb20ef44a281cd04ce208c215485586f2105c1eb83dd08660ef44a2806d05d6099c411c053004a123a3bdc417007e08242dd80f28a7f14fc41187430156201a2ddc1d1034914fe032875b01622152032c0a5014e1dea01fc03f00ca07ac4fe88c8873707ac4fe4065807e08244f5841708ce247c1bf84a708a216ec3d683db004201943458209046a1a44306819d09720e6c29f406593fa0194021491f882e16ec4a080210d8b099c1de83d68c1b052c36245bb807e08244f5841708ce16ec07a81eb0d2516ee01f8417122e00f40e8865889c7138c2dd860c922f007c26948cd85e628a232fc2f114510316466865e807f031410f88c9007e105c1ea83dd08b20ef41df818f03fe032c00749158f6a23940af88ce9193125c20b8467040a03d407948a189a6007c1ee45c1883e170243bc1c3085518561b686148f5728bc2d9460984fe1f1a066c37905f2033430486b7874e0d72304c37906b2033400742ef85de197a0c9c0c906b10316010841708ce18243d687ab06fa1c74105803d027a064c0cb887708661adc12d8425001e015c04780c490ef119c1058197128a25fc24c48438cc213ea3d5c71d0c12105c3d6803d027a1eac21182ea8f570bac02a82cf14a118362fd8a030c19161e2c3878313e6229a31bc32f0c6d1e8e17884048c13182438e44138826267a3ccc45f145a1c7a38ec02109a51ba6026804f085518d620985ae8b0f18d42c346a7859a26b2323c29f05e2191a338c2d105d518263048193007a082c20b84670ce2196233ec67d119205ac3cc467d82c2058c3d5467983820542338c0f512ba10ca32cc2eb05a610ca1fcc46b07f1191e14f837906ba0324382464388d6247a31fc1ef0d2518260108608818b031407d463582ca05643c846098416105c23383d708a20ef44fc45ed853a17960f284908bc71ee4473815f11a1175607089a901ed173e1bf82f3001e023c18a450d8a1a191c201867c8a1b18cc2868a03080219c2286c50d0a9a16e630a89170bd90c7e18f85b90c6916ee2fd82510bd90c7e3238659063e19e22dcc3250642190a2c3c8c313e61e8a2a0c1df048514760128098836f06dc46181630f45123e07080f6880b0de41ab43a988fa1172193c5d50b9a174c2e7838512a906de0b0816b0f2103d61be84a6818f082c06380f500ae06dc0d041fb841e1ba20f4c2f70561076e32683270c75033e06781fb03d203cc20281da83d3033c2c381db81e60df41d882e305d2046c1078056819f07a40fd80f306fa116c06783150122076c189834f04d208fc2dd848e869f0b9407940cf83d2116c0ed81fb08d203cc1be8205092e0ccc253848f01e6033c4da83a902360d3c11241e983f607a40ed44058666178448a85450a4e10120f4c5b908fe14740f4840711fd14760798333091f101c2474405876e1012247c46f090215142938461076e1c7c1b3851c83b7) (ReplayFast.packedGroup 6 0x212038c0710156023605687a8810b00ac38780758f1202b43a6407190d61d4c142886880df00941e986e280930dec000830f0d820ec2008c20901f90006017837b000202cc008866d076100461d683070002016c01780ed006e00fc00883a50452029403a80c306f601243ae84f30212049426d84b7098600ec03787490d4e01c43a8811303fa0212038c187046a0442037c75d017601c427b8a0480930ccc35a83070002016c01780ed00220e9411480a500ea030c03e84f700de041409284db09b212dc2618071017e00ec08c808d0091046615487cd05921f12046c18303e2069c0b8808d0f420d2c3cf408d82f6002404e406f80b600bc03e800100ea00440768229074a0bf43b58109024a1374267808d00de0272061c37b066a0ec430480b30eb501d60588001805e03b401b803f000201d41bd80c301560eb408c80b7100d01d603a837b01870ec4199858c8003016c0178037007e03b4114824f074a000403e8355063a0cd41d680c30da2049415d84dd09b21d14350851b05920e2c2cf838708d60d1c24282af0a961d0427f823b07fe0a4215dc0c3050e01f4107c0ab1015030e03e827b0d6a1cfc060c0ab1005000613d86b500b600bc01b803f01da08a41bd83a5041e041409284d90a36000439f80c10762283c41e831d066a0abc41c82c5071103061d680b710750006114805b01da0e94017820f020a049426d84c3096e16840008075875a046432f40018d02283c3a282af0e820d2c06080c3000201d415d89b900751686114805b01da0e941bd802f041e041409284d90a36136c25b8037007e0a1436283b1141e0cd415780ab0de6045c2d0809f00de0302379c1051012201416483888d8b0a1401783ad0cdb046429f465f8e86195605687308b431684143874506961d022d0c8490696211208cc37b075a046418a82f5013d0e261a582bb0b420c041c4420f84f61ad432f40ed8cda03b413d820f0d6a039c07586c50ca91b46084810710111b16075807d04f61ad40558803050e202a336c20f005e038c07380eb06f61ccc33683548cff0d1c06d466d875a038c08982e305d21a9c0fd808486ab0dec1aa420f86f60c3c1d8811b0cda083c38b466d86f60c3c1d880e3141600bc07380a10b51198611986f48cbf1ccc32ac811050e20521aac3b106aa0c52322ca310d0d03b6076830f004a038c0178a5d004a1912323c2930d69191607380e3012601dc2d4c5a9016e02b43a445a98ed202ac42540ed81d600bc1bd84690d06191c50983330b52191c5098333063a191407689aa8c8f00bc07580e701c60dec18383b106aa1ccc05b88128c8b03ac07380e3005e0dec323833507620c5430483550c89191e20c80390b6d18e600186388b5324c401c85a88c13046405141118c12044439c46458ff602ac399463f804e003c12d81488c73002c1344541801a002c2a0463580d61c1a0dcc1310372053a319c965003201340164017802e026207cc41901f118ae1ba838f06b1187e0e081548c2707044db45db88420fba0a4c027029112ae1bd84aa849b115c1ac835d049a0e9a181c4950bb502e605c83028c170bcc18943e7883227721f1c3e707c623d2221c11b088501c603881050181182605880ab0ffd17761bb8a0c8bb70de436f45d98156217a2e9c419126512c622684b112e5173643888950f6d17061bf894c8b7309744ff456b814e24420f0c1d903c1159e20c81d1086515963ce83da8ab7105c28ec25d13a114362498726863f106c18f450986ee263a27bc29d136113d610280f289c70d9c2ad4095804a251404a44d1878209c225ec4770ac912b61d8837b06fa025a255c333076110d60128266845b08b424143f9884e13da1f6c217042a015a0e7c03d039d0d26010802501ed0d1614587bf0c121f3a031c06300850c9e1b6888c83af0ef412d83d483471b141ee4111816202943a940c787da117201fc2090e1100ce0d181d70416044401f841708ce0c9c1fc813f03de031c07a80330d25031e0eb803f0416068c19383f9027a031c09f837f11990c9e0eb820b018e105c01f837f04b60c7c131800f011e040218fc3bf027a0f5a0d1c0c706fe12b2063c1d7082e068c3d6813d027e0eec482820b022200fc23381ef00661a4c253820b006607bc34980f5128a1474133823d06f2138c105869301ea031c2b48658818f082c0e9818d0ac60fd41f9844f0846031c50841a3822207bc0eb820b007e105c23381a3063e0d2409f8033120d0c7e0d184ac8567040407e80791351068e08881ef03ae082c01f841706c20de41be8345034612ac09e84f5086a0714159848f144e0c7c235832709a212f2247c8f90fee0ae447742b3856a0acc00589a9091d13d6255813d0416105c4a2851d09c7123c21a81d305d512ae1058348891f014c24741a386fa105c42a81d709c604fc09e81a30416105c1ea83bd0955138e4a081a383ae0df41a2811103de00fc20b81a3027e00cc42a89bb139e233c3da816311fd068e4a2851d0416068c0fe80f68693105c1a444ad83ae105c533434986920efc3bd44ab939a003c0658a10863f0c7c2718545090a121c236850d0c8a18ca21ac1a1082b1bb40c043f9882e068c0d283db03960efc0c0439f917e1f3c0ad88da8693068c0d281cb03010b562848a4a83af075c4828349082e0b5408884670d4e)) (q (ReplayFast.packedGroup 6 0x2f61c280bd0b35115622c844f08aa116c1fa847106a91b360a6879a86370dfc18d45bd8896113419b89468a570efc09483d68a3314642de43138236276410f40e581ca0c4a074c52b04a217d2072c0e901d603943ef46c5944617fa0c2c1850fd50be625a822685e70bcc18c400f85f20bdc00746c188ae1b0203dc30900f5198e17c80868c7704ec2da45fb81ee04041bc892e8793106c2fd831f13950b061b8825505820f22196c6370c760cb433146c3889e11641f845838416160a2f1c69b0bc517ee36183d487d30fa42fd46c3928604fc1ee45c5811617122fcc583011617e2360c0870785175e412856b10ad0f1604183c501b115fe30781218afe04842eb46b583ce06da27fc0df06b9049624b8124819b002406641cf8412073a067c3c7019d111622284fe80b3260c02c40f983a203e2194c41906511aae1bb893c8d430a8c4eb469b80ce1c2a20ac12b0829033600180cc8c1b127c411451186e21442032c0a900c916ee24b860c8653081c2dd41db8652076a123c23d048e0c62340c02312b100960498097004a14222a8c233094d13fe225845908a213fa27bc091011e0f0a21cc55113b50dae1b5843909ed19d620c81708cdb05444dd83bf07ad198621985630cbf191c1f9464d872e1bfa0c3c41903a2061c2dd464988f2294c4f887ad03822592318c20913390afe1b882be8c4f117c51d461f86fa0ec2305c467121d182620c89308bef0cd41d845f185c6179e17483ec83bf11a44cc407f80fe077a2f1c1a50336080c06145db867e0b941a0432986620ca43184249852209222ecc1bf02a90266012830f128a02622d5c88910c602ac3c845a9826a19e22d0c46f0b1b117c35541878286051c20c86be81bf036406f811506ad00de01b81870fe115be12482708aa306fc375452b8bce13c612a85de8823160404585f683e7104427881f28967081c259451b80f2036a00ec01d0aa113fe124827487230e440c944f7864216c21e4c2550791137e00580070125133e2f8808b0af50c8e1918329065e19220f0c52b03c10c8e33183230c99130650a84c1100202d43aa44c1815e02a439d407180e2130218bc25d062e131e22b89fe898b0dfc18a829d01d912ce20c811887d7101c33a429b822603da0d4c3210c4d05763ed81a902ba05ac39141a98fae1f6c0ae872302c605a43ea85630fa50576035829b0fba05740d483eb05370a6c3ea84c7098a1f5a14dc29b0fb6138450c84ce85370a6c20e83f312ce107414d83f30fb61364035815d0966133a26ec2d1075a0e721f5c1c30fb9031e1f580c689b301ac01a415d89b21f5426e87230fb6137c0ae87d689bf1f6c26c81610fa913763ed84d902c61f5226dc297011913660258051029e0014094802d0e461f4c0b487da89670b8436643a182360b4c25983ad074105d61218174899f1f4c0b387d6898f05843ed44c58fb605760ae86c30fa5130e16886fe8983224c3b980af10a112de05780b5016e1ff223ac56d011616aa0c9c37903250b7616e827887ff0ffc45c88d102b61ee21ffc3ff02c605743c143ff914e05a43c841ff822607fa009c01307fe1cac0b0872887ff058c0b587ec80271fd4009872e836f06dc2f143f7910e27dc3be43e9811616121e9c3b302850e1e31a812685fb20c417e874702be20ba041c08301b10bf61c381610e6d049e09383e905fa0f4c09383e905fa1e021f4c12702ce05a40ae878e87a705843bf43a585a2143c1d0406980d200d2149c29307a90e2e22f892a8713115c22685da86c709744c989c2869b0aac1b1834c870f058c0b5882a86ab113c22c83ee858700e4161431393822032074c7e510f603a440b42fd82c605ac0b488a485b303a43f3405b8ec6016a165c41708650b2620c820303410aee1ba835c855311e41d689508523003400581de850b106436f427786e613ea11dc493094d08b61b784fa8457183c09d85ae83ef0ca42f741f188de08b20f0c32f0ca507262128432834f05cc0fb418b88ea0fa20c0c61f09c210ca0bdc913045605bc16c417188d2082c3814159837e27ba0a4c4170a15049e09383f70f15049e093815f02b622ca093c8ad02ca232a092c49f09360674306411988d212541bb84a6821f13240d84109894212940d0406386fe182a00ac01500c5040e012831281db0dfc18c40e781d603943f040c3837a060205fc475029a0782046c2cf04ed021603788b911ce0564468406f80de059c0ae88c280df22c40b088a680bb0cd44a8405b80b61f62024c0490fa9016e40f80e71021012640780e71031011e09d861880770064097401382be1fba000c22906f60e94234805b005e03b4000830f00921a6c03880130412129c01d8075046a021402e818b098a131c26f810f024a011c0e4403b804a10641e98149001a278a009c02f00020c3c024869b06f603b411483a508d201bc0c189310836004c29e80748027016c009803b0982131416584df024a040c0238105020e16a403c809b03e2049c04680b703fa219a046c9b30ea101c648680b7015621ba037c06f01da0b942ba406f805e0004187804906f603b4234827b00e21ad40374085810a02dc055886a810b02343a940718d361982037c07104f60ec41d2808500de01d40c5856e80eb01d405b85d8810b009402d822913ba282c04985a9020a049426d84c300ba) (ReplayFast.packedGroup 6 0x21e20f0c63d064a193a0e4c3690b4106de19f88fe82f3086c10c805681cf0ccc27540d180961caa063c2d105a60be2037c06f0d62031c0fa80e708fe0e6c35882e700de031c073841908fe079c06881810cca0f242dc8003089600b40db8121885e132425a40d1843e048435882e100de039c06881c907921992068c0e704061ac4173847f03ce01bc17282e1018e106431786d502f205dc318864b0e920f242dc825d0a9a0344126802d05e60a7c05086c50b99048635882e500de031c09081c5075604ce12e8940824301bc073841902421c4c2f18664824301bc51686b105ca039c20c81a50d36250409040c988d2106424b8205081d01be073850b08fe1ccc35882e5018e039c24b8681081e039c35882e1018e11fc0f3806f039610bc36782d901920a64361830107fd01be10182e70832147431781b902f201bc0a38019036d01be20c82e700de18ba064c1b9029e04cc0ff40c781ce11fc1cd80e701920c7c35883c905ca11fc0f380c702a6000c17381e1005a0cfc3da8163119d07260ee8300818f072418f846708320eec4828561052600bc22a8919052e10bc06381b6852f106433040c981ce11fc1cd80c90cc9035620c843281931ac417082e501ce142c06486cf085e110406a85630d860c0410f40d581ce142c23f81e70d62087c16c829705321ed40b488b68193039c28586b10716035420e842506260de406483830c850c4e073838b0d620354358841d01ce142c17286c50c85035617284410832082c23f81e7062603543188317028e04a451988e502d61ed218bc20b0ced0c4e0ce806f837201ba06ac2990c660fca007c0d5001d0c06367818d03fd0b661aa83f3037207fa130c5c710fe16b20fac3c10cc9039e35880e708fe07d413084170b72097418b83bf128207b4189830d05461c3c0d4c09d09e5039e35882e50352194c0f089aa8093012407382d910f907d60fa85c30d61091617383ec83eb1ac417286b1048a09841e083010c2a06a40fa87988783105c1a7c37f0b7209742a684570cae250a180c6b105ca06a40f081a90ca60c02130c1a90cc9091612282e50d61091612286b1069e0c5c18e8261035216643cc434f84c206a433d4261848a06a43588261063a199418bc5b904ba0c5c1df853b1281098613086b1048a09744a085b9077e0d3c1b08300869f105c189c54d028109862d18300848b09840d482450f310bde06b846284c306a40f041f588020c8431441c988a21a4c01789fe838f00bc4a041a98d621d140d481c7069e170c210847b087213141f841c78d620b944f6874501e61ac40d4855b0dae071c0e4836d07d5072623784850a8a13b42a181f5122605cc20941c7880e188a0d4c6b105ca06a40c9c36d06e217ca064c64b01920bdc0c941a98d620b940e4874501e61ac40d4814908f6108421c8313043a0fc41f981b507821104519892d08fe079c48a41a9839209840d481c70a310986180860683931ac42e1871f120a105c13085610e8a03cc4b482e103920504295865f083a1cac303845f0aaa247423786c50951170e10b874c8827104c20385c28e9b085432547458d621d242ad838a8aef0dc41b98576871711bc35885790e8a17bc19082e50bfd071e0e3838a8e93101c300474588be121413b85448c5f18bc0ce474387da21da39dc50d0065147e28f86588e731ca44c2473383d627f410f473191e60a1c3da462386da188a373c92f01920e3c36d46bb8e3a00fa358c40b0bc11a0635d89fc85bb0b7437384b48cef007c01181008ce70eec4f8823d127d129e1be894c846308c4253454d8006098c2a681d708ce0f5422b845108961a022f1c31f0bc60f7232bc08f01d9194e1b683710ca51006200867682a3054433c89088ca7100432946298802195a0d4c1a90c510e9e1d380ee8c5f1ac40d0454d87ba0f5c1318942876711641d983d684af095c2e7400f801e0d7a290c375094d0eae22f85a3080e1004495862e82430eac2d181208757101c1978672824312142a68521080e19cc09083aa828b003400381448cf7101c33d4665880e100433242d78bba0b5c394467b880219ea2d1c4070b4519ce20086728e5708241bc80c90e55078620081e08e5f0c5414e83188e5725b4008472985e20ddc391c4ff00f20d720e4c94f0392015a38fc47f06461b5a289c04b0a25061e10381868daf0c0436b470988d21254178845c898b115c27b84c48c871c2417284410c860fac30a89228c970b84173805688831104203864a8883101c2204713894610ca384c46b0daf101c33344d18dae0b7a16dc3f307e20b6c268459184ee138c2c8410382060c52340c68106311b8e1ba86e28e0f023c179453583d623fa223c543123a151429a89570706111c50e816f054e1c4a318c4a1086513ae0f5863083eb24742758957070607d405d85dc8c6318c430f45c18c720bca1ccc39902261772299c39d0db5149623485c0881f19d407940af8a4a14cc207407580ea1c1c44180af10991c1e03a876c84d3150413444ef94c213ba381c07d01f515be148856e8a17106428541e9871e18ac0f4835a85ef0d6c17b8a6a8dff24ec37546f383ba024a012c0d700491bae1c784b48dc70e3c1d846d1841208da11dc46906f608ea2cdc37712f514a602e8335089a284a075c3f701d6004a0b8c41b02e111c607d852901ed)))) (q (q (q (ReplayFast.packedGroup 6 0x821afc043012107d60fa827f051a1dda17ec56f04e10136026804b043900b604e80a30006012c01640658a7e12dc17e806501661d2a17ec4b70caa1cd20fac899050e1dd2087c42f021d02d649a8670815307d405480b50ebd036628780d90e0a0d7a0bec17d01b619ba088c11102b60bf41fb816b02c202943a7437188360efc09e83da86cb175434783a286a30bc424a84690b2604ba193c6b90931091e26f824684af0454382405180a2014c215406384ae018a159c449148107260068a42832f065c159404388fe0c9c0e881c900850c9e1e380bb828602ea021c06f0af20dcc0e781390085073e05d809081930ddc06441a78926149207fc5bd0915006e01686c70032006c3778495000e0ad437882b90d51039e51883c481a3040403c892e8177039c03780ff017610640e7821707f2159a05dc37101ce01bc07f80bb01a20c9c11b40d1884e082423f80d106c902ee1b8806f01760c9c2d040bb81ce01bc07f837106f2085c079820908fe02ec1cb8364817701bc1a880bb034d0d461a884b486e317c4073436583d612fa07fc68108de0d9422f848301fe151413b856c86cb03d430040e78d02039a0e4c1eb0da1010e021858c81cf01bc07a80e706ca072429b85b4839303d4073836508d603fc073846b039216ba1b2c61b08d6072430740e781ce11fc1b2863b03d622e21b2c0e701ea186a073c36508fe039c1b8846b01ea03fc1e5437188fe0fac073c0e703d61b440348693086214921b2c0f50a8e1514293836506e20f3c12a85ee86e3189c1b885f486cb0d9431343f1807216121f5c62706e615b21e5c5950c4d092e148824a878308241a241ed841607b211fc9430e11078e053885281af0ddc06b81e281db0b940ed408f88ae023c07641b78e722614284823f0135039632880e4834f11bc241858d0a8a13b41b685af034e172207ac1b70122082423f80f506fe04cc39d42bf85a61b5207ac06f036e024410480f50326168207ac41708ce03d4228877a836f06dc2bb823788de07fa0dbc133036e08dc2b0806f078211b42cb858c846f117c0db806f090e15142cb84fa836f04cc1bd8091036e081c20d860b08a20f5a0dbc1b700d215840db847f09c207ac1ff41b78ac20244037847f03d606dc4e482bf0ff106de048847f03d606dc07281530b0d06de37b89d7036e08da1e0c5e9065618421d4c4a503490c1e18383a88757058c463438b85ca275a084c557021102be05789be834f07640d340bf89f613a405f41bb883201340e581bb0c5d0e0e22c86c086d700e42df4369910a2184055878a80db01b417540218202008407d435581a6198a088c11110361dc4053884e8667117c2d8848106e215142838590808710dc19240218042010a091c33306d2048c2d2413786aa04dc337817d0a350d5649b83550a350da6199858882fb01440be835486c70aac3204355822624da107c34103320a220adc20f02b61d1a070c2e90d91010e0808043009603821a6c05514bd0d1624a89f48667047c08e862c865f1254290432588c20f2a145c0b7112d05fe14f80c511f9041e3dc8897015621ca062c0c50cd5041608281070d0e05fc34241f5908e07d43e74095861e0252024c0490e49083e2eb80b1041d0a261a2828b051209f2075c0eb05f90c8644d87c3015621d20adc56b0ebd039620b83bf07b50126072815b00910bb617688fe862f0dec49843019272197a13ec28b04f90bb63f187b8857f000444b42618dca26bc0d841e986ea07a20fbc0550d5907c647b88d307ca24020f6c49506f2182a0bdc37302f5078e17880c9047e0d720efc92103d2101422686e683170ee420f818a83930db42c641b7894a128c2b2417b86ce15ea064c2f10d6e1772048c0c903ee0242064c0910662178404880c9065e05ec2e8806f036e072418e825d098e265a0e4c46f063a01bc31b862104ba03cc2c685090af905ee04883310bc201bc048831d03be11bc2418543123a151422f84ab0706255c0bd866709f60d9c1c7865a82f711bc22f854902f6093c21e8509125217f2064c09103ee077c048833101920c740e485e108360d8a0e4c06f08de18042a4824f0a1215e40e485fc83bf27b404840c9812203240fb41b788de120c2a184e703b2078c05681f08193032417c821e82f7120c2a2845f076e152421f824f05da270a09fc9eb13ae0402048c09100de077a048c47f02f601bc0f6813f08ce105c102809108ce1c6c135413f82f604fc20b846709ea0246037846f090215142768260811f02440478942827f11fc0bd813f00de11fc0f681b6827f082c1bf873b02660f2412e831f027e1c1a0bdc60100de05ec0efc46f0902151422f82770af105ee037846f090215140bd82bf0bdd05ee037846f0902151429389d5049e13b423f81ed02f60c041bf820b0832077a0bdc06f0ba211bc240854509da0c0423784810a8a149c4df81390a9e13e4276820b083205ec17c8543123a17fc2e3860712ae111c50f41df83be114c34983191386275a189c2810f710afe03782be8613211c3e780b111450c06067826085f3124c33a4241892e103a03dc24100f5033600580cc85e7127430642d986420daa0d9c1b30cd900de0e2803685af0d9c1a6429981421c0a14bc41903bd026e39482b100a6026c16b424388ba090c184843483ff01bc2c641f5814e) (ReplayFast.packedGroup 6 0x18ac1c882cd01e20acc15880010be208740da81bf083205140f8408d8dd60b4c0e1807780ee044c38a40778dd60b4c0f44025913e226c140877c8043082418d80210d7603ca003c1b912ce0672000c2e50002105c03f892506ea01dc23380250016001c0eb84ff0346249c4b04025800224941ba841700fe0d5c1d682e9011a0e3413882bb00fa00942f08289086a0192046c6c9038d009603b800106ea105c03f892506ae0eb415d81b7004a0c5203bc467082e01dc000832f041207b417282e30066248403f8405075a179203fc2f112f101de20b8001019a119c197820903da08141ba838f05c6077a028c1fb01210006028800100fe1dec046826d012a01dc1bd85f6812b11e44b389f080ef105c03b82e50ca2054405b82af012a023407080fd0bc20a1c3a0873707ca05ea05bc2e5000201dc20b865101820544172800100ee014407082af128a04740b480c1012a02342f082870ca205741f283e113f602da0b4c089093a127c4bf823901f6133a0aec2e5000201dc20b807f05520304328877b08220df44c58140812b01dc00080e105ca03f42948094823b251404e4095928a02740ad408d8002038417280950182023407e889f0f9602c441f40c1882e1a7c19a81fc812b01fc000877b00ee0b9404a847912ce19ca04ac00105ca014407e8529018204741d8837d012904761728417011a038434b84671402105c03f82a908ce0b9400080e1011a1a5c07e8529018201dc08e848904ce15041008538823b038444780b10f6103f603b82e500a2026425640c181c20004172808d00ee14a439f881f128a0274060407f80ee0004172894b128a027403f409582ba100c208407f80fe01dc000894b05ca0ef421a83bb088a0f441df80e1082e056c04a80fd023a05ec1f2816882f70aac32e416982a21cda08ec41702d2058c0a8882681fb1cfc060881e812b03841dd82e5088a025407e8777014a1d5a07ec0b103c5025617280e1000201dc1e8894b077a10d40ad80950162029c0b4884c812b105c17280e100020efc1dd807712960ef421a815b012a0f941f080b7014a05443b740b78ec219e43a7409580020b9422580771296119c22884590e0225141dd841708220814497834880ff00041728077129625141de843507760f441df82af01c2105c04e815b00fe058c0b48151115101fe3bc8741014a1d6203bc41708ce00041ea844b091a254422883af0462105c000804583e60f52000c04501c20b940288417087600041be873b0412082c1d881ef012a1ecc448807f0156026443683dd07aa01dc0118942812b1cec105841706c601fc04c83d5077a023c107407f89e601f423880f706922282000c0451456000201cc287106d000620b843b008a0b9400085f903b603f2000c0e1082e10ec04a87790f661a6403f82e9008a0b94233837b03ae15340cc80410f8a1cb401c827f0f7a00040f740398b1e047401c8625062e16da04ac07f082e10ec02282e5012a02dc0eb8199113a041e14385e0816f025c2fc8820812b0144172804500fe105c21d80b1016e17ac146828701fa0dec0eb83b10332240c04a883881fb025c1a0884080ff07ac070841708760b9402887b9112e23ec083828b016223fc41a809900fe01dc1ee83d5011e26a203fc097003a0dec3fc83b101320ae44784045808a0e6c048404585c6024417483ed01ea0b9401982c7008a28b404882e501c201bc20680f500a2056c03f80fd07620c241b0862703c103f6019806f063a0cca03fc41708ce0dec13583b113ba0f5403f8306808b03d41728033008a01bc028890506ca0dec1d8809901fa1c3c0f5809d112e029443940fd80de05ec07e4365882e0eec154890501ea0b942af42c780461bea154c91f07ad038617280e1038d01460288417023613f41c986cf123610ca028c2c705520e8c20b82c700a20e541cb405186ca13f40288432858f0b1c30243a38746105c28243a38be21342163c091058e0e4c2f3439789ba277a0bdc17b0c4d0d4e106872685ef002417b411783ce045a196c63b0c3507c60f38586822f045c0f8861c858f0b4416342c1829a045a05cc0b9058205a4288426b88ae0f4418c41fd93a21eb432480270dc107ce225853882e70ee420f817283b304ec2d641c383861baa0b9c17303b207ca0b2c1270b5207f413587d102ca2302135c16b02ce1e320fec8ed0f5e05a445a41f187c607c20cfc1fd099900560cf826b0029045e44481170f220cb441680b3119e0a8c1a98034865b045c3c8835309c9045e01485ab022e00a4196435380d61e44444804b065b16ac058897d105904160828688864f084c2b382d310ed0bd60bb81a0835f0df410483290cee061a0cbca1b0cee065c1938146832f065c0a1415d8aea022c2ef408788ae1164043410d800a1be2039c347053d017e33b8140808f011c2d94031868616e419f400d800e002c00684970926125402f803102ba1a342b8869900e6087c4b581f7099a24bc3488229035e04944b081830aa6070c16f86fd0d3a043403082c50975057624d86af0d4a053a018c493092e25a4018412d877611e449f896500aa07041388a5282030cb42dc832281fb05741f885b480ff04b403f407980f203f43e581610f2903f60b5815f11b101e647487a702c6231200bc10101fa01e400b402186fe26141a9831b05ea)) (q (ReplayFast.packedGroup 6 0xc7c0a78721016a108432f40b58836071c18f814f011e0bfc05a40c3943202d60f38091027502a62338381124d026e31780c3000a0104032408f811e06d41cd409383d626f2047c08f083627f42b382d310ee0eec149864903d5023e1098149011e000423385d30836124c29285c30126026c09e815681370ca434d8180811f085410b864b0426023c000841b0129024e0e8810901f1023e266871101c9021e23f8237000217fc0c9836f0b0201ec07e404d85f201ea024c203092e02a4142403b938e00740d181e4805b0bfc0f3401f863a277c0a6401d803e01ec000801d08ee254414e8472803b013401682e1003e0524139803b010e000403d804900de1874191801d07c20f9446e8797085e0512024c3230a6900b603d802d0002273c19d804900de17aa024c01f0076021c03d8048805b052403d800104f611cc4e7833b03d600b447f40498dba0e7a016c06f0806187200fc149082e0f744b083d508960b7401d807b0002023c20b83d5089601ec02480010136130c23383dd08ae07843878943003e02d401682190076021c10d864b012502d6079829b0a65026e20b83dd07aa1c3c4a1801f08ce115c22581e10426026c10485fa8137026c20b83dd00020f54225870f1286007c233845703c2130c01d80870125026e20b83d50896130c12240498292105c1ee896107aa112c16e870f1286007c233845703c2130c01d808700f6000402483c1011e0914049c06d01d615d2047c27b02c5012620b83d50896130c49080488077105c01783d50896124c23383dd07aa115c01d4087882e14ac0a48150809b000403d833e80930bfc048800100f6021c02680f30091021e048807b082e00044d284330ab20fe4089835b06f2012203dc09b010e04cc2dc845701ae01ec24984670e1e078401d81ef0351021e06b807b082e00040eb8a6b011e0ddc178811906ba0d0c17883770a12040c18a808701e2024a047c0df082e000432c806b0866108420e809b0926119c047877b08ae0592047c41701be000432c806b0136035c249846707a6023c13183d104860764097408f882e037c1e9870f00f6026c00080b50cb2012c1ea8457077e023c4a1858b01b6129433786da81bf026c09040d780f60bfa069c28704fe1f0204dc07b0122112c20b83d708f611dc0f38a190275021e06b81c280f7026c12e807b0896027c04340c9819229ac38780de813f105c0e74087882e01ec22583d70002026c12e847704c6050438781a70a1e027c086834303d6130203dc09b00f6105c0d3825b08ce021c1bb80c90c9a277453580df01a6253c0db86ab074210ca043c21308ce105c04d826300f6085410b81e303d2069c06e812f0ef6250c111808683d301ac10b849306220c3c4be823100e1078e029805680f7097420b895300fe01ec01781d9810207ac279409b882e069c23381d906ee0bc42cd89dd0e4608bc04d41e1804604ba0ecc1d9084e105c482821707da253c03583dd07aa184c1df853b0e1e0274088412f892604ba0ecc9ff089612d40008215126a110a0e7c9490dee0f6a0dec143039d0626478831311e906061b884cc82e7094c278416d8236276a0b5c2eb0ce229220b1c33d0511057e19a800a829b18740f382c0806f1fc401b8189116105160a2815f02d6236a0a2c3ab11d504ee160861c82471064181862e809307bc04b8123009102ce06288d70c3902b60198584815300041c0407d8c06181c2d681730b8d019635f81a4809317e440e402d89260e041a9402993ca04ec23a401d921623540b187c6803308ac08f8a06802f1b1c00b400b8d3e02b4054800b0a7a286c04e80650032050a005c603015a00a40868153001602a4016814d065218040ec801d10b222aa014c0ad001602a4016806500520ca400e402d80fa028404e802d0012054c024857881532544225877b01661c3c04e80a912a2112c05680ff012e27fc0178064816702a44a8844f089202b407f80970016081c20d860b03a2088c00083c90ace06841c081bd06aa192a00ec6030b5a05b4300400b815a1a6c36380a9015a0074152800b013a0192054c5e10c06100c0158145029a136404480b302a6002404e80a881671e5c059876e828b17840158603080602b426c8145021a054c36641458056100c3a340ad815a1a7c301411d83b21802056c3df13be181c0568181028a105c2d6811d0c0102b624889df12a2053410482350446078446d8865015a222a0f0c44b08920ff4300800113fe26042ff802f06f2288c17d867c830f176416040198d8e00640c341df848e09c20edc35f000218020e5c6691355071e0e584290865070e066820c836b05a40d1c31f082e00040ab412d825a0f62012c1f5004906361b982c2818f0d9c15e405380a6031a09bc459026d031e02a80c682f70c7413e412d825a258420d81d703f905a620b89050ac2192411e812c82bb063415f843282af1bb428780950da60c9c11341459432055c07c411d87fa266c297818a81fb105c1a7803281c3080c0e582f481831a7c20b89050c920a5411e812d0f59025610381d10a3d02363b2827f0ecd01de1c78095011a11dc25e8076811b0234371838f05ca0d0435586a70b3502de1b5859e812b0e3c1ba82cd05a61bfa046c095011a0e3c1ba844d06ae137c53540958dc61a841c78375011a113423b84b106ae) (ReplayFast.packedGroup 6 0x26c06d80990bfa031407182d6813710641738567084a0b8402b81d1040e084404d403b8076186204cc03b013102de01d80b681cb00ec30e40478076011a071c03b05dd031601d80c4812300ec2fc40838076169a037c03b0c09013601d85ca808700ec2d940418b3e00ee0488043011e010c071847f009a010c07180f501e2020c0ed803b008219a4072403b81e2010c071803b01ea0974048808308fe080403782f70b36164c23e86f3047d01be04882010086038c01d80f504ba105c4ff83b3026e01ba078c04301c6156c01d40e383b6038a072ca2d03fd01be387844b077e09ac1a884a502f9010e041804306be186a021c04300de151c2a2835f0b3a117c13b404381ca0b9402140e5837a024406d80e3832608da06dc0110ce9035e1ab85fc81a7096c180405984fe0a1c3c981610f49014e23b821300a500f60d0819f01ed0046008849b041207440d286c70022126c10481d1033a1acc348826f0d19004601e849d092a125c3638010807b1a4c24e8495092e060c1148011046a259c082803d031e1a4408584b900c20b7c34e86cb09760b1434c4051811e0144363838b007d0146028837d03a2037c06080590d2200f425c82df0c3e12ac2ed40c18672002a028c37d041204fc0d780c101a6065402886de81a708241be80c102be039409f80d30d2210340b3868a81a70df406f40c186fa082409f81af03d60df43688693032a030204cc0e3013102c600485c08133160c20c80da811b02644ef8335012e0eb40d88493085a271c06b81e48073056c012808d051a02c401c409988ee277c1d681b105a602640788538811b03e4069834b0119034e06987c881f31ef413f87c481e30fb4033803e8133271c4ef83ad03620b4c25e83af0132124c21682e90dbe036402b821b041903be007826481db003c0a1409988ee026429c40b589420ea2026c04d01f9011605a804481d702d413440e7816a092200ac0b50029039605a819681c302d417e40df816a182206dc0b50689036605a823081af02d425340d1816a039a066c0b502e9032e05a8158819302d41f340c1816a24c205dc0b5026902b605a89ee813f02d437a4087816a117203ec5c50ae501ee2f0818900970b3c0ef403b8122010c01d80c1008611fc018806f01061784000833108be28b424085450a9614c42ff8087045a062c056403b808611fc01d807b0066105c00083b300fa0eec2b0890505521c3c31f86bd0252197c2128423135a0bac02585130d56036c504407d8086105c0eb847f007601ec01980010bc203d4048806f04ea02ec03e86c908960f441a8817b039501f60218417007601ec04880bb03ae09d4037800107aa027c2068659016a08d42a8807d061623fa05dc1d50dd100ee01d804280fb010c2f0831d01960322021c0910bc2010c066840b017602d403e80430c36151c283820708320cbc2fe845f09c5033603e861b081617fc19580bb0a4617f425985f504a20b62065c94901e90326176873105060a3c3d840c3816a249a060c9050ac2023c36e40b5816a030423284690bb61c62060c46508d203b419140b588ca07aa059c2ab05a902a6103800b08ca2802034c8b300d21e2a04cc00b08ca124c20c82071401020e03e809080ff116c04182910d6d00de3f88037030a1fca03ec07d011e007403e401184120344008407d80861802022c49304960ada020c37705e22584064400f808a01040ea807f03f60304007801d00f901fe170841700020104022800b046608d424689a108960acc18583d480a313543494045882e0114020800f0d1e00040f28491053a01b2020c0410093002c2f24041801e007420b843305a6010414e890510ed0106060800f003a105c21982d300020122007c00f0896123404781e4801f010420d83d7001e0644047843305a600040b482ff00931bb421540418e42023c2f6400f8836023c390800f0082012402885ed092a0aa4000846700fe26244a282670a8211dc06c4051809201040008381011e003c286821e8093106c0478049056614e2024c7210616023c2f2404188360aa4390831f005e01040eb80ff0b9e05c41bf80990d061c0c34280a50d110106000808f0e420794248829d134100ee04780908063023c007821f011e00c44ed80c3011e079c048831f0ac2054c09d4031823600c400087048063106c007811b038e023c10e400f801e007c000841b0a260a7c01883c90006033402080e1088500c60078001003e0e92007c08f001e007c2b4834d00020baa007c41b00760f5c4b3803b08360aa4077801f04060c7c04780310092003c0dd8224809300c401d80010b7202a2018c03b0e42012402880ef143a00c2028c2e108f21a7c38683f48063106c101872104b20aa4047801f139a0f24065893702ee0b8400080b3009601440f38101006205fa059c08f0449012601d872104b2106c15483d7003e080c02483c9139a032c0ae8936809300ec39082590b72106c15480ef003e0c7c0478001069a15a413c870b01c208940078049016500ee00f808f069a11641dd844b092e119c28b803a816721dc025805102a602ca01dc3bb003e21dc225808f083610cc0e981b300a214e408b401f84060c7c047841b038e024405a844b077a0eec0a984c3074e086c0bc864b0d9e019c0d283d10002007c01d81ef0686123a05ac41b038e))) (q (q (ReplayFast.packedGroup 6 0xa9c1a582390c8a1ae426a801100be16ea001c06f0012002c19b800500050026051806f00160cdc0af850e800b1bdc187800502b5000e037800b0c6a01bc00583370052057c001844b08ee11e424489fd001a128401e830d07aa088c0398143001220cc196838504550036013807a800701bc0058337001a00a425280310096007c103815f001e050c00c800306d10036037800b005a0c140af83370052003406580210046066416781c900da0e1a011c06f001600b40af8337060a00a400680cb003e00bc037800b066e057c01084a10052013c169865907e6159c0e280ed004e00640118068805f01bc016800b060a057c19b8029001a032c28780a300da01bc005830d022100b6037800b066e00a40af800d0dbe00b401981df0062007c037800b066e00a40ef815f00421bb4064842d0286006401783f3004e0da2019c06f0016057c19b8029001a015416782d3003e00bc1f980210192009c0a1801900461e2a018c0a101020c62017c06f02aa02b422b8a4e805b00740164003800601640308786805b01bc005833702be026a006c493007228c4006807300a608e2014c06f00160cdc0af850f00de057c120806f003a002c19b815f0dda089a013c07700dd00964e2806e804722f403588ba8043003c03740098f06216c0538828800f0edc12a80b8800722043c280ab10b9000600180070012000200ac4ef10fd000600a8001083200ca000c003000e00044f280650052050c4f2826502e622ea00ac003000e00240008003000e0244011801393ca0194206400981820242001c08906fa082407d8051007e002408a80130006005448b8717037e049a001c1150442000c2694013839a0df410486d901f500261be8089041203ec028803f09a6000c004897f013d00261be8089007e014448b82e305d2187c10480fb0226015c0df8386800f057c0374005800e003c3238009000a004c1bf804900420f0c27b872f016100860038013009211e401783ef07ea07040a780bb026204a421781248027254c0034009800e012423c848b000e012423c805d003a25444a9830b0d4e004c02682570011004e003804908f20174009850f0c7219fa009c007009211e402e850f000e012423c805d003a01cc01786a7047200140758007009211e402e801d00e6254401786a70472191c18789530d3600140518383010e07740094005800e012423c805d04be254432386ed004e00140a783f3085e0e1a009c67f0af21c94083805a801300f406b4007849e004c018825f007600bc004869b000e0094230855d0a02010c0c68040800f001c0f38021028e0ffc35781b9033600dc021402183ce00b2004c01300620a7412f802f00c6002401081e7013a01c2010c29d005e0e6c0a180470042028403a40318026019401d4013800201242ad86ed0ac200bc009896501a60fcc21786b4802701242ad80310d361584131802f07360504094865f085e02dc009404980920394033804901ca09741fe803a8093012403bc06700ed012614e804880ef0194007861680d70a042f0402b80561782033c4030bc1019620485e080c309fc2f04059851a1782029c347056901361ae85fc808b0de42fe403d86ee17f201cc4950bf900ce054839a80630074019402d801204340d4402586e60102011c0230c6a002a011c4d90546179200ec01d0061007e01285e0803b007401685d8803b086c10c864b0426007401c80c3083200f432c8067016a04e4164816f04060194219841d00d6007c2f0802d092612bc03781f904c201340118044809b18e40664045804a15fc02c80ae8073043c037401d85fe00f4079864b0bc200b4072801d010600ec1fd80470a2900c60188477091a0794026803108ee00f4030822300a6011410b839d096a00e421681a68073002c2fe80dd0c6a002c23b848b005a098424684b500f217842498039061a01da03cc493061601de21680d880c300c42e18077001501360188477009a193417383ed05fd0136018847712a200b40188477009a1934007806100f217640a1838680f3253c4d340618732018203bc03d067901360188477005a124c026807701ce09d2026c031009a074417f404d80620b9c0268123040e0bfa03bc03d00ee00c400785e102d60994035816280b3016403c4077806211dc007802d05f20bc41bb839901a209341ac807f0e1101860188477007a135a026c03108ee052c266812b0a7211dc326809907d900c602680310039013601680e514b601840238077017e0132030c03b005a03941da803d0bfe0db41fe8324805b1084016816d042a192c109847b13b6124c16882db01c20e24065402d8842018416580d5005901de01e8493032619d4041402d80c205b40a1802d00ee192c0df808480ef00b42f089c5008e00ec0a184091171018626489da807b00f403b85fd011a0004172803b0bc2094c02383cd00c214b201ec0770bfa0234155836705ca142c072800100761fa42f04023831e051c011803c80c3140c06340078966081c20c809306f60a5c11d80c9011e00342fe820703a208a420c8183130607dc00389eb056e1a44346869903560ab403081050975024e0e8808f012a026c04980c8813707dc4b482ea812b023c0e884190426025432c84150133019c194408f8ace023c17082e70e85023e047803b076e142c1728567083a) (ReplayFast.packedGroup 3 0x1bc007800d80ca1802004c06f000603ba002c06f0006002c24b84930072001419c80730012025c006869d0c8a1a0c03e80bd07d10036037800914621124246849b0006025c005800508a20a8436383d5099613544b58983140e006a004c49d093e000c00b806f093a001424f82990072124c005833900e6000c3428689014a1a0c52c80090d4608e2004c053007100162498497001a10340048011000a1a5c03086950e3a0bca004c06f0006025c0078008801b25a401a40098006004c341400580de114424d849d0892123400283d5093e004409f814309aa16ea002c06f04da00e424f849d00161bdc51081ad0d3a)) (q (ReplayFast.packedGroup 2 0x18040028255000e15e4059804501be16b4067811d002a171a003c08b023e001a000c06f000603bc037800b0006002404b833d000200ac00686350e790036037802b0016000c0048097067a000431a874700c21cfc26d812d00190026037800300160cf41be8209027e0a640048011064205cc00780e88023) (ReplayFast.packedGroup 1 0x1004a061c301400183ca01bc00080c10bfe000c0c9800b063a17bc00e800f0c0e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16520 : (runProg 6 (evenMask 217) (s16520,get4 s16520 0) p16520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h43 h64 h76 h80 h84 h90 h91 h95 h102 h104 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4277 u26 26) u43 43) u90 90) u107 107)
  have u67 := (R (R (R (R Z4278 u26 26) u43 43) u90 90) u107 107)
  have u5 := (R (R (R (R Z4279 u26 26) u43 43) u90 90) u107 107)
  have u69 := (R (R (R (R Z4280 u26 26) u43 43) u90 90) u107 107)
  have u12 := (R (R (R (R (R Z4790 u26 26) u43 43) u76 76) u90 90) u107 107)
  have u20 := (R (R (R (R (R Z5079 u26 26) u43 43) u84 84) u90 90) u107 107)
  have u27 := (R (R (R (R (R Z5318 u26 26) u43 43) u90 90) u91 91) u107 107)
  have u53 := (R (R (R (R (R Z5386 u26 26) u43 43) u90 90) u107 107) u117 117)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s16520 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7043 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u126 Z1530 126),(R u20 Z2675 20),(R (R (R (R Z5384 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u65 Z428 65),(R Z7403 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1822,(R Z3092 u64 64),Z5957⟩,⟨⟨(R Z704 u80 80),(R (R Z7768 u28 28) u116 116),(R Z704 u80 80),(R Z704 u80 80)⟩,Z2159,Z3675,Z6436⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z2396 u102 102),(R (R Z4947 u26 26) u90 90),Z6795⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7076 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u95 (R Z1602 u91 91) 95),(R u120 Z2856 120),(R (R Z5552 u43 43) u107 107)⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z7476 u80 80),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,Z1859,(R u126 Z3207 126),Z6028⟩,⟨Z774,Z2254,Z3762,Z6708⟩,⟨Z1126,(R Z2452 u107 107),Z5034,Z6826⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z7159,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u65 Z1694 65),(R u121 Z2949 121),Z5685⟩,⟨⟨(R Z621 u5 5),(R Z7566 u116 116),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R u38 Z1949 38) u54 54),Z3372,Z6180⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2292 u76 76) u107 107),Z3854,Z6742⟩,⟨(R u71 Z1174 71),(R u121 Z2547 121),Z5287,Z6860⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7213 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1754,(R u62 (R u57 Z2970 57) 62),(R (R Z5796 u43 43) u107 107)⟩,⟨⟨(R Z651 u69 69),Z7631,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u120 (R u104 Z2062 104) 120),Z3509,(R Z6308 u80 80)⟩,⟨(R u20 Z977 20),Z2348,Z3879,Z6763⟩,⟨(R (R (R u27 Z1363 27) u28 28) u31 31),Z2619,(R (R (R (R Z5354 u26 26) u43 43) u90 90) u107 107),Z6919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7050,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 Z1542 126),(R u20 Z2682 20),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z440,(R (R Z7413 u28 28) u80 80),Z440,Z440⟩,Z1832,Z3107,(R Z5972 u80 80)⟩,⟨⟨(R u7 Z714 7),(R Z7813 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2171,Z3710,Z6452⟩,⟨Z1082,Z2425,Z4989,Z6802⟩⟩,⟨⟨⟨Z141,(R Z7085 u28 28),Z141,Z141⟩,Z1606,(R u120 Z2860 120),(R (R Z5618 u43 43) u107 107)⟩,⟨⟨(R u12 Z550 12),Z7495,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u38 Z1873 38),(R (R Z3232 u61 61) u64 64),Z6048⟩,⟨(R u65 Z840 65),(R u12 Z2258 12),Z3778,Z6718⟩,⟨(R u7 Z1132 7),(R Z2477 u64 64),(R (R Z5196 u26 26) u90 90),Z6835⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7170 u116 116),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u65 Z1701 65),(R u121 Z2954 121),(R (R Z5754 u43 43) u107 107)⟩,⟨⟨Z629,Z7585,Z629,Z629⟩,(R u7 Z1995 7),Z3382,Z6220⟩,⟨(R Z915 u90 90),Z2297,Z3861,Z6748⟩,⟨(R Z1206 u56 56),(R Z2581 u54 54),(R (R Z5333 u26 26) u90 90),Z6866⟩⟩,⟨⟨⟨(R u71 Z366 71),Z7241,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1761 u102 102),(R u126 (R u121 Z2997 121) 126),(R (R Z5810 u43 43) u107 107)⟩,⟨⟨Z657,(R Z7716 u116 116),Z657,Z657⟩,(R u120 (R u104 Z2076 104) 120),Z3574,(R Z6348 u80 80)⟩,⟨(R u20 Z986 20),(R u62 Z2358 62),Z3883,Z6775⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z2635,(R (R Z5358 u26 26) u90 90),(R Z6939 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7061,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u95 Z1582 95),(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z484,(R (R Z7447 u28 28) u80 80),Z484,Z484⟩,(R Z1844 u40 40),(R (R Z3123 u116 116) u128 128),Z5988⟩,⟨⟨(R u71 Z742 71),(R Z7852 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2180,Z3733,Z6492⟩,⟨Z1113,Z2431,Z5013,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z7126 u116 116),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u95 Z1633 95),(R u120 (R u104 Z2920 104) 120),(R (R Z5663 u43 43) u107 107)⟩,⟨⟨(R u12 Z557 12),(R Z7512 u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R u95 Z3256 95),Z6100⟩,⟨(R u65 Z849 65),(R u12 Z2262 12),Z3789,Z6731⟩,⟨(R u71 Z1158 71),(R (R Z2503 u80 80) u128 128),(R (R Z5202 u26 26) u90 90),(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7192 u28 28) u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u38 Z1723 38),(R u121 Z2958 121),Z5761⟩,⟨⟨Z637,(R (R Z7595 u28 28) u116 116),Z637,Z637⟩,(R u104 (R u71 Z2012 71) 104),Z3439,(R Z6236 u80 80)⟩,⟨(R (R Z966 u67 67) u84 84),Z2326,Z3866,Z6752⟩,⟨(R u120 Z1223 120),Z2596,(R (R (R (R Z5343 u26 26) u43 43) u90 90) u107 107),(R Z6883 u116 116)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7254 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1813 u67 67) u107 107),(R u57 Z3029 57),Z5831⟩,⟨⟨Z684,(R (R Z7746 u28 28) u116 116),Z684,Z684⟩,(R u121 Z2115 121),Z3594,Z6380⟩,⟨Z1025,(R u62 (R u38 Z2365 38) 62),Z4929,(R Z6782 u80 80)⟩,⟨Z1447,(R Z2661 u116 116),(R (R Z5374 u26 26) u90 90),(R Z6972 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7069 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u95 Z1594 95),(R u126 (R u120 Z2813 120) 126),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7461 u80 80),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u104 Z1851 104),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),Z6008⟩,⟨(R u71 Z749 71),Z2187,Z3739,(R Z6554 u28 28)⟩,⟨Z1121,Z2443,Z5020,Z6815⟩⟩,⟨⟨⟨(R u38 Z267 38),Z7152,(R u38 Z267 38),(R u38 Z267 38)⟩,(R u1 Z1663 1),(R u57 Z2940 57),(R (R Z5675 u43 43) u107 107)⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z7529 u28 28) u116 116),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R u38 Z1931 38),Z3322,Z6120⟩,⟨Z864,Z2285,Z3806,Z6737⟩,⟨(R u71 Z1167 71),(R u57 (R u53 Z2518 53) 57),(R (R Z5268 u43 43) u107 107),(R (R Z6846 u28 28) u116 116)⟩⟩,⟨⟨⟨Z334,Z7202,Z334,Z334⟩,Z1741,(R u121 Z2962 121),Z5788⟩,⟨⟨(R Z646 u69 69),(R Z7616 u116 116),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u71 Z2019 71),Z3469,Z6292⟩,⟨(R u20 Z971 20),Z2344,Z3875,Z6758⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2610 u116 116),(R (R Z5347 u26 26) u90 90),Z6894⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z7288 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z3046 121),Z5852⟩,⟨⟨(R Z700 u80 80),(R Z7755 u28 28),(R Z700 u80 80),(R Z700 u80 80)⟩,(R u121 Z2128 121),Z3619,Z6408⟩,⟨Z1054,(R u126 Z2384 126),(R (R (R (R Z4943 u26 26) u43 43) u90 90) u107 107),(R Z6787 u80 80)⟩,⟨(R u95 Z1484 95),Z2668,(R (R Z5380 u26 26) u90 90),(R (R Z6999 u28 28) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7046,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u126 Z1535 126),(R u20 Z2676 20),(R (R (R (R Z5385 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u65 Z430 65),(R Z7407 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1826,(R (R Z3093 u28 28) u64 64),Z5960⟩,⟨⟨Z705,Z7797,Z705,Z705⟩,Z2162,Z3677,Z6440⟩,⟨Z1076,Z2401,(R (R Z4950 u26 26) u90 90),(R Z6796 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7078 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u95 Z1603 95),(R u120 Z2857 120),Z5566⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z7484 u80 80) u116 116),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,(R u104 Z1862 104),(R u126 Z3208 126),Z6032⟩,⟨(R u12 Z777 12),(R u12 Z2255 12),Z3763,Z6713⟩,⟨Z1127,(R Z2453 u107 107),Z5036,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z7160,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u65 Z1695 65),(R u121 Z2950 121),Z5692⟩,⟨⟨(R Z623 u5 5),(R Z7578 u28 28),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R u38 Z1950 38) u40 40) u54 54),Z3373,Z6184⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2293 u76 76) u107 107),Z3858,Z6744⟩,⟨(R u95 (R u71 Z1175 71) 95),(R u121 Z2548 121),Z5292,(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7217 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1758,(R u62 (R u57 Z2971 57) 62),(R (R Z5800 u43 43) u107 107)⟩,⟨⟨Z652,(R Z7633 u28 28),Z652,Z652⟩,(R u120 (R u104 Z2064 104) 120),Z3517,(R (R Z6312 u28 28) u80 80)⟩,⟨(R u20 Z980 20),(R u62 Z2351 62),Z3880,(R Z6764 u80 80)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u31 31),Z2620,(R (R Z5355 u26 26) u90 90),Z6925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7051 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u126 Z1546 126),(R u20 Z2686 20),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R u12 Z453 12),(R (R Z7421 u80 80) u116 116),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1833,(R (R Z3118 u116 116) u128 128),Z5976⟩,⟨⟨(R u7 Z716 7),(R Z7828 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2173,Z3712,(R Z6456 u28 28)⟩,⟨Z1088,(R Z2426 u43 43),Z4992,(R Z6804 u116 116)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z7096,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z2877 u117 117),Z5625⟩,⟨⟨(R u12 Z551 12),Z7497,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u53 (R u38 Z1879 38) 53),(R (R (R Z3233 u31 31) u61 61) u64 64),Z6052⟩,⟨(R u65 Z843 65),Z2259,Z3780,Z6720⟩,⟨(R u7 Z1135 7),(R (R Z2480 u40 40) u64 64),(R (R Z5198 u26 26) u90 90),Z6836⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7184,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1703 65),(R u121 Z2955 121),(R (R Z5755 u43 43) u107 107)⟩,⟨⟨Z631,(R Z7586 u116 116),Z631,Z631⟩,(R u7 Z1996 7),Z3385,Z6224⟩,⟨(R (R Z916 u84 84) u90 90),Z2310,Z3862,(R Z6749 u80 80)⟩,⟨(R u120 Z1212 120),(R Z2582 u54 54),(R (R Z5338 u26 26) u90 90),(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u104 (R u71 Z367 71) 104),Z7244,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,(R Z1764 u102 102),(R u57 Z3019 57),(R (R Z5816 u43 43) u107 107)⟩,⟨⟨Z663,(R Z7728 u116 116),Z663,Z663⟩,(R u104 (R Z2078 u102 102) 104),Z3589,Z6356⟩,⟨(R u20 Z989 20),(R u62 Z2360 62),Z3886,Z6776⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2652,(R (R Z5361 u26 26) u90 90),(R Z6949 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7064,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u95 Z1583 95),(R (R (R u53 Z2743 53) u54 54) u61 61),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z7449 u28 28) u80 80),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u104 Z1845 104),(R u126 (R u121 Z3151 121) 126),(R Z5992 u28 28)⟩,⟨(R u95 (R u71 Z745 71) 95),Z2183,Z3735,Z6512⟩,⟨Z1114,Z2435,Z5014,Z6810⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z7134 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,(R u95 Z1634 95),(R (R u120 (R Z2926 u116 116) 120) u128 128),Z5667⟩,⟨⟨(R u12 Z559 12),(R Z7520 u116 116),(R u12 Z559 12),(R u12 Z559 12)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u95 Z3257 95),Z6108⟩,⟨(R u65 Z851 65),Z2279,Z3801,Z6732⟩,⟨(R u71 Z1161 71),Z2507,(R (R Z5206 u26 26) u90 90),(R Z6842 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7195 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u38 Z1724 38),(R u121 Z2959 121),Z5769⟩,⟨⟨Z638,(R Z7596 u28 28),Z638,Z638⟩,(R u104 (R u71 Z2013 71) 104),Z3441,Z6248⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2330,Z3868,Z6753⟩,⟨(R u120 Z1224 120),Z2605,(R (R Z5344 u26 26) u90 90),Z6887⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z7255 u28 28) u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1814 u67 67),(R u57 (R u27 Z3031 27) 57),Z5838⟩,⟨⟨Z685,(R Z7750 u28 28),Z685,Z685⟩,(R u121 Z2117 121),Z3614,(R Z6396 u116 116)⟩,⟨(R u53 Z1032 53),(R u62 (R u38 Z2368 38) 62),(R (R Z4938 u26 26) u90 90),(R (R Z6783 u28 28) u80 80)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2662 u116 116),(R (R Z5375 u26 26) u90 90),(R Z6982 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7071 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u95 Z1595 95),(R u126 Z2816 126),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z7466 u80 80) u116 116),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1853,(R u126 Z3197 126),Z6016⟩,⟨(R u95 (R u71 Z751 71) 95),Z2188,Z3750,(R (R Z6564 u28 28) u116 116)⟩,⟨Z1123,(R Z2448 u107 107),(R (R Z5022 u43 43) u107 107),(R Z6816 u116 116)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z7154,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u1 Z1672 1),(R u57 Z2945 57),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨Z599,(R Z7544 u116 116),Z599,Z599⟩,(R u38 Z1933 38),Z3326,Z6168⟩,⟨(R u20 Z877 20),(R Z2289 u107 107),Z3823,(R Z6738 u28 28)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R u121 Z2535 121),(R (R Z5277 u43 43) u107 107),Z6856⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7205 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1746,(R u121 Z2963 121),(R (R Z5790 u43 43) u107 107)⟩,⟨⟨(R Z647 u69 69),(R Z7628 u116 116),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u71 Z2021 71),Z3470,(R Z6296 u80 80)⟩,⟨(R u20 Z973 20),Z2345,Z3876,Z6760⟩,⟨(R u121 Z1279 121),Z2611,(R (R Z5350 u26 26) u90 90),(R Z6899 u116 116)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z7293 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1818,(R u121 Z3055 121),Z5856⟩,⟨⟨(R Z701 u80 80),(R (R Z7757 u28 28) u116 116),(R Z701 u80 80),(R Z701 u80 80)⟩,(R Z2131 u107 107),Z3620,Z6420⟩,⟨(R Z1070 u69 69),(R u126 Z2386 126),(R (R Z4944 u26 26) u90 90),(R Z6789 u80 80)⟩,⟨(R u95 Z1485 95),Z2669,(R (R Z5381 u26 26) u90 90),Z7037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7047,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u126 Z1536 126),Z2680,(R (R (R (R Z5388 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u65 Z431 65),(R (R Z7409 u80 80) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1827,(R (R Z3094 u28 28) u64 64),Z5964⟩,⟨⟨(R u7 Z707 7),Z7799,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2163,Z3707,(R Z6444 u116 116)⟩,⟨Z1077,Z2404,(R (R Z4951 u26 26) u90 90),Z6798⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7080 u80 80) u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u95 (R Z1604 u91 91) 95),(R u120 Z2858 120),Z5596⟩,⟨⟨(R u12 Z547 12),Z7490,(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1868 u116 116),(R u126 Z3209 126),Z6040⟩,⟨Z782,Z2256,Z3775,Z6715⟩,⟨Z1128,Z2454,Z5040,Z6831⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z7161 u116 116),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u65 Z1698 65),(R u121 Z2951 121),Z5701⟩,⟨⟨Z626,Z7581,Z626,Z626⟩,(R u7 Z1992 7),Z3376,Z6192⟩,⟨(R Z913 u84 84),(R Z2294 u76 76),Z3859,Z6745⟩,⟨Z1182,(R Z2556 u117 117),(R (R Z5330 u26 26) u90 90),Z6863⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7225 u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1759 u102 102),(R u126 (R u121 Z2992 121) 126),(R (R Z5802 u43 43) u107 107)⟩,⟨⟨Z653,(R Z7693 u28 28),Z653,Z653⟩,(R u120 (R u104 Z2073 104) 120),Z3550,(R Z6336 u80 80)⟩,⟨(R u20 Z982 20),(R u62 Z2354 62),Z3881,Z6771⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2623,(R (R Z5356 u26 26) u90 90),(R Z6932 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7054,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1547 u90 90),(R u53 Z2735 53),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨(R Z465 u26 26),(R (R Z7442 u80 80) u116 116),(R Z465 u26 26),(R Z465 u26 26)⟩,Z1834,(R (R Z3119 u116 116) u128 128),Z5980⟩,⟨⟨(R u7 Z720 7),(R Z7830 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2175,Z3713,Z6472⟩,⟨Z1103,Z2429,(R (R Z4993 u43 43) u107 107),Z6805⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z7097 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u120 (R u104 Z2907 104) 120),Z5636⟩,⟨⟨(R u12 Z553 12),(R Z7499 u116 116),(R u12 Z553 12),(R u12 Z553 12)⟩,(R u53 Z1885 53),(R (R (R Z3234 u31 31) u61 61) u64 64),Z6056⟩,⟨(R u65 Z845 65),(R u12 Z2260 12),Z3782,Z6725⟩,⟨(R u7 Z1139 7),(R u104 Z2485 104),(R (R (R (R Z5199 u26 26) u43 43) u90 90) u107 107),(R Z6837 u116 116)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7188 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1704 65),(R u121 Z2956 121),(R (R Z5759 u43 43) u107 107)⟩,⟨⟨Z632,(R Z7589 u28 28),Z632,Z632⟩,(R u104 (R u71 Z2007 71) 104),Z3388,(R Z6228 u116 116)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z2316 u61 61),Z3863,Z6750⟩,⟨(R u120 Z1217 120),(R Z2585 u54 54),(R (R Z5340 u26 26) u90 90),Z6871⟩⟩,⟨⟨⟨(R u104 (R u71 Z370 71) 104),(R Z7251 u28 28),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1765,(R u57 Z3020 57),Z5821⟩,⟨⟨Z667,(R Z7732 u116 116),Z667,Z667⟩,Z2083,Z3591,Z6360⟩,⟨(R (R u20 Z994 20) u28 28),(R u62 (R u38 Z2362 38) 62),(R (R Z4921 u26 26) u90 90),(R Z6779 u80 80)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z2657,(R (R Z5362 u26 26) u90 90),Z6960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7066 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u95 Z1588 95),(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨(R Z488 u76 76),(R (R Z7450 u28 28) u80 80),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1846,(R u126 (R u121 Z3156 121) 126),Z6000⟩,⟨(R u71 Z746 71),Z2185,Z3737,Z6524⟩,⟨Z1118,Z2437,Z5015,Z6811⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z7135 u28 28) u116 116),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,(R u95 Z1637 95),(R u57 Z2933 57),Z5671⟩,⟨⟨(R u12 Z561 12),Z7521,(R u12 Z561 12),(R u12 Z561 12)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z3258 u128 128),(R Z6112 u80 80)⟩,⟨(R u65 Z853 65),Z2280,Z3803,(R Z6733 u80 80)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R u57 Z2509 57),(R (R Z5207 u26 26) u90 90),(R Z6844 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7198 u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u38 Z1729 38),(R u121 Z2960 121),Z5773⟩,⟨⟨Z641,Z7614,Z641,Z641⟩,(R u71 Z2016 71),Z3443,Z6252⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2334,Z3873,(R Z6754 u28 28)⟩,⟨(R u120 Z1228 120),(R Z2607 u116 116),(R (R Z5345 u26 26) u90 90),Z6888⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z7270 u116 116),(R u1 Z404 1),(R u1 Z404 1)⟩,(R (R Z1815 u67 67) u107 107),(R u57 (R u27 Z3033 27) 57),Z5842⟩,⟨⟨Z687,(R (R Z7752 u28 28) u116 116),Z687,Z687⟩,(R u121 Z2119 121),Z3615,Z6400⟩,⟨(R Z1044 u5 5),(R u126 Z2377 126),(R (R Z4940 u26 26) u90 90),(R Z6785 u80 80)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2663 u116 116),(R (R Z5376 u26 26) u90 90),(R Z6990 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z7072 u28 28) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u95 (R Z1600 u91 91) 95),Z2825,(R (R Z5410 u26 26) u90 90)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z7468 u80 80),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,(R u104 Z1855 104),(R u126 Z3198 126),Z6020⟩,⟨(R u12 Z770 12),Z2242,Z3759,(R Z6568 u28 28)⟩,⟨Z1124,(R Z2449 u107 107),(R (R Z5023 u43 43) u107 107),Z6818⟩⟩,⟨⟨⟨Z287,Z7155,Z287,Z287⟩,(R u65 Z1689 65),(R u57 Z2947 57),(R (R Z5679 u43 43) u107 107)⟩,⟨⟨Z609,(R Z7550 u116 116),Z609,Z609⟩,(R (R (R u38 Z1945 38) u40 40) u54 54),Z3333,Z6172⟩,⟨Z897,(R (R Z2290 u76 76) u107 107),Z3830,Z6740⟩,⟨(R u71 Z1171 71),(R u121 Z2541 121),(R (R Z5278 u43 43) u107 107),Z6857⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7207,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1752,(R u121 Z2964 121),(R (R Z5791 u43 43) u107 107)⟩,⟨⟨(R Z649 u69 69),Z7629,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u71 Z2022 71),Z3471,(R Z6300 u80 80)⟩,⟨(R u20 Z974 20),Z2346,Z3877,Z6761⟩,⟨(R u121 Z1280 121),(R Z2612 u116 116),(R (R Z5351 u26 26) u90 90),Z6900⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z7294 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1820,(R (R Z3069 u91 91) u107 107),Z5868⟩,⟨⟨(R Z702 u80 80),(R Z7763 u28 28),(R Z702 u80 80),(R Z702 u80 80)⟩,Z2136,Z3645,Z6424⟩,⟨(R (R Z1072 u69 69) u117 117),(R u126 Z2390 126),(R (R Z4945 u26 26) u90 90),(R (R Z6791 u80 80) u116 116)⟩,⟨(R u95 Z1487 95),(R u20 Z2670 20),(R (R (R (R Z5382 u26 26) u43 43) u90 90) u107 107),(R Z7038 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7049,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u126 Z1541 126),(R u20 Z2681 20),(R (R (R (R Z5389 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨Z436,(R Z7412 u80 80),Z436,Z436⟩,Z1828,(R (R Z3097 u28 28) u64 64),Z5968⟩,⟨⟨(R u7 Z710 7),(R Z7801 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2164,Z3708,Z6448⟩,⟨Z1079,(R Z2423 u43 43),Z4981,Z6799⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7082,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u95 (R Z1605 u91 91) 95),(R u120 Z2859 120),(R (R Z5608 u43 43) u107 107)⟩,⟨⟨(R u12 Z548 12),(R Z7491 u28 28),(R u12 Z548 12),(R u12 Z548 12)⟩,Z1871,(R (R u126 Z3210 126) u128 128),(R Z6044 u80 80)⟩,⟨(R u1 Z817 1),(R u12 Z2257 12),Z3776,(R Z6716 u80 80)⟩,⟨Z1129,(R (R Z2475 u40 40) u64 64),Z5041,Z6832⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7168 u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u65 Z1700 65),(R u121 Z2952 121),Z5707⟩,⟨⟨Z628,Z7584,Z628,Z628⟩,(R u7 Z1993 7),Z3378,(R Z6196 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),Z2295,Z3860,(R Z6746 u116 116)⟩,⟨(R u20 Z1193 20),Z2560,(R (R (R (R Z5331 u26 26) u43 43) u90 90) u107 107),Z6865⟩⟩,⟨⟨⟨(R u104 (R u71 Z364 71) 104),Z7234,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R Z1760 u102 102),(R u126 (R u121 Z2996 121) 126),(R (R Z5806 u43 43) u107 107)⟩,⟨⟨Z654,(R (R Z7695 u28 28) u116 116),Z654,Z654⟩,(R u120 (R u104 Z2075 104) 120),Z3572,(R (R Z6344 u80 80) u116 116)⟩,⟨(R u20 Z983 20),(R u62 (R u38 Z2356 38) 62),Z3882,Z6772⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2632,(R (R Z5357 u26 26) u90 90),(R Z6933 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7055,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u95 Z1581 95),(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z473,(R (R Z7446 u28 28) u80 80),Z473,Z473⟩,Z1838,(R Z3120 u128 128),Z5984⟩,⟨⟨(R u7 Z723 7),Z7831,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2177,Z3715,Z6484⟩,⟨Z1108,Z2430,Z5000,Z6807⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z7105 u116 116),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u120 (R u104 Z2914 104) 120),Z5638⟩,⟨⟨(R u12 Z555 12),(R Z7502 u28 28),(R u12 Z555 12),(R u12 Z555 12)⟩,(R (R Z1919 u69 69) u102 102),(R u95 Z3255 95),Z6060⟩,⟨(R u65 Z847 65),(R u12 Z2261 12),Z3784,(R Z6729 u116 116)⟩,⟨(R u7 Z1141 7),(R u104 Z2491 104),(R (R Z5201 u26 26) u90 90),Z6838⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7191 u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1712,(R u121 Z2957 121),(R (R Z5760 u43 43) u107 107)⟩,⟨⟨Z635,(R Z7593 u28 28),Z635,Z635⟩,(R u104 (R u71 Z2010 71) 104),Z3415,Z6232⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z2320 u61 61),Z3864,Z6751⟩,⟨Z1222,(R Z2586 u54 54),(R (R Z5342 u26 26) u90 90),(R Z6879 u116 116)⟩⟩,⟨⟨⟨Z387,(R Z7253 u28 28),Z387,Z387⟩,(R (R Z1791 u3 3) u43 43),(R u57 (R u27 Z3022 27) 57),Z5822⟩,⟨⟨(R Z676 u30 30),(R Z7744 u28 28),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u57 Z2089 57),Z3593,Z6372⟩,⟨Z1023,(R u62 Z2364 62),(R (R Z4928 u43 43) u107 107),(R Z6780 u80 80)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z2660 u116 116),(R (R (R (R Z5373 u26 26) u43 43) u90 90) u107 107),(R Z6969 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7068 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u95 Z1589 95),(R u126 (R u120 Z2809 120) 126),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u104 Z1849 104),(R u126 (R u121 Z3157 121) 126),Z6004⟩,⟨(R u95 (R u71 Z748 71) 95),Z2186,Z3738,Z6532⟩,⟨Z1119,Z2441,Z5019,Z6814⟩⟩,⟨⟨⟨Z247,Z7145,Z247,Z247⟩,(R (R Z1658 u80 80) u128 128),(R u57 Z2939 57),(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R u12 Z564 12),(R Z7527 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,(R (R Z1923 u69 69) u117 117),Z3318,Z6116⟩,⟨(R u65 Z856 65),Z2282,Z3805,Z6735⟩,⟨(R u71 Z1165 71),(R u57 (R u53 Z2512 53) 57),Z5256,(R Z6845 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7200 u80 80) u116 116),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1740,(R u121 Z2961 121),Z5782⟩,⟨⟨Z644,Z7615,Z644,Z644⟩,(R u71 Z2018 71),Z3458,Z6284⟩,⟨(R (R Z969 u67 67) u91 91),Z2342,Z3874,Z6757⟩,⟨(R Z1229 u84 84),(R Z2608 u116 116),(R (R Z5346 u26 26) u90 90),Z6890⟩⟩,⟨⟨⟨(R u65 Z415 65),Z7280,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1816 u67 67) u107 107),(R u121 Z3045 121),Z5846⟩,⟨⟨(R Z699 u80 80),(R Z7753 u28 28),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u121 Z2126 121),Z3616,Z6404⟩,⟨Z1051,(R u126 Z2380 126),(R (R Z4942 u26 26) u90 90),(R Z6786 u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z2664 u116 116),(R (R Z5377 u26 26) u90 90),(R Z6997 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7075 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u95 (R Z1601 u91 91) 95),(R u53 Z2836 53),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z7472 u80 80) u116 116),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R u104 Z1857 104),(R u126 Z3199 126),(R Z6024 u116 116)⟩,⟨(R u12 Z771 12),Z2253,Z3760,Z6672⟩,⟨Z1125,(R Z2450 u107 107),(R (R Z5027 u43 43) u107 107),Z6823⟩⟩,⟨⟨⟨Z290,(R Z7156 u116 116),Z290,Z290⟩,(R u65 Z1692 65),(R (R u57 Z2948 57) u61 61),Z5681⟩,⟨⟨(R Z620 u5 5),(R Z7562 u116 116),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R u38 Z1948 38) u40 40) u54 54),Z3341,(R Z6176 u80 80)⟩,⟨Z909,(R (R Z2291 u76 76) u107 107),Z3835,Z6741⟩,⟨(R u95 (R u71 Z1172 71) 95),(R u121 Z2542 121),(R (R Z5283 u43 43) u107 107),Z6859⟩⟩,⟨⟨⟨(R u7 Z340 7),Z7211,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1753,(R u62 (R u57 Z2966 57) 62),(R (R Z5794 u43 43) u107 107)⟩,⟨⟨(R Z650 u69 69),(R Z7630 u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u71 Z2023 71),Z3472,(R Z6304 u80 80)⟩,⟨(R u20 Z976 20),Z2347,Z3878,(R Z6762 u116 116)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2613,(R (R Z5353 u26 26) u90 90),Z6918⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z7300 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1821,Z3071,Z5956⟩,⟨⟨Z703,(R (R Z7764 u28 28) u116 116),Z703,Z703⟩,Z2157,Z3656,Z6428⟩,⟨(R (R Z1073 u69 69) u117 117),(R u126 Z2393 126),(R (R Z4946 u26 26) u90 90),Z6793⟩,⟨Z1498,Z2674,(R (R (R (R Z5383 u26 26) u43 43) u90 90) u107 107),Z7042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16520 ok16520)
